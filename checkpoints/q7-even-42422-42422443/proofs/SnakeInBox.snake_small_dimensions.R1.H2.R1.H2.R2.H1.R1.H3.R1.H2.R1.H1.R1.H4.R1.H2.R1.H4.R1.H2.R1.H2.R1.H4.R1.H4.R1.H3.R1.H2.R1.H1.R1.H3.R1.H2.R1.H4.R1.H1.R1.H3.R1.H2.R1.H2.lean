import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s15011 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1004423674591936554) (lf 155659) (lf 155659)) (node (lf 5839118407) (lf 1098986069003108400) (lf 5839118407) (lf 5839118407)) (lf 16577781975) (lf 95667175669776)) (node (node (lf 5301985295) (lf 91262686642184) (lf 5301985295) (lf 5301985295)) (lf 64327135158341) (lf 3522847) (lf 837765192095219752)) (node (node (lf 1368227) (lf 9002920912068589207564) (lf 1368227) (lf 1368227)) (lf 1843297) (lf 3482023) (lf 837764096744439852)) (node (node (lf 62125695672361) (lf 120952453464100) (lf 62125695672361) (lf 62125695672361)) (lf 13429734148749317144620) (lf 107213927071788) (lf 123159530176596))) (node (node (node (lf 1409359877) (lf 1004411581708681284) (lf 1409359877) (lf 1409359877)) (node (lf 7046995977) (lf 9002893911361545863218) (lf 7046995977) (lf 7046995977)) (lf 16846119099) (lf 8855446040869469945872)) (node (node (lf 13959831694) (lf 1098976173398310920) (lf 13959831694) (lf 13959831694)) (lf 1761367) (lf 3359031) (lf 963872580610506792)) (node (node (lf 57727649128487) (lf 945847186716147732) (lf 57727649128487) (lf 57727649128487)) (lf 1892547) (lf 3539325) (lf 8265096202707324796972)) (node (node (lf 7852154901) (lf 1062958370958917668) (lf 7852154901) (lf 7852154901)) (lf 16175194347) (lf 1080971125435793466) (lf 122606686879752))) (node (node (node (lf 13356032135) (lf 1062972121699680338) (lf 13356032135) (lf 13356032135)) (node (lf 53331750412305) (lf 9002956971651933814852) (lf 53331750412305) (lf 53331750412305)) (lf 1007735) (lf 7822194192156302082076)) (node (node (lf 3959660571) (lf 891789696731086860) (lf 3959660571) (lf 3959660571)) (lf 9224371956382669815962) (lf 3490121) (lf 1135023662652096552)) (node (node (lf 26941055131661) (lf 891820483057057812) (lf 26941055131661) (lf 26941055131661)) (lf 15906676933) (lf 963877532305375248) (lf 1135002771930923054)) (node (node (lf 12550758555) (lf 9002893904764476096550) (lf 12550758555) (lf 12550758555)) (lf 132507124990160) (lf 138551552344142) (lf 122606955347988))) (node (node (node (lf 24740957921293) (lf 97859890479112) (lf 24740957921293) (lf 24740957921293)) (node (lf 63228026183699) (lf 9003074068540780544074) (lf 63228026183699) (lf 63228026183699)) (lf 3318163) (lf 10469965852)) (node (node (lf 10537361549) (lf 8707628891700623392780) (lf 10537361549) (lf 10537361549)) (lf 139103053766813) (lf 3408225) (lf 8264925065921484406828)) (node (node (lf 91277957943849737030778894) (lf 134148204068884) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 8121032745) (lf 94568939094056) (lf 8265123225404600696878)) (node (node (lf 1597507) (lf 882798992432857130) (lf 1597507) (lf 1597507)) (lf 9224480056519836713138) (lf 1008885487810969616) (lf 122608700391460)))) (node (node (node (node (lf 1204357) (lf 122608834625584) (lf 1204357) (lf 1204357)) (node (lf 126458200121538) (lf 945870276460675120) (lf 126458200121538) (lf 126458200121538)) (lf 1693423836756623476) (lf 8264925050528321617936)) (node (node (lf 11745222795) (lf 882798990016725000) (lf 11745222795) (lf 11745222795)) (lf 51132995510293) (lf 3309861) (lf 1080959575597105192)) (node (node (lf 88255274378863047984037892) (lf 9003001976861882023948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106390194929471084095471648) (lf 3375481) (lf 117659287601196)) (node (node (lf 11216124826914660876304) (lf 882803388063301668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 139104396091621) (lf 1008900885470511148) (lf 123159932829786))) (node (node (node (lf 4630618117) (lf 122608700686404) (lf 4630618117) (lf 4630618117)) (node (lf 128657491845314) (lf 9002920932959310135346) (lf 128657491845314) (lf 128657491845314)) (lf 14020102025499227619436) (lf 783712100156768284)) (node (node (lf 5570207763) (lf 1062957271447273480) (lf 5570207763) (lf 5570207763)) (lf 1108007568553951430) (lf 3522871) (lf 639016)) (node (node (lf 57727112224777) (lf 97859890708500) (lf 57727112224777) (lf 57727112224777)) (lf 1990851) (lf 3441023) (lf 8855401020266358947884)) (node (node (lf 169332575600660) (lf 990906273405468708) (lf 169332575600660) (lf 169332575600660)) (lf 16040911023) (lf 14227767331) (lf 134155384815624))) (node (node (node (lf 2885787659) (lf 1099000919389798492) (lf 2885787659) (lf 2885787659)) (node (lf 7583965201) (lf 9002920943954426413126) (lf 7583965201) (lf 7583965201)) (lf 2056415) (lf 774704905868115996)) (node (node (lf 12550643867) (lf 765688905285795852) (lf 12550643867) (lf 12550643867)) (lf 53332555816989) (lf 3359055) (lf 1135026961187029032)) (node (node (lf 59926403964941) (lf 1098986069003108372) (lf 59926403964941) (lf 59926403964941)) (lf 7047274535) (lf 107212048367632) (lf 11677581358)) (node (node (lf 1126002723126591642) (lf 9003001991155533185062) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7852679251) (lf 123158389522528) (lf 122608834625556))) (node (node (node (lf 95117487743115) (lf 134148203380744) (lf 95117487743115) (lf 95117487743115)) (node (lf 120410953392339) (lf 1098992666073170000) (lf 120410953392339) (lf 120410953392339)) (lf 3457297) (lf 94561624227880)) (node (node (lf 221207) (lf 76972793659404) (lf 221207) (lf 221207)) (lf 1135030266232520916) (lf 3514795) (lf 837764092583657516)) (node (node (lf 131403384938639) (lf 91266444738596) (lf 131403384938639) (lf 131403384938639)) (lf 7181262891) (lf 107214866432040) (lf 1080959576134516782)) (node (node (lf 680003) (lf 9002902914162754109482) (lf 680003) (lf 680003)) (lf 8121131093) (lf 774698304369164304) (lf 122609640030244)))) (node (node (node (node (lf 1335431) (lf 1004410480989077554) (lf 1335431) (lf 1335431)) (node (lf 5436399685) (lf 1098992666072973360) (lf 5436399685) (lf 5436399685)) (lf 2056315) (lf 1080943082922754064)) (node (node (lf 26939175837705) (lf 1062942977795899400) (lf 26939175837705) (lf 26939175837705)) (lf 14295916741) (lf 3359023) (lf 442408)) (node (node (lf 95668720124038) (lf 107756703219732) (lf 95668720124038) (lf 95668720124038)) (lf 106994141370981130044981282) (lf 3506553) (lf 11543707692)) (node (node (lf 7717969971) (lf 1098976173398310948) (lf 7717969971) (lf 7717969971)) (lf 9298240007368016167084) (lf 13087653934) (lf 15033368672))) (node (node (node (lf 13221601413) (lf 122608834904134) (lf 13221601413) (lf 13221601413)) (node (lf 61028197556295) (lf 9003074055346641010738) (lf 61028197556295) (lf 61028197556295)) (lf 16980599021) (lf 954848888546983964)) (node (node (lf 14161436819) (lf 1062958370958917640) (lf 14161436819) (lf 14161436819)) (lf 15034138836) (lf 3473723) (lf 15033172008)) (node (node (lf 90068884532266470469812234) (lf 115454224236564) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 7315726437) (lf 107212047712272) (lf 8855446056262632734764)) (node (node (lf 1531963) (lf 1098999263142838308) (lf 1531963) (lf 1531963)) (lf 62129722695729) (lf 15033983072) (lf 1004410478438940684))) (node (node (node (lf 10403029131) (lf 76968229961736) (lf 10403029131) (lf 10403029131)) (node (lf 15034097808) (lf 945864780378947654) (lf 15034097808) (lf 15034097808)) (lf 8658067577) (lf 9297942725255005323292)) (node (node (lf 14698373275) (lf 76972793561100) (lf 14698373275) (lf 14698373275)) (lf 68725987057749) (lf 3162451) (lf 131949449314344)) (node (node (lf 59926403915789) (lf 1098987168514752532) (lf 59926403915789) (lf 59926403915789)) (lf 16577781927) (lf 107212853133340) (lf 11677925422)) (node (node (lf 16980074653) (lf 990885382684278826) (lf 16980074653) (lf 16980074653)) (lf 16846332147) (lf 6420169578360718196752) (lf 122610311200788))) (node (node (node (lf 6346382602072256233604) (lf 97859890610184) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 8043744303020015894674) (lf 3211543) (lf 954857684640038952)) (node (node (lf 1826959) (lf 9002812825677532119052) (lf 1826959) (lf 1826959)) (lf 1135030266232471708) (lf 3228003) (lf 963864884029079596)) (node (node (lf 130853629116558) (lf 891806189405683748) (lf 130853629116558) (lf 130853629116558)) (lf 15906726059) (lf 119859854393384) (lf 983094)) (node (node (lf 1728707) (lf 9003074050948594499626) (lf 1728707) (lf 1728707)) (lf 138554908754132) (lf 7822194185559232315408) (lf 134155384815652)))) (node (node (node (node (lf 1597587) (lf 1004418177570586674) (lf 1597587) (lf 1597587)) (node (lf 5436399625) (lf 1098999263142838320) (lf 5436399625) (lf 5436399625)) (lf 8255332411) (lf 123154966773776)) (node (node (lf 82209907429036952849072136) (lf 114354578391048) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 14832804037) (lf 3309873) (lf 138546787041320)) (node (node (lf 26940786663461) (lf 129749620129812) (lf 26940786663461) (lf 26940786663461)) (lf 1876163) (lf 3375485) (lf 1080958476085739564)) (node (node (lf 133052920774802) (lf 1062957271447273508) (lf 133052920774802) (lf 133052920774802)) (lf 1135039063399366828) (lf 107214866595898) (lf 16912449656))) (node (node (node (lf 2617434119) (lf 1062972121162809418) (lf 2617434119) (lf 2617434119)) (node (lf 6510223439) (lf 8707755023276515573828) (lf 6510223439) (lf 6510223439)) (lf 16980484317) (lf 6420241642551826022428)) (node (node (lf 3691175943) (lf 134148204068872) (lf 3691175943) (lf 3691175943)) (lf 9224371956933029675210) (lf 3547567) (lf 131948912164904)) (node (node (lf 8633913990596238000266) (lf 891810587452260372) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7315693605) (lf 878304191582781456) (lf 9298239971626505338924)) (node (node (lf 11585104751532957843482) (lf 91266444820518) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 111225898279995991998988336) (lf 117660831105102) (lf 122604942589964))) (node (node (node (lf 11476885643) (lf 936825693675814920) (lf 11476885643) (lf 11476885643)) (node (lf 1728595) (lf 1098987168515031110) (lf 1728595) (lf 1728595)) (lf 8658034785) (lf 116558702215196)) (node (node (lf 51129237020685) (lf 765688905688498188) (lf 51129237020685) (lf 51129237020685)) (lf 123709890978005) (lf 3490135) (lf 6862972516317008347180)) (node (node (lf 15906218125) (lf 1098992666072973332) (lf 15906218125) (lf 15906218125)) (lf 62129454227497) (lf 981891931620196380) (lf 954858786567913518)) (node (node (lf 138550948757660) (lf 9002812842170206535722) (lf 138550948757660) (lf 138550948757660)) (lf 16577880243) (lf 79168461406224) (lf 122606686879780))) (node (node (node (lf 774704907278172292) (lf 114354578292744) (lf 774704907278172292) (lf 774704907278172292)) (lf 1744981) (lf 3522845) (lf 1080958476085461032)) (node (node (lf 6509830161) (lf 8707745985290935238668) (lf 6509830161) (lf 6509830161)) (lf 778319) (lf 3244397) (lf 1135001672419295276)) (node (node (lf 26941189333009) (lf 1098971775351734308) (lf 26941189333009) (lf 26941189333009)) (lf 15772246187) (lf 783720904101576748) (lf 14630469710)) (node (node (lf 116561454579844) (lf 891820483057057840) (lf 116561454579844) (lf 116561454579844)) (lf 8121147479) (lf 774698308798349328) (lf 1004423674323501094))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 122606955855914) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912860231) (lf 108858631045168) (lf 6912860231) (lf 6912860231)) (lf 135805928259798) (lf 783705505234534416)) (node (node (lf 9731956875) (lf 91266444738568) (lf 9731956875) (lf 9731956875)) (lf 46734814781461) (lf 3178789) (lf 11677319208)) (node (node (lf 1400995) (lf 936825695286984716) (lf 1400995) (lf 1400995)) (lf 12987084341976450695248) (lf 3506545) (lf 9297996777246626889772)) (node (node (lf 62125695672337) (lf 6979715108) (lf 62125695672337) (lf 62125695672337)) (lf 13429788191944845590572) (lf 954857689941966892) (lf 14228062292))) (node (node (node (lf 2483101701) (lf 1004413780731969604) (lf 2483101701) (lf 2483101701)) (node (lf 7047094281) (lf 8117459203021131530290) (lf 7047094281) (lf 7047094281)) (lf 9298289549712696230074) (lf 1080943083460100112)) (node (node (lf 13959831692) (lf 891820483057057800) (lf 13959831692) (lf 13959831692)) (lf 12618104422856248573974) (lf 3408183) (lf 1080966172666970152)) (node (node (lf 57727112241161) (lf 91266444738580) (lf 57727112241161) (lf 57727112241161)) (lf 1990891) (lf 3359103) (lf 8855392013067104190508)) (node (node (lf 7852040213) (lf 1098987168514752548) (lf 7852040213) (lf 7852040213)) (lf 16175194343) (lf 107214866939962) (lf 122608700391432))) (node (node (node (lf 108862792384647) (lf 1099000918718709842) (lf 108862792384647) (lf 108862792384647)) (node (lf 62127843434513) (lf 9003002007648207601732) (lf 62127843434513) (lf 62127843434513)) (lf 1007727) (lf 8043555121041219354652)) (node (node (lf 6107144219) (lf 909804095509004300) (lf 6107144219) (lf 6107144219)) (lf 1810525) (lf 3162443) (lf 117655797940264)) (node (node (lf 59926672416811) (lf 945863679390810132) (lf 59926672416811) (lf 59926672416811)) (lf 16443547845) (lf 981891930814890000) (lf 102266258800686)) (node (node (lf 16845856939) (lf 7674737338654227218470) (lf 16845856939) (lf 16845856939)) (lf 16175186128) (lf 117660831383638) (lf 14965669908))) (node (node (node (lf 9887652990688889487364) (lf 107756703088648) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102158438002440724053245970) (lf 945870277937086544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3244301) (lf 138548935098396)) (node (node (lf 14832345229) (lf 9002776796880513089548) (lf 14832345229) (lf 14832345229)) (lf 139103322218709) (lf 3440993) (lf 8855220876281263800364)) (node (node (lf 96218744414351) (lf 1099008059235991572) (lf 96218744414351) (lf 96218744414351)) (lf 1925227) (lf 107213926793256) (lf 8855446057362144362542)) (node (node (lf 565315) (lf 8707746001783609655338) (lf 565315) (lf 565315)) (lf 2007157) (lf 79172890591248) (lf 122608834625572)))) (node (node (node (node (lf 1597573) (lf 122609103093808) (lf 1597573) (lf 1597573)) (node (lf 117661100425350) (lf 990906273405468720) (lf 117661100425350) (lf 117661100425350)) (lf 1693419988264583272) (lf 783705508053106704)) (node (node (lf 11745222791) (lf 891806189405683720) (lf 11745222791) (lf 11745222791)) (lf 64327672045589) (lf 3326245) (lf 95665565057064)) (node (node (lf 1368103) (lf 1062926485121990668) (lf 1368103) (lf 1368103)) (lf 12987084341976450596896) (lf 3408249) (lf 119858310889516)) (node (node (lf 1466419) (lf 891810587452260388) (lf 1466419) (lf 1466419)) (lf 132507057823917) (lf 1008913530458210348) (lf 14630715482))) (node (node (node (lf 2483200005) (lf 1062972120760156228) (lf 2483200005) (lf 2483200005)) (node (lf 119860392116362) (lf 9002947954557074407474) (lf 119860392116362) (lf 119860392116362)) (lf 14020102025499227619420) (lf 85765531172892)) (node (node (lf 5570453523) (lf 1098986069003108360) (lf 5570453523) (lf 5570453523)) (lf 1761493) (lf 3359035) (lf 14227767336)) (node (node (lf 57727649128457) (lf 107756703318036) (lf 57727649128457) (lf 57727649128457)) (lf 1597603) (lf 3506559) (lf 963864886311043116)) (node (node (lf 11437512784544503578662) (lf 114356189265956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1080995317913796782) (lf 14228676692) (lf 122604941901836))) (node (node (node (lf 5033271307) (lf 129757338239080) (lf 5033271307) (lf 5033271307)) (node (lf 62128917192721) (lf 7748569368537659473990) (lf 62128917192721) (lf 62128917192721)) (lf 2023663) (lf 9297933718055750565916)) (node (node (lf 14698127515) (lf 76969035464716) (lf 14698127515) (lf 14698127515)) (lf 68725718605909) (lf 3440975) (lf 1080987063388209192)) (node (node (lf 26941055082509) (lf 909835981346619412) (lf 26941055082509) (lf 26941055082509)) (lf 16040911047) (lf 1135014318145765392) (lf 116559910174766)) (node (node (lf 1532077) (lf 1098969576328986662) (lf 1532077) (lf 1532077)) (lf 7852679219) (lf 138551552344184) (lf 122609103093780))) (node (node (node (lf 86321394720901) (lf 91262015537160) (lf 86321394720901) (lf 86321394720901)) (node (lf 133605361377491) (lf 9003002015344788996178) (lf 133605361377491) (lf 133605361377491)) (lf 3522833) (lf 837764092583575592)) (node (node (lf 86441664369572614215221262) (lf 1062926485121531916) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1008927827197329564) (lf 3539297) (lf 11543167020)) (node (node (lf 96218677297294) (lf 1098969576328445988) (lf 96218677297294) (lf 96218677297294)) (lf 16040960235) (lf 1335336) (lf 1135002771931463726)) (node (node (lf 1614019) (lf 936842187961401386) (lf 1614019) (lf 1614019)) (lf 8389566549) (lf 6862963493724590800912) (lf 122610311200804)))) (node (node (node (node (lf 1597575) (lf 1004411580500721714) (lf 1597575) (lf 1597575)) (node (lf 7047012421) (lf 1062964968028782640) (lf 7047012421) (lf 7047012421)) (lf 8389615731) (lf 102264245534736)) (node (node (lf 44531361882121) (lf 1098971775351734280) (lf 44531361882121) (lf 44531361882121)) (lf 16443416787) (lf 3457327) (lf 5234933800)) (node (node (lf 126455515504802) (lf 108856349065236) (lf 126455515504802) (lf 126455515504802)) (lf 1892581) (lf 3539321) (lf 138550008840236)) (node (node (lf 3959840787) (lf 891820483057057828) (lf 3959840787) (lf 3959840787)) (lf 1080994218402152620) (lf 1008913530592428078) (lf 138553498501216))) (node (node (node (lf 13154484357) (lf 1099000917913403462) (lf 13154484357) (lf 13154484357)) (node (lf 100949364644900102929465358) (lf 7674737355146901635140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664527069) (lf 1080949679992406044)) (node (node (lf 115460667555987) (lf 1098987168514752520) (lf 115460667555987) (lf 115460667555987)) (lf 1794139) (lf 3506491) (lf 16107044904)) (node (node (lf 6862972516324592599178) (lf 6979715092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 7047258181) (lf 774708755769425936) (lf 1008900882584829996)) (node (node (lf 11584834533905444192282) (lf 129749620686884) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 62129722499121) (lf 16107724912) (lf 1004413776973873164))) (node (node (node (lf 11476770955) (lf 765688905285599240) (lf 11476770955) (lf 11476770955)) (node (lf 16107839632) (lf 990900776652734534) (lf 16107839632) (lf 16107839632)) (lf 8658067569) (lf 10469425180)) (node (node (lf 8043618171440365453450) (lf 1062926485121433612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 53332555767837) (lf 3342675) (lf 1135039055815114792)) (node (node (lf 11611234445) (lf 1098989367538040852) (lf 11611234445) (lf 11611234445)) (lf 15503777959) (lf 878304192388087836) (lf 1008901980485697582)) (node (node (lf 1417373) (lf 93465468076074) (lf 1417373) (lf 1417373)) (lf 16443662547) (lf 8855139796094808195088) (lf 14966128660))) (node (node (node (lf 702640716170477700) (lf 107756703219720) (lf 702640716170477700) (lf 702640716170477700)) (lf 8929188018558074372242) (lf 3391773) (lf 963864884028997672)) (node (node (lf 14899429518) (lf 7305793435686459179020) (lf 14899429518) (lf 14899429518)) (lf 794719) (lf 3309923) (lf 1008900880973873196)) (node (node (lf 26941189365801) (lf 936842186350477348) (lf 26941189365801) (lf 26941189365801)) (lf 16040943819) (lf 123158389325864) (lf 123157785346106)) (node (node (lf 11953940565910645915652) (lf 936846584397054000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 134706416615636) (lf 7895981161854204739600) (lf 1004400584578973734)))) (node (node (node (node (lf 7158066364012550996100) (lf 1004423675128807474) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7047012361) (lf 129749620686896) (lf 7047012361) (lf 7047012361)) (lf 8255266875) (lf 131951059927056)) (node (node (lf 114908697059469) (lf 6979715080) (lf 114908697059469) (lf 114908697059469)) (lf 16443482325) (lf 3375413) (lf 12482723880)) (node (node (lf 22542605918217) (lf 134148203511828) (lf 22542605918217) (lf 22542605918217)) (lf 1876131) (lf 3391869) (lf 94566053691436)) (node (node (lf 1089973376418857106) (lf 1098986069003108388) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1957999) (lf 963877535123947578) (lf 9298140914424935563348))) (node (node (node (lf 4765048839) (lf 1004423677142073424) (lf 4765048839) (lf 4765048839)) (node (lf 7583965263) (lf 9002902928456405270596) (lf 7583965263) (lf 7583965263)) (lf 1139548161054703836) (lf 774704901438930972)) (node (node (lf 5838921751) (lf 76968230027276) (lf 5838921751) (lf 5838921751)) (lf 8191345281055680184474) (lf 3178821) (lf 8053702696)) (node (node (lf 8633913991695749628042) (lf 936846584397053972) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7852564517) (lf 13087408144) (lf 1135001672419835948)) (node (node (lf 12550824107) (lf 801732000116785190) (lf 12550824107) (lf 12550824107)) (lf 111225898279995991730552880) (lf 123158389325902) (lf 1062972117002059788))) (node (node (node (lf 13624500363) (lf 76972793364488) (lf 13624500363) (lf 13624500363)) (node (lf 50033618231379) (lf 9003074066341757288518) (lf 50033618231379) (lf 50033618231379)) (lf 8657969249) (lf 117658213859356)) (node (node (lf 10477894764999764770828) (lf 7305676342096147333132) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 139103322218715) (lf 3490139) (lf 95669054717996)) (node (node (lf 129753983303820) (lf 990907372917112852) (lf 129753983303820) (lf 129753983303820)) (lf 8121098345) (lf 1008913529384468508) (lf 9298113871936450363438)) (node (node (lf 516155) (lf 7305793452179133595690) (lf 516155) (lf 516155)) (lf 16846315731) (lf 837748699420753936) (lf 122606955348004))) (node (node (node (lf 774704907479523460) (lf 6979616776) (lf 774704907479523460) (lf 774704907479523460)) (lf 51132995625029) (lf 3359007) (lf 94566053412904)) (node (node (lf 303139) (lf 891789699013197836) (lf 303139) (lf 303139)) (lf 1843423) (lf 3342701) (lf 7822257251347178405932)) (node (node (lf 62125695688745) (lf 97859890708516) (lf 62125695688745) (lf 62125695688745)) (lf 1941613) (lf 878297596391964716) (lf 15033172046)) (node (node (lf 125357547602052) (lf 936856480001851440) (lf 125357547602052) (lf 125357547602052)) (lf 8121147447) (lf 9297933711458680799248) (lf 1099000915765919782))))) (node (node (node (node (node (lf 1106053) (lf 1062972119015325738) (lf 1106053) (lf 1106053)) (node (lf 5839052807) (lf 1062958370958917680) (lf 5839052807) (lf 5839052807)) (lf 13872528070710259515496) (lf 7822203192758487072784)) (node (node (lf 9731956871) (lf 1098969576328445960) (lf 9731956871) (lf 9731956871)) (lf 64327135158293) (lf 3195173) (lf 95662746484776)) (node (node (lf 1466531) (lf 8707800028486463782924) (lf 1466531) (lf 1466531)) (lf 12986944728738600452128) (lf 3539313) (lf 11543363628)) (node (node (lf 62125695639569) (lf 129749620228132) (lf 62125695639569) (lf 62125695639569)) (lf 139104396091627) (lf 954870334929666092) (lf 138552693194836))) (node (node (node (lf 1409392645) (lf 1004418178778546244) (lf 1409392645) (lf 1409392645)) (node (lf 1477237857751449608) (lf 9002902918560800620594) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 2072701) (lf 9298239956233342550032)) (node (node (lf 1204243) (lf 936856480001851400) (lf 1204243) (lf 1204243)) (lf 14430134471) (lf 3424567) (lf 102262634922024)) (node (node (lf 26940786647049) (lf 1098969576328445972) (lf 26940786647049) (lf 26940786647049)) (lf 1925315) (lf 3383707) (lf 954857687056285740)) (node (node (lf 169332575715364) (lf 936859778536783908) (lf 169332575715364) (lf 169332575715364)) (lf 16175194287) (lf 1135014320964337722) (lf 122608834625544))) (node (node (node (lf 1140924423) (lf 122610311299164) (lf 1140924423) (lf 1140924423)) (node (lf 7584096337) (lf 1062957271447568452) (lf 7584096337) (lf 7584096337)) (lf 115457138689183988937637950) (lf 8264916049926136627228)) (node (node (lf 6107389979) (lf 1062926485121302540) (lf 6107389979) (lf 6107389979)) (lf 53332555817045) (lf 3293515) (lf 1135024762163740712)) (node (node (lf 24741897609229) (lf 990899676335603732) (lf 24741897609229) (lf 24741897609229)) (lf 1892455) (lf 1008913528579162128) (lf 8264979110216524578862)) (node (node (lf 16845856923) (lf 9002902911963730853926) (lf 16845856923) (lf 16845856923)) (lf 16175169744) (lf 1008926176385433690) (lf 122607492284436))) (node (node (node (lf 9887652997285959254020) (lf 108856348934152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102158438020455122562727954) (lf 990906274210873424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3293453) (lf 1080949680529866780)) (node (node (lf 120956816408716) (lf 801717702841729036) (lf 120956816408716) (lf 120956816408716)) (lf 123709890928797) (lf 3473761) (lf 783720901215895596)) (node (node (lf 131403384971431) (lf 91262686642212) (lf 131403384971431) (lf 131403384971431)) (lf 7315742795) (lf 3624206371) (lf 1008901982096457774)) (node (node (lf 581699) (lf 891806191687614506) (lf 581699) (lf 581699)) (lf 68727597867093) (lf 1134986279256391696) (lf 122609103093796)))) (node (node (node (node (lf 1138823) (lf 122609640030256) (lf 1138823) (lf 1138823)) (node (lf 126457193447558) (lf 114356189265968) (lf 126457193447558) (lf 126457193447558)) (lf 1693423836756623464) (lf 9297942718657935556624)) (node (node (lf 783705509597364358) (lf 936842186350477320) (lf 783705509597364358) (lf 783705509597364358)) (lf 64327135043605) (lf 3162407) (lf 1135002771930857512)) (node (node (lf 30239724216359) (lf 9003074034455920082956) (lf 30239724216359) (lf 30239724216359)) (lf 15101305041) (lf 3424633) (lf 123156845821996)) (node (node (lf 3959873587) (lf 936846584397053988) (lf 3959873587) (lf 3959873587)) (lf 139104396091565) (lf 1080971124496269356) (lf 138553095848026))) (node (node (node (lf 4630683653) (lf 1099000917779185732) (lf 4630683653) (lf 4630683653)) (node (lf 128656485138570) (lf 9003001997752602951730) (lf 128656485138570) (lf 128656485138570)) (lf 14020102025499227553884) (lf 837755296490520604)) (node (node (lf 12013756563) (lf 936857579513495560) (lf 12013756563) (lf 12013756563)) (lf 1843415) (lf 3391803) (lf 14362001448)) (node (node (lf 32438747504683) (lf 111055640854548) (lf 32438747504683) (lf 32438747504683)) (lf 8929278100447367282850) (lf 3539327) (lf 8265123224305089069100)) (node (node (lf 11437512784544503578646) (lf 1062963868517138468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1974385) (lf 14362894422) (lf 122604942032908))) (node (node (node (lf 5033517067) (lf 134155384815720) (lf 5033517067) (lf 5033517067)) (node (lf 132506252353681) (lf 936857581124190278) (lf 132506252353681) (lf 132506252353681)) (lf 1958111) (lf 6862972507520915324956)) (node (node (lf 14698111123) (lf 891789696731217932) (lf 14698111123) (lf 14698111123)) (lf 51133398294557) (lf 3457359) (lf 123153356161064)) (node (node (lf 59926672416805) (lf 108858631045140) (lf 59926672416805) (lf 59926672416805)) (lf 16040911015) (lf 878296495806578716) (lf 123156980039726)) (node (node (lf 1532061) (lf 891806189405732906) (lf 1532061) (lf 1532061)) (lf 7718199347) (lf 702640709391581200) (lf 122609505796116))) (node (node (node (lf 95117487743109) (lf 93461307228168) (lf 95117487743109) (lf 95117487743109)) (node (lf 133605092909203) (lf 1098999263142936668) (lf 133605092909203) (lf 133605092909203)) (lf 3293461) (lf 11543085096)) (node (node (lf 1269903) (lf 1098955282677366796) (lf 1269903) (lf 1269903)) (lf 1135030266232520860) (lf 3162467) (lf 94563234922540)) (node (node (lf 130853629149350) (lf 93461709930532) (lf 130853629149350) (lf 130853629149350)) (lf 16846266603) (lf 1597480) (lf 15033172022)) (node (node (lf 1630403) (lf 8707800044979138199594) (lf 1630403) (lf 1630403)) (lf 139104664461525) (lf 94567664025616) (lf 14966128676)))) (node (node (node (node (lf 1204363) (lf 1004413779524010034) (lf 1204363) (lf 1204363)) (node (lf 4765294601) (lf 1098993765584617520) (lf 4765294601) (lf 4765294601)) (lf 8389615707) (lf 8855274904083629555728)) (node (node (lf 82209907356971112272592904) (lf 107756703318024) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 121510330785989) (lf 3178801) (lf 131948911968296)) (node (node (lf 1035923583015338118) (lf 114354578292756) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1925349) (lf 3187075) (lf 954857684640317484)) (node (node (lf 102266595197074) (lf 936856480001851428) (lf 102266595197074) (lf 102266595197074)) (lf 1135039063399415980) (lf 1597494) (lf 16107110512))) (node (node (node (lf 2617319431) (lf 1004423676739420234) (lf 2617319431) (lf 2617319431)) (node (lf 100949364644900102929432590) (lf 7748524331441874059332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980549869) (lf 85769960357916)) (node (node (lf 5704491029) (lf 114356189265928) (lf 5704491029) (lf 5704491029)) (lf 51133398278219) (lf 3522875) (lf 983080)) (node (node (lf 8633913991695816810658) (lf 134148203610132) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 7047258149) (lf 878296495001272336) (lf 9298167914032467279916)) (node (node (lf 11585104751532957909034) (lf 134148204068900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 62129454063665) (lf 1597560) (lf 1004418175020449804))) (node (node (node (lf 13624254603) (lf 882782497342062600) (lf 13624254603) (lf 13624254603)) (node (lf 131956429430928) (lf 9003002008747719229510) (lf 131956429430928) (lf 131956429430928)) (lf 8658067553) (lf 102265050841116)) (node (node (lf 1286173) (lf 1098955282677268492) (lf 1286173) (lf 1286173)) (lf 68725987057693) (lf 3490133) (lf 138546787581992)) (node (node (lf 15906218155) (lf 990906273405468692) (lf 15906218155) (lf 15906218155)) (lf 1108016365720617126) (lf 13087506460) (lf 95665565319214)) (node (node (lf 2072749) (lf 1062942977795948586) (lf 2072749) (lf 2072749)) (lf 16443662515) (lf 774698303698042896) (lf 129757338238996))) (node (node (node (lf 774698310208405636) (lf 108856349065224) (lf 774698310208405636) (lf 774698310208405636)) (lf 8929206032956583854226) (lf 3473693) (lf 981879282806915112)) (node (node (lf 2214830097) (lf 7674728317161321299980) (lf 2214830097) (lf 2214830097)) (lf 778331) (lf 3342691) (lf 1080958476085542956)) (node (node (lf 26941189365777) (lf 93465468026916) (lf 26941189365777) (lf 26941189365777)) (lf 16040943787) (lf 131954482479144) (lf 131953878499386)) (node (node (lf 125908377182341) (lf 1062947375842476080) (lf 125908377182341) (lf 125908377182341)) (lf 1135041812513980628) (lf 8264916043329066860560) (lf 1004410480183771174)))) (node (node (node (node (lf 1089541) (lf 122607492726834) (lf 1089541) (lf 1089541)) (node (lf 7047094341) (lf 134148204068912) (lf 7047094341) (lf 7047094341)) (lf 8255135803) (lf 9664659472)) (node (node (lf 9731948684) (lf 129749620228104) (lf 9731948684) (lf 9731948684)) (lf 16443416773) (lf 3391797) (lf 102259816349736)) (node (node (lf 57727112241189) (lf 801731996492808212) (lf 57727112241189) (lf 57727112241189)) (lf 1925351) (lf 3416479) (lf 7896161321232462676012)) (node (node (lf 3422855189) (lf 936857579513495588) (lf 3422855189) (lf 3422855189)) (lf 7584211023) (lf 981891933633462330) (lf 14965440520))) (node (node (node (lf 11208351879) (lf 1004423677276291154) (lf 11208351879) (lf 11208351879)) (node (lf 5436465169) (lf 936856481612562500) (lf 5436465169) (lf 5436465169)) (lf 1056891) (lf 6862963500321660567580)) (node (node (lf 10256777044238822162438) (lf 765688905285664780) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 9224371956933029675162) (lf 3227973) (lf 138546787237928)) (node (node (lf 1417261) (lf 97863514603540) (lf 1417261) (lf 1417261)) (lf 6778560549) (lf 107212048023568) (lf 11677384750)) (node (node (lf 12550824091) (lf 9002812839971183280166) (lf 12550824091) (lf 12550824091)) (lf 132507192107217) (lf 131954482479182) (lf 14965571604))) (node (node (node (lf 1155085) (lf 1062926485121237000) (lf 1155085) (lf 1155085)) (node (lf 63228026216531) (lf 9002947967751213940810) (lf 63228026216531) (lf 63228026216531)) (lf 3162371) (lf 119857237147676)) (node (node (lf 10478164982626875818004) (lf 7674611223571009454092) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 139103053766869) (lf 3318163) (lf 7822203208151649861676)) (node (node (lf 26941189349415) (lf 1098993765584617492) (lf 26941189349415) (lf 26941189349415)) (lf 66528037642281) (lf 107212853674012) (lf 963865985822670894)) (node (node (lf 516151) (lf 7674728333653995716650) (lf 516151) (lf 516151)) (lf 16846315699) (lf 9664004112) (lf 14965669924))) (node (node (node (lf 1171471) (lf 129749620129800) (lf 1171471) (lf 1171471)) (lf 64327672045651) (lf 3440927) (lf 1135001672419213352)) (node (node (lf 319523) (lf 8707754992490189996044) (lf 319523) (lf 319523)) (lf 1827035) (lf 3441009) (lf 8264979109117012951084)) (node (node (lf 62125695688721) (lf 108856349163556) (lf 62125695688721) (lf 62125695688721)) (lf 68727060930605) (lf 107213926875180) (lf 16107044942)) (node (node (lf 1026937276495052932) (lf 945863679390810160) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7986667575) (lf 783705503623921680) (lf 122606955397162))))) (node (node (node (node (node (lf 1138821) (lf 122608700391472) (lf 1138821) (lf 1138821)) (node (lf 47834057990151) (lf 1062960569982206000) (lf 47834057990151) (lf 47834057990151)) (lf 13872528070710259515496) (lf 8043564121643404345360)) (node (node (lf 11745239183) (lf 93461709930504) (lf 11745239183) (lf 11745239183)) (lf 64327672045637) (lf 3227941) (lf 1008901980485435432)) (node (node (lf 3020234789) (lf 9002947933666353479692) (lf 3020234789) (lf 3020234789)) (lf 12987084341976450695200) (lf 3252619) (lf 116559775957036)) (node (node (lf 11216124826914795094032) (lf 134148203610148) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 132507057873069) (lf 1008900880973791267) (lf 119861129461846))) (node (node (node (lf 2483134469) (lf 1004423676336767044) (lf 2483134469) (lf 2483134469)) (node (lf 12175328519691862294538) (lf 8117477217419641045042) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727329366109) (lf 774704900767809564)) (node (node (lf 3422724115) (lf 107759119400968) (lf 3422724115) (lf 3422724115)) (lf 16577650887) (lf 3506487) (lf 1135009369000722472)) (node (node (lf 57727649128485) (lf 1062942977795899412) (lf 57727649128485) (lf 57727649128485)) (lf 1925283) (lf 3408255) (lf 9298113870836938735660)) (node (node (lf 169332575715348) (lf 1098989367538040868) (lf 169332575715348) (lf 169332575715348)) (lf 16040943791) (lf 1597518) (lf 122610311200776))) (node (node (node (lf 2751602697) (lf 1062972122370768988) (lf 2751602697) (lf 2751602697)) (node (lf 6510223377) (lf 1098986069003403332) (lf 6510223377) (lf 6510223377)) (lf 2056431) (lf 8855211860285916020764)) (node (node (lf 10537361555) (lf 1098955282677137420) (lf 10537361555) (lf 10537361555)) (lf 68725987057755) (lf 3342667) (lf 1008926169741606952)) (node (node (lf 59926403964965) (lf 107759119400980) (lf 59926403964965) (lf 59926403964965)) (lf 7047274567) (lf 1080971122617221136) (lf 9297996778346138517550)) (node (node (lf 138001260109979) (lf 9002956955159259398182) (lf 138001260109979) (lf 138001260109979)) (lf 1990771) (lf 1080987068958376032) (lf 122608700391444))) (node (node (node (lf 86321394720907) (lf 6979485704) (lf 86321394720907) (lf 86321394720907)) (node (lf 102158438020456222074355730) (lf 9003002014245277368400) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3326221) (lf 783720896249823272)) (node (node (lf 270359) (lf 936825693676109836) (lf 270359) (lf 270359)) (lf 139103322218653) (lf 3490145) (lf 9297942734051098345516)) (node (node (lf 131403384971407) (lf 936839987327189028) (lf 131403384971407) (lf 131403384971407)) (lf 7315742763) (lf 4496736296) (lf 9298167915131978907694)) (node (node (lf 614467) (lf 8707755008982864412714) (lf 614467) (lf 614467)) (lf 8389599349) (lf 6420241635954756255760) (lf 122609505796132)))) (node (node (node (node (lf 1204359) (lf 122610311200816) (lf 1204359) (lf 1204359)) (node (lf 1035945575395639430) (lf 1062963868517138480) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1693423836756607080) (lf 9664118800)) (node (node (lf 1187857) (lf 93465468026888) (lf 1187857) (lf 1187857)) (lf 12544308438262509879316) (lf 3326251) (lf 102258474139688)) (node (node (lf 88859811084653856798556166) (lf 3221520404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123709958095056) (lf 3449251) (lf 131952938975276)) (node (node (lf 3691405331) (lf 97863514603556) (lf 3691405331) (lf 3691405331)) (lf 1135039063399416036) (lf 878304193596047406) (lf 131956428636256))) (node (node (node (lf 4630814725) (lf 1004423676470984774) (lf 4630814725) (lf 4630814725)) (node (lf 1053962173196812426) (lf 1098976173398753330) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 14020102025498824900700) (lf 10469310492)) (node (node (lf 14161240211) (lf 108858631045128) (lf 14161240211) (lf 14161240211)) (lf 1843413) (lf 3440955) (lf 14630469672)) (node (node (lf 90068884478223274941366282) (lf 114354578391060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1876069) (lf 878287698908119056) (lf 9298140892434703007788)) (node (node (lf 11437512784544503480342) (lf 1098992666072973348) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 62129722695761) (lf 14631329882) (lf 1004396184787566604))) (node (node (node (lf 9597722763) (lf 76967156219912) (lf 9597722763) (lf 9597722763)) (node (lf 16107962577) (lf 8117513257211776352326) (lf 16107962577) (lf 16107962577)) (lf 137455464202462) (lf 95667980976156)) (node (node (lf 14698111115) (lf 936825693676011532) (lf 14698111115) (lf 14698111115)) (lf 68725718605853) (lf 3490127) (lf 1135030259721961512)) (node (node (lf 59926672416781) (lf 1062958370958917652) (lf 59926672416781) (lf 59926672416781)) (lf 16577781959) (lf 878297595318222876) (lf 131953073193006)) (node (node (lf 2072763) (lf 936842186350526506) (lf 2072763) (lf 2072763)) (lf 16577896691) (lf 6346382602065745772560) (lf 122609640030228))) (node (node (node (lf 95118293082253) (lf 3221520392) (lf 95118293082253) (lf 95118293082253)) (lf 8929206034056162730178) (lf 3326229) (lf 94563234840616)) (node (node (lf 1826971) (lf 8707664920497642422284) (lf 1826971) (lf 1826971)) (lf 1135028616763703452) (lf 3195235) (lf 954857684640120876)) (node (node (lf 130853629149326) (lf 801734195516096548) (lf 130853629149326) (lf 130853629149326)) (lf 15906726091) (lf 116561319460904) (lf 16107044918)) (node (node (lf 1663171) (lf 1062942977796407338) (lf 1663171) (lf 1663171)) (lf 138554908754148) (lf 774698305979777040) (lf 129757338239012)))) (node (node (node (node (lf 1597579) (lf 1004417078058942514) (lf 1597579) (lf 1597579)) (node (lf 7047094343) (lf 1062970465587003440) (lf 7047094343) (lf 7047094343)) (lf 8389615675) (lf 9664315408)) (node (node (lf 82209907429036952849072140) (lf 108856349163528) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 134704470319301) (lf 3211569) (lf 8053506088)) (node (node (lf 126455045701766) (lf 6979616788) (lf 126455045701766) (lf 126455045701766)) (lf 1990885) (lf 3219847) (lf 1008900880974069804)) (node (node (lf 133053390676130) (lf 107759119400996) (lf 133053390676130) (lf 133053390676130)) (lf 1135037413930598572) (lf 13087752250) (lf 138554572243056))) (node (node (node (lf 4764803079) (lf 122609103339594) (lf 4764803079) (lf 4764803079)) (node (lf 1712209) (lf 891820485338775620) (lf 1712209) (lf 1712209)) (lf 16980549853) (lf 1134992876326158364)) (node (node (lf 10182981046450943836164) (lf 129749620686856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 104576584825608357357961242) (lf 3350935) (lf 16912449576)) (node (node (lf 8633859947400709554314) (lf 882803388063301652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 7315693637) (lf 107212047826960) (lf 1080958476622889004)) (node (node (lf 11585104751532957909018) (lf 1099008059235991588) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 111225898279995991999184976) (lf 16913031292) (lf 1004423672578670604))) (node (node (node (lf 11476787339) (lf 891789696731021320) (lf 11476787339) (lf 11476787339)) (node (lf 131956429430928) (lf 1062958370959196230) (lf 131956429430928) (lf 131956429430928)) (lf 8658034801) (lf 10469621788)) (node (node (lf 15944730714125) (lf 8707610877302113878028) (lf 15944730714125) (lf 15944730714125)) (lf 68725718556701) (lf 3424599) (lf 783720896786710572)) (node (node (lf 130303739125901) (lf 114356189265940) (lf 130303739125901) (lf 130303739125901)) (lf 7584161895) (lf 107212853329948) (lf 1135002771931119662)) (node (node (lf 2072733) (lf 8707664936990316838954) (lf 2072733) (lf 2072733)) (lf 16577880275) (lf 783705503087001616) (lf 134155384815636))) (node (node (node (lf 774704907479523466) (lf 111055640756232) (lf 774704907479523466) (lf 774704907479523466)) (lf 8929206034056095482002) (lf 3490077) (lf 1008900880973791272)) (node (node (lf 6509830173) (lf 882782499758440460) (lf 6509830173) (lf 6509830173)) (lf 778327) (lf 3178861) (lf 94566053494828)) (node (node (lf 62125695688749) (lf 1062942977795899428) (lf 62125695688749) (lf 62125695688749)) (lf 16846250155) (lf 138551552344104) (lf 12483231802)) (node (node (lf 125358554259650) (lf 1098976173398310960) (lf 125358554259650) (lf 125358554259650)) (lf 138554908639444) (lf 8855211853688846254096) (lf 1004411579695415334)))) (node (node (node (node (lf 872488965) (lf 1099000916571226162) (lf 872488965) (lf 872488965)) (node (lf 5436383241) (lf 1099008059235991600) (lf 5436383241) (lf 5436383241)) (lf 16980599003) (lf 138548129792016)) (node (node (lf 114358941237388) (lf 97863514603528) (lf 114358941237388) (lf 114358941237388)) (lf 1098999269653364932) (lf 3522869) (lf 954865381221548072)) (node (node (lf 26940786663433) (lf 882796790993436692) (lf 26940786663433) (lf 26940786663433)) (lf 1990887) (lf 3441021) (lf 8043735273822407524396)) (node (node (lf 7852154917) (lf 108858631045156) (lf 7852154917) (lf 7852154917)) (lf 7449731119) (lf 1008913531397734458) (lf 14965571592))) (node (node (node (lf 13355835527) (lf 122609640210514) (lf 13355835527) (lf 13355835527)) (node (lf 62128917192783) (lf 8117513256112264724548) (lf 62128917192783) (lf 62128917192783)) (lf 1056887) (lf 94568469331996)) (node (node (lf 1269787) (lf 801717702841499660) (lf 1269787) (lf 1269787)) (lf 9224371956933029609626) (lf 3342661) (lf 116556286296104)) (node (node (lf 26941055131685) (lf 1062947375842476052) (lf 26941055131685) (lf 26941055131685)) (lf 16443613413) (lf 954870333050617872) (lf 1008901980485500974)) (node (node (lf 16845856947) (lf 7748515307749944885286) (lf 16845856947) (lf 16845856947)) (lf 16175186156) (lf 13087211598) (lf 122606686879764))) (node (node (node (lf 24740152582149) (lf 2416082952) (lf 24740152582149) (lf 24740152582149)) (node (lf 50033618214931) (lf 9003002010946742485066) (lf 50033618214931) (lf 50033618214931)) (lf 3293443) (lf 123155772080156)) (node (node (lf 10478164982626875817996) (lf 765688909446594572) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 121510733455517) (lf 3375457) (lf 7895990184446622285868)) (node (node (lf 91277957943850287122169870) (lf 1098999263142838292) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 7584161833) (lf 1135014318951071772) (lf 9298122879135705120814)) (node (node (lf 516143) (lf 8117450191423830261802) (lf 516143) (lf 516143)) (lf 16309182643) (lf 79170072018960) (lf 122607492284452))) (node (node (node (lf 5301739535) (lf 134148203511816) (lf 5301739535) (lf 5301739535)) (lf 51132995624981) (lf 3490079) (lf 95661135872040)) (node (node (lf 352291) (lf 9002902897670079692812) (lf 352291) (lf 352291)) (lf 1827031) (lf 3457393) (lf 8855274919476792344620)) (node (node (lf 26941055115281) (lf 114354578391076) (lf 26941055115281) (lf 26941055115281)) (lf 13429788193594314408036) (lf 13087637548) (lf 119860995244116)) (node (node (lf 1026937276495052932) (lf 107759119401008) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577880279) (lf 6862972500923845558288) (lf 1004410480452206634))))))
set_option maxRecDepth 524288 in
private def p15011 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3040db84b308ee2a7c157878295a31e4416a866088571e44125877708a610ac3304acf88aa10aa566c3dd0579133626684e4959706341704ac781762b1a564c185030619ea563c2f703b60ff40c681ad155312a4222451b88aa146a265c1f103de0aea221c3eb016a257a216caa909950ee61be818304961154548842d09ca110c1dc442b85aa10aa15bc0c3056d1186230822683ff00c40ff4ac181da0282235c35f008e11aa23dc3ff089d08ce1cf823287b30f64227446188c211ea55bc2d508aa0c22555c371026923760a588dc9553135c151442d88b610b45484a9d806207e2543c16b02e20e9c09c40df81be0c1654a84e1060924ae24584be8a5b020411a442188420b02295c3c502b2028a294c38b065901a603680690035149e16082bf04d20bc2292c20107fa02ec1514523919e237409f88e68a430c5c0cc451d88f2148223ac15111b9025e06f8475012d146e21683088a2f0d040fb451585ce0c3a1ccc087158d02661cc809880ab015403c422584020892287c0e30145140e27385028a0f132411a446b813211ac1dd4475873211d2216c42d0a0b13d427045018246260a23ec48f08f9000e001847a88d711ac28244ff850224aa274c85f050a21fa26ec37d00c223aa1dcc4ff0771136e0808ac8860f116418344b985fa2b020f1c1e31551057e19a8a86825f077c0af40ff81fe04ba184c2f3061106be0ee81ae821f03f408741ab83ba06aa0dac1db036905860ef816083e7078c0f9426383d2098a133c1e904cd08ce17c823288e712e423944b5897212d2254c4b90951127e25c849e88d712e423540eb89d203aa26ac4e909a911de2748476899f13a426744c189d2136a25bc4e90981122e25b848a88cf12dc233400389ba000a232c4dd08c913fe28084fe899b140426644938a02124a26bc50f09ad13d628e851a895b1474256449d8a3a1272276c52509d9117e292845e8993149426444ab8a4a12aa250c5250941118e2838462817b145c05e44978a2e125a23fc51508fd117628a845c89a3145426844458a5a1112279c527088913c6295844489df14a422244ed8a461112188c4f106211206277831088ff13b4188447d89ea0c4223dc4f3062103ae23f80ea88e71204075447188fa03aa22fc47b01d502f623880bc8007117c001445d88ba000a215c0f705e60c24270851d08e6030406e851b082e10ac26f8525095606840db41b383b606ca0dbc1db036d06e60ed81b8856f0bd415b42a385ee0a8a11ac2f90469089e0f3822684cb07a41324a9985e60c1a181c2f306050c16179830483ff07ac0ff4a9181f22a724eac36915550f7e0f78a9881630f7c05842e183b62a4215cc03114e904ce17089d48207040c0994137820604da09ac103026909be17e82b883f307ac0fc41f783d607da115c1ef045508a60f78228832b07c413741178202045a089c101022504e60818138820b04140ca4199820a066213bc1f104ed09c60f882708223040408842a985fe0aa20cbc105032d066e082819a8277040c09d420f83da083a106c1ed041908260f68208841707b4105422d83de08b2117c1ef045d09d60f8827485830bf416042bd85fa0af215dc2fd05750afe17e82be861f0bec187492183da248255ac1f115690cae1958ab6951f04145474ac98222045c1a6816e958f0e940b744d989d21362252c50f09492b1601e80f293830e941df491f923e27020ffc34103fd26fe1c28389065905a6227816901e524860208353041d247e48f8921051a26fa48fc2850502247a561c08714fd28fe1428a3e9583033c04180f2957f11641698a1501ee13ac06e8479897211e2185c2f306152af617f82fb05612aee1d183a106592ae607b82d305e611641838405880a29ae271850d8a1e143250ac2f301ee0b4c18349c792be290c1418a6a938324944e382831381280650089350506285255bc3210026045a247c4b7091d2ad617e82ff04dd2ace1a8834d089d09ce0f88272956311441f3842a955f05b41d483a7065904c607f804902612ab60148aa8955703fc026813095530cdc0f9446d89ba11b2553c33f086a0fba552c43715470a6c1f8446f897e12dc2374423863a0c7c2114aa186a6261254fc0b501b92a76179845b04960c2254dc1ed05fe083a058c0b104ed06b60ee81ac953301541154a97849608fc30b44918a4a124254ac51d08e501ee04380a080ef01dc003807a822b040408a498582022612549c1ed014200fc10744e789d2139a548c41d018a06da547c3df01620662546c08701392a2e1d283c09513007c0498062950f049c09f8108950b0c64189820c950707040794a81870612f427cc50709f107ee00b800703f529fe1d2817094fb1284292850894f729ec0a6814b10b929ee428814f10f929e60298070898b07bc2624a7786ca0e0a262c37900b608b2261c5150985118623084c483fb07ac0fe448d8a2a123253ac1eb03f511a627283998a0211a21cac399062a0e524eac41f01960af24c2c041022d0fde25585250a310fc61fb831707e1236647088d902a22752470c14d029604fc470496d919626140a4896c94e726dc4c3814f11a9042607d810894e316bc12d85ac94df0ad42d740238046213e122823b0ef5008e3c782470c350086010884f003e008c45d484f8042217c013884e80430084012802b10a1) (q (ReplayFast.packedGroup 6 0x7a4141846f1559036617d82fd01aa03644228363109a10dc176436381b2211406a8285084a036442280d505f60bf4175836309a5109617d82fd084a0bb2281c81d0fa6068442644fb85fa08ac1148007062a07f2274c50d0819134e14c8828898f2134247c1a30fd9122617f82fd06dd00be017892b03e50d8e17e83df0452131411583570f720d8c18e8803001a212c54d81491062079419b8a81155911be23780b688cb0efc0788341057202721ddc45b04962a4428183ba886710745728aca87cb06140c186728707082c1048005062629d21c0c43305d10de61e98ab486df07c4058435785fa0bbe1b7822885970bec17e843905d10ace38682c70e150a8622a842e84df056403b426785e60b441f2830704c729ac204422f80962c3207fc0ff033e068442f40ff90c2068c438406386d201240a28227098e123c233848b01fe018c0bc810881230964161809083eb06ec09c4001800207da0d8c41f04dd024613782b50efd01961b88155072d01161b88392803b0de41174001806200740048007000a0c5c1a1834103ea0004022828500ca2c742744065800a001c004801d008a0a141318065121a0a14197827f11aa0c54189831701220f340cc88f08123242409480910212120c10d88ff041e0a8424384f909a202a413382b3033a23c4117852112020c341ab8906812304f40a388e3027206ec58f4065800a001c004801d008a09fc142826300ca26dc4d88a73062a0cbc048822d134d02461b2809108ce13ec1ab8381135e0eb4049c30d049d024602581b11512023c57a89ae80cb00140038009003a01141428263062a0cbc1898065012208b45304091850a02440a58a1e8123012c142812901f602a400e800503d20424241845d006e083452d4065800a001c004801d008a0a141318129065e0544084848908ca0a1413f8315062608b4049806514be286404881b08127024c0d8822314b9024e04880931421019610d8065036208345244263862e2c5a0d8c04b00c5011618b8b1903620c5c197831309a6011418a8313045a086c106894a840b0ba406582f080cb023c57a404580ca258c48c826306d2249c022820484c7098c24180fb079207a423f8347041a253a131c12904c608160cf893e80cb08141b2804b0252054408484830912121c261846509f2089c544806300ca0e041c182b30596023c06a83ad084a094c177895489a70c4c106821b11810d5e1b28131875e0e02000c315065e0c4c00e8009000e00140f48b1b026206c400088c51176231c07d83c906ae120c11688c306ca11fc1a3820d11810d5e0948317065e067c08488bf028e011445e400186260004106821b129d098e0848145124e01160dd819a80030c541978313040a0004022822d12a5011609481510212121c27c848908ca120c26180fb03d2012c1b2804504c60984113400182520544084848709f2120c07d81e9079208b4131821b0001098e1b2847f06ae0e02000c3c902520544084848908ca120c268894b041e0a84131800109a5148617482eb03a2066a269c063012224b2102c21b041a244a0d8c85f10d20c5c0cf819910c104c618b8315065e0c4c00e8009000e00140548a29079214840d1887d10a20814269848f034221c40cd81b1037604c4436420583d2098c13282a10566083c117887510ee0d1c02583650b52081400145218a42068c0d08313043608344c5413186ce05240984a29862e002451488d503322c7e0ce88f094530c5c0048a29136e06740cc8a3094530c5c0048a2910fe2c760ce819911410116025845d008a018a514c317062a0cbc18980051452086c10689a2945302a400e8009000a03ec0a881290212120c0ce8a29006e08340cc8a249453007400481e908ba012c0cc8007045a28a258dc31700122c6458d8b17936a002458b4b1b80120c5c0d181a10332263a58cc961122e067c0cc893c962f06740cc8a2e962b005403c4b13802a01d2055c0ab079a0992588c439072d2c3e0a88108961b0ad41134a7780ca0b3c53b49d5853a07f223ec36908fa2752585c31d072d2c2619183ee960f01240314b05800a29d2581c00903f92c0626c82a295ff0d0c0fb4afd87620e0257dc3d5032d118e231848695f3076c20b84ec925724ac084426d863e083413682a887b30f741ec4af787f606340d54af5861a0942579c24d061d08ce040823295e3112c1df4aef8106021400d4aed8182105c0db4aeb81f2091c1854ae987fa02ec0d74ae7839a2a1a572c4ad09e5280e501821513fd2b8e282842e895312a427548e991d205440a7898291d323a40a688d095c326cc50d814b1215190e16382d50c852b7e1ad86d495bb0df42174adb87f21022057c0af01e52b66002800d00f1032606480f295af014c56ac371026d027e09b805700a6027a569c3d507e52b360bf8061119527d605d83fd01d6129c0d6442b93ea033408240c78856031c3ca4a8f867e0fba4faca8f159a065a063c1cd018d1dc61bb8138818f10943bb8ad30586074c1ca871103060df43b8818d13ea04140048015018e01d40724ad3884a2b4c3c881d3072a1c440c1837d142e0b941f8878307d6287a569c3b903a61c4226ec253061d10ae30e8795084a10ac0e58077072a2b2433084dd0e2110ae3ca842b15a60abc33082d70f052b4e215866101ea1dc43bb818d082e) (ReplayFast.packedGroup 6 0x28ca14ac29514790a6e10f829a821f0d24087435786ae06740d18a2a86af25640cf893a86230c440cf819d12a10c4649c81a314490b2e1658a2f034624f2165c19f033a258214dc221042a293214ac223043228da108c211116a084c4564211843a0844457428395662b1408b427787b2066a12fc2c9153107ce0c681a683cb25544d481a314cd057e03f8243073a08d2098c053027102c607b80dc8157068c0d087de809b0bfc17e82c90f0d012617f865a8057097c14181f3005620ac19f87e1086a067440883d507dd00ae0f982830fc20cd407d8131104a057c05581e50162097c054802b04ee042424182950ffe01243d8829b10460134165404983e60a0c05880ab03ca057c3f0833504be0a543ff802b0262209413b8109090602a407d80490597117401b87a2852b00ac098882504ee042424180fb003a208c1b2847f078e0f34247881084ef0534403415f83e60a0c0af87e0844f0a5456d41f3842602ae055802985fe00a2055c1f30156068c12f41f384be07cc0ce822683e709dc1ea82ff06222484165831304420fcc14e81f286230c4413b41f385fe07ca1a2c20b000a07f2188c2fb05fe0884158829d0fe90ba636582390d7102c61a48347016209da165c44d01e21fdc0cc8197001e06ec0b78114844f0bfc16540b181620884113402d805a0a8a058c25f068a0a5c1a3834905d202ac14e834307e60f54409819d01610ba60d180b08597204c49087f2852f0bfc104427785fe1e9449087a084e30c8c18b839683eb014c0fa40b185fe02c2130c053026d097e00f80250f56097c3ea829705da1f1a12fc01f0f560bf413082770fae097c16580250f7a0cd407d8381003e1eac0f3831109f20a5c3e3827104ca1f443e68427075e0dfa13bc01f0f56009414b827706861f1a165c36506ce1f2c00e87c084ef0a5c3e3803113a909861ef87ca84bf0bfc17e83c907961f3c1b787c484bb1ebc00e87b2840f122440641e990720ad4420413185260de200fc7bd04c21f5416583670092007c00e8261053e04c40138025066a03ec02e815b05fa09dc1158229101a003418e8a9b10120d1c0f482ff05fa1c2c382870904be081c12e80028597007c00e81310ff90a7e0a88145100909861ab801e8263007c1ab802504c2121c27c814b066a007c00e844d05f60efc3e087d506ce04c412787cc84c3009c19a814b024e04220f1c371027102c61a4834700531f6449087e2803f007c01487c704260092014c265004a085c3e6401f8f9600a401287c901620a7c3e3801f0faa0d04091c2ff160a082a00fc2ff12421efc3ce80350246007c0f187cf01fa012c0f3838106620d941308483161e1ef2130c45d04c211fa058c7c901621f1c14fc025052f08843ce40b185fe24843df80fd0096079c012838105f60bf40f187cf05320ba416584370faa1f5c198836507921182014c0290fa21f2c14b87d70fa20e0c05887d70fa21f1c14382fd04b20a7c3bf40b185fe0bf4058438385fe0bf415a80b18f9e07c4058836986d21f121c0c2ff06920d1c3df89210f910da60cf87bc852f0bfc17e83810f9e0ad411787c90f0e08043bc422f85fe0e0a113c2ff06920d1c0f9c7f5124220820afc127100d02ae17f87fb124220ca031c7f9124220ba014cabd00ba009407782790fa21f2c07282270faa08bc03182970f8e0ccc01481f3097612fc24580ab02aa1f043e1815f0f79018e3e8805d01de03943e782b506d21ef419a802702aa1f0403187c286d30bec17e872d0c8610d4397422f8f7a052c3e140ab886a1344261827903b20a4c3e782b5045e02ac1b487c503761f02113c04b04f20094198836508ca1f3c14b87c7005207cc25d84bf097a130c23384f9044e11bc224446586ca009411784c309ee1194237c1510f7911961b2833115fa1f0a224c04b14ed109619f843500c90a6e17e83de852b14342774271853211ba132c44d05f60944232824e83c70bfc17e829504e22ad4007831f15350246535840c805b135c23840258fa61094414829b108a112441f827b004a20dc15a809106ca00b405481e30976130c268822701560994026881d078e200c247c1bb032d112617f82fd03e202c440e87d3033a1fb214dc7d308920a6c263444985fa0bec247442585f60bf42128449091f0ba40eb82ea88df0bec17e80e305d511262128381107e0a0c426809106f6009441b844905fa211421d827d056a109c3cd4425870220fc141884d004a20dc048837b08920bf414c884508760ad4213878c87030a4417e82ff04e22ad418b8b0285070a7455e409181220a0c1c0829d10510e0604882790fa600b41c081f3067a1fb21c0c09105060a4c41f8025106e0a6c42282b50fa602a413c884b0976134413283c7154d0d8e1898b0a85db0d0415c409185fe0bf4048883f03e202c41bc85028123212c04882cb10890246176884d004a0242176c84b06c60bb4422436385f60bf41c042ed804a20dc15a82ed04fe1f4a176c2fd0efd036614d80d88507213424787d2812309f441b844901210096012883f04ef0bfc17e822b045200541918276804b0bf401283df0f71036617d82fd05d1009601287d2803b0bf402d801c804b00941ab884a804b0364012882905060bb414c84fa85db21341bd805d089203bc42280e50876109c3314283853a13ea012c0250152))) (q (ReplayFast.packedGroup 6 0x21a40ce88a0847f1efc15f40db810e05a457340c78762031c06d8119047e0534470814b079a235a11fc23f0bee1c6406d8119024e0a3c32383090e621cdc37a847707f6102c25ac50909422ba4254c2ad0e5111de1f184d0861303d4120873709f61bd2147c71905f204641cd81cd03ae1bfc39c81db082e1cdc37a8451051d08fe06d8477091e06040c285ef024a0464093831706120f8c27485e9088a115c1fd81cf080e11f428884a909ce17d411f8348861306140c08127023217bc24784e90bd2115c1fd83090bea12a425a8406895314242508ae9055a17ca184c3fb08ae111c07b823f080a11f40e7843b0bd60b0c57b84a9061110161f38405069112d61f383e908fa0b8c2f8447781b606040c28125024e0c5c0e684458bd617a40cb818d113d0a3e1fd826995522bda06dc0db068619b40a6814b078e23e41108a7a84b302d455f41b584b20a3a06dc66d029a23840a580db037624340cf88ee83570abc33b40db862e0c540a688e1029604e44868015033e066c47740c78762017438481b5024e046406383e30356041c13486470e6e1bd41fd80db081509a618b81cd01c205a4491819d032e26ea0d5c3e3024a0464093805d030206140d5848f09d217a422b8268835703844418169888e11342258168818f06d40928119024e01740d58107018e191c39b84c709761bd4134c3fb01b6101a063c1d7018e12ec45c41ab836a0494093818104d201da06dc5110a1211dc25081ab035e067407380da84d3075c23e84e907ce22e20dac7f904d219e40a6813f036a01da214c18d13ad06d61f1831503ae073436981310d46249c20b819d036a1b44255845107ef146421442698ff20f8c18a8269029a04fc0c183f700ed0ebe16a83490a0a0eba1fbc1d7039a179409885db08a6249c20b819d08520fdc0da42698ff201dc33782f90baa111c1cd81d7039a11f4335845303b6105c56483f10cd20fec56384450ce612d41348acb0ce91fe618a87f90cf2053409f87fb034606744f881f514611fee4b18927033e04c40dd893e8ff301dc18a81cd02621fe40a6813f124e068c4f847f9839a1fe418b819704a60d5a3fcc5d5048619ba247c7f90302123a3fcc5cd0306189a384c5d70e1219e42fb81790dc50106020829a8fbf178c0c186d08fa71f4c3ef47f79346244c0d0898a8e5f014439747d58262073453c47b982ee06041ad868a8baf1ee40c181770302175a30cc9ad029e233a27dc3fb09f50ece10d88cc87630c5418983ab07620ecc261848b0136113430c87d5079a1f662b080f28fab1f5409587d91365186630c86b28feb010408a412190d6048443d4619862a0c4c1d583b30762122c3fa831508de16a409881cf030218641be86b687670ecc1d847f586260f344c287f38faa18640a18975043625c21d9c25307651fb639780f28fbf25dc0a088d28fb3050c4ba44a3893a128a3eac87d028621b23e9c14f028623223e2c0ff10fd0ece1d987b90f8a186c0bf823d0d711f1643c89ab0f86086c1e685a913391f0e4d6814312e50b8e22382e284c70fec1f4826306151586076856102d51f0645988b9042622aa3dfc0d1019607623dcc61b02ea1d3a24fc49f08891ece0de819a8f6306341b345a9889a0a6c006808b0b511ebe04387ab849e02823d1c45107ce10221d8c3b10f451e960c689908f471cdc3d1848b0cf20c4c1b0887b023e1e1c4b447a38e6e19e42fb8361008e21ea3d0c5f5030a19da3cdc671030a17c23c3c447089a0a0c23281168e5f038403847098e1205ec0c285e68b532a1c541816a88cb001432143e587ca17ca1d8c3b3089a11941d8887b0b52122c04d872f132e00c432180f28e5f026c18a8313089a08544cf8985075611bc396ca8302611c262ea817d0ccd16a612983b288cb26cc43e812b08c90ece38483b30b511c264d983b51359196e14c8a9c8c87014407080788c3326cc27e887c8b530ec44d545038a0619ba261c3150626130a2b0c1c100b22a1a290c1c10271140e100867289fb086c4d044fb88b20242268c44709a113e62268197037a03ca27bc0f701210a8e10082a289df073c0cd44e9959217e2269c3fb0811036e07480da89a30fa41f3872305c61ce2266c647039a1bfa263c4510e72075c03b44bb888e0f9c25d8738898701ec1d544bf8436088451c42e385c610ea063c73b018e17e225ec72707ce1c9225dc43b01c601da1aec18506ba17e2048c0910615123e0c285ce89170c54189809d010e0eaa243c487061510361fd840c890f138c1fd84e888ff0fec37c447d8cfa06142fd447188ae0fec1dbc3b7081a143427e446f810e05aa233c67908cb0d6c33d446182ca0eaa224c4a1084d110e076809c879b0c5418983cc884f142420443cd82ca045400681368797079c23e43c985ee27d2133c45104cd0f1e4748ae0875f114c56e438385ae110a12fc0f704bd0e060138b0e860f0bcc183434981ee2ada0abc15715ad04ce17e8132868f0d1c1a489c286ff05e40ba856080ab00c402a43798d520904358426985be09a21b3c3fb03590af618484cd046909a613480cb057909b6007826c85370d2c1064295807e03ca123c2470c3208f43bd4247848e08e430b4217810a03ca108c36704220a6c10d829484230d9c10888a5042e229a1b3c37905360d9c14a43798422228a1b3c29b0446) (q (ReplayFast.packedGroup 6 0x1cf41fd83610e92193c11c840482eb02c403383ed02ea11641798315088e0e6c2098233097a07341e586990d4e0fec21986c905be1eca1e5c3e70d220fec22c82f30796109a25ec6b707ce116437f862f05aa1da2119c06701620fb41d28317062a0fc40d58233039a04d40cb86910b521a6a209c45905e60e941cd83f70bbe176411c83e707f61024288850909ce2be41a4841287db116417983a507361a1433f868d04720fec1f384090a2214242738af906920fb2222c44502fe05cc30544458d1605d42f144138b9a07342ed43ed8c52073434043cb8e722be434d42338356116434883fb0d56102428884e7142a18ba0d5c3e907ce1b02058c067074a0c4c0898317016206ac1c481d7039e065c1e582330dca19ec37b86490e021c9408680b5031a2472119c067016206ac1c482330797131c386423380ce02c40d581cf074a19b418b81970626044c11986db02f20d8438383e907da10dc2e98af3088908ce37086f30be21bf20d5c0b100ce0e94189811303560a8437287330e7619ec37b871b15e6043415682af15460824395872504020fac4e241ab83560e6c03383a5016212f42f3832f055e077c39a87170b0e1bcc27d85fb08a20d8417c808107f6043420385110a12133c2488af909da08cc29681610826080c1e541ab816206ac25e45e7855e1b8225ec067074a1b6c1f882b30cda0fb603383a50626044c1b086eb021a272a181c0b512a10ace1f484bc8163019c22380b105660e241f6843b05860c0c388448786c2121a181c459060217ec18184e30a1a19b41b0840d0dd50ace3888067074a0c042fd86db0bce0c4c0898317062a1e940e68197056619f437c87030be30d84086818d13750ace22c83010bf60f9c2f8844705860acc3d9c23f097208b23d2c7b30cfa0d843d247b388b20f9c2f882d50c7d1d6622c83e70be1179e03383010bf60e94150875908b2199c36b85e707f60d8407c80908f4b116437c84870c951da622083488cd719a433583fb082e2be428c8ab08eb319b40bc85ec81630c0403383a50dce1d640eb81cf0bf61da43d287b30e361c0405886488f67116418184e30a1a0fa4207840907f60d8433447a585a618fa3b4c6710dde1c94320836107f6116427b475986020c4c089831707e217ec38387590ed21cec33d86f707d604343d289c9039a0bc23d2c6f7032e1c040c689bc8ed31164181847f89c614341f48409088211fa3acc2d10e2517c6220830289eb05e4335428f851e189a183c2a108b2036c1f385f105a21104183830301f208e42f7444189c6138428684f50812110455845f18be205e433840db81b619f2373c2f307361b7437286d707d211640ee83fb0812144428484e709da285431c81cd03ae1b6420b86e6816302d4060823901ee0b4c058475180ae04da39cc71302e61ada396c75704721d9a384c081046b02ec11a46b9885e053435c470587ce0fac3ac442f88a210bc20746ff84721aa2368c13f029a27b235cca73028609844bc423584020ff411a462582e61d42311c2610c4304dc02b809c824f049c30ac11911051846321809c890f03dc24345fb8e1a08e438245f9847219ba2f2c0a3110a09840ae88928ba704ac08f812512d1173e0ae89de898f0fb4171442f898e10ba2d4c12d031a2762214c12d0851147e47087d289f30bd421944dd8e7e06343a2430595f2109a00ac7250e020b4c182400f833213e400a800f0119122e4f5822113b90c1606080b1860a02c21fbc68d02ea1792150c67b0bf205e4372428f8b9e05e431c40db8bf605e43734067862a0c4c1d5828f01b6019a147c06709ba0a3c1fb80670e1e0cfc1bd8317054218940e78255032e1b441ab43f78c421b2a150c5a907ce0e6c17982a10ba607340cb83f702fe041c30a87a50c210fde22886950d460fec1fb42a187ce114416a83b505421ae428f86110a1a134a1dbc2cb0622086c07f43b585aa2b8c1a4428f80ce0c54189828f0302060c245837b073619d431185d9047611c2147c28f00ce0c54189848b06f60e6c0638623055a0d6c1db83e4851f0a3c1da43af87ce0eba1dac067072a0cfc18b81cf04aa065c1da45d38ba618ca312c6d302fe1892368c61b0d7305fc12086b887ef105c57c83f688670774219464792f2050446a45d38c8e05fc2e946218c4205fc39846758bbe060c337462389d206043ef45058da205cc3b444bb8256049425d43b586ae0ed4165c2cb097712ec28289b486af0d5c4d789150342263207fc0ff0f8916a6368817f0c45010602085a889bb13741ca447186b611c22fac8591206088447a448b8756036e18a8087072a075c0e7848b01b604c400284db08dd14160d081a3131d13ee1f3873489bb10e426e442d87d2271a11ac42d04690ede1fc83b689a31344095812710f113464d581251169131e27a850a8987116c18144bb8596245a188c3110fed0ede22b83b688ef088410d899288d321e44ca82211355118e42988db0436237a1e6c9ef13c6084c4f343b19216217410d88fc82bf08040af4309916e291410a8a56812b03e418584690129031e124823b0bdd019e063806709150afe05687b282d3009c58384630211019e06383150626113403383ab010e036c002872d0626045c23740db80f2190c029816908dd019e18a831300ce038406d83aa851f093c26140ff81fe) (ReplayFast.packedGroup 6 0x220a04ac01503521c8c02381a90dc619e437a810d096a064a00ac2270746011c08980950e661c6c372867b0dee043439280150c92075c39d83f107d625ac0928884802b1c9407b80b5018e073c11c8014818f1c9439d83f107d6046204ac0c703ae0acc0e68227012a0e6c07387170de61cd437e82f907f6114418240e7808e0e840e681d707e20acc1d1811307361164373830701ce19f437c870307f604342248af681cf116417982d10cd61d6411b80a30bca038c08f89c8818f089c04a80470746044c06386450c72189c31d8459021a0fec1f484090a12128457b81af0c7a039c0e782670c95031e1f480b5018e073c0d286e10cee1bcc37e810d03e6128c57b41a587d2116450a825909c6030428684d30dd1031e05a83e907e2031c08c8676818f116450a82d308fd0256023839b0e421b7433886ef05e611640ef810d07f602540eb81cd0e4e1bec20b8268812b011c36e86ef0ce2043438a8081001e0e8c1d080950c8203dc37783fb008e1b740ef845905e6111c1cd844b034a1c9c0e786fb018210cc0c68af702ba0f2438f84a115321c7428482c304d6102421580c6844f06a402386e30e6e1cc439184590cf21bd408683fb07d21024288850909ce128450a8af7099907262288263047e076c20b82f7044d06ce18f81c88163003c1d083a30162011c11981b284c717ac27a86d8847f17cc33981790dbd08d606e851d156106ce1d183a1008e003c05881b31575046648d81191249089e1fc8226846715ec0bc856283670dfc2bc415d831a138c26f84a509562bdc0ae81b28353011c0d4422581822a7a101c44d013a038407941c986460eaa0d6c37504c106a6336817b0db5069616a83e708822a620c3caef01e505861b5839282bf002c00b8078818f0f8c1f040bd8b12162c19640958b0616141964091897603fa023c047055e0e940208047012a0244011825702ea29341558186808f05840234095874a1eba033c99f042a265a023c3a50736019c02385f70e321bd411e807f017a08d42548094808f02440ba80c7017a064c04a85110a1212dc26784a1055a0f940af8047030a08942f7404782be011c08f8ae90bd1057e33a815f0ba9064e0ba83e90171061e268850282eb0d6c1b0867882c3021c1d4844d021f2a343c387d8817b024422c810f0bee02f437a410f8122043c22c818506ba17a420683e907f6144455c84e7091e130c0eb82d108f9043e22c85d50cd202f607c82628173103c21f840a816314d4299832c813f0e9c0078392812b1e84398409189d21cda033c79b0e45016e36887c2807309441e2400f80ce0e9418b83150162003c1c481cf026a065c02d8039001e019c1d280b1012205cc083873d06c2025405c818d07f6069404f849b01d20f2a05cc3a507120f8c1f4874d05c61d2a04fc1a509361274255850b036e10f42034095839e1d0a048c317039e065c18a813507121a0c34880910d3500e618b800f039e065c03383a5062a04d41c480b10072016e312868b0d2e024435240398162016c0b98459062e003c0e7819700ce0e9418a813503ae0e24197839b0072024434e80b1001e073c02d823907360cbc0eb845902e600e41fd862d01ee0c2c27184d70a1a149420486a107d20aac34f403983be0bcc315868f0d26159c2b280f7025a030404082390616137c24884ab0992117c0b081b9036614b401c841b0832064c1018201017a1202048c12d031a10a40a6896e80b702c41cd8067074a003c0eb81cf00b611641c483610e7a0fec20685090942025404882370789025607380f706ce0634326405b88b20eb434286810cfe18a40c683fb01ee016c0c38495091a08e4048830b09c6129457b81ad0172043a02dc0f708b201fc120806115d6024404a84df0436141a007c0b100ce0e941898113062a05d4007844500b605cc36686bb0daa2bcc12682ad055e2a8c04f82090d861afc10083eb138a05744f4405b8eca1a2c3b5875515e6041c15682af154608243ae87050402268a007c067074a05d4058823302fe05cc18b83150626041c007805b0eae1d9c57982ad055e2a8c104875f0eb608041f489a280b70c5418b8067074a05d411980b102fe05cc083800f0736016c0e6830307ce114426e87450ea61cfc0d281db082e0be41fd849e80b70f9c18a831700ce0e940ba8233016205fc0b98107001e07641b0805b15e60b0c551842f06f61ae202dc3e708a2111c1cd87530e7e0be40ee83fb080e142428584ed093a10540d2876103161efc0e484b9026d003e223839b001e182430685fd0c060d8422883e703ba0fec17c84070a12142c57c84ed093a17fc20a81a9039a181c2e887bf016a0724302813700b60b6411f423380ce0e94058817504660b7c36783f706072bcc126850e8467019c0588175074a0c4c18186cf0d7a18dc1fb8af315460ab415782090d8a06ac11986c0860705d416fc45107ce1a441fd86b10d520ab420486ad0a22080405d8b008467080418141758162019c1d281750c4a1ad40bac0b102ea05cc22c830100ce0e9411981cd05be1cb43a0874706c20fec206818d0122142407383cb89420d9a16fc233039a05d4058810702e6116403383a507ce0d84207850b093a069439e818d0e8508ce058817502e611641808067074a08cc3968741090e1942119c0b102ea05cc22c8067074a)))) (q (q (ReplayFast.packedGroup 6 0x8ac18a81fa803f00dc424833b0f6e007c092880e803f012c0f38035004e02a407d810909061174053801e806f00dc417821b004900de01b8063869e209a01bc343024500d617f8035006e018a054c0a9069a109419c434f844200921a6c801027e203a19cc84903461f42054c847029a203a053c0a9014e206c244883c856f113417483be82e70944044825281d306341fd841702e6128425580e8819f0b3415b40cd95760f0a00dc0cf019a006a068c0d108410cde1f483eb0f310cd618e839286670e1c294432f8c8e052c09f88e28623002458943038622068c0cf893685bf276c4f0821b1111019e199847700cd02261d289c105f602240e781d508620e1416f844f05b20d441974089874a270418182fb0112072c0aa816d02de022c19a830b076d0cd61a9820c866721ec439821310e902264e083a506c60bec044832f02da01941968317089e0ab4201432f822e022c079816f0382078a196c1c30ee10c4648881a113110b661d28a7f05b205b2185c3d9032d02260068089022e29fa183c3db07ae113a182c78507ce1e0a181c2fb074a0b5c55389c085d30d0453a42e3811205ba16fc3a50112061c0b742d9811204e216bc3d1079e113a168c209021e0aa61a7844e835706ac15442b39242043c0b842a98d7e0fac36a419587a60652151c31f007d0a8622383be805700ac01242638a3e098a134c37504d1091619e824484db0ffc136428f86720e02140c3530fe9099e124846a83e707cc355426392da098c46c814511d508fe1338281120a05144d64239847e213c11c877c847f213c3c74193847e064c5004285877a028a140c26713d904861a681128237048408d426b849e028a134c34d08c1099e133814708e9099e467814912e5098e4b6814711b1049e42b821310b500ee110821514b1000e01d80028243174c0938120848b0cdc19989b2823b0cd419c833d1489046e08d889b023a21ba08dc11b0a02259208dc129023626e211fca01050a0a344fe423580122c5208ec129023a2202119c89d10de051c4434227941e051c4e740df81ee037a10cc2191132283411089fa8433086410e82231129086644d821f13fd080e01f80a083ff07fc44d8897042622520ffca03043608844fc41fd85520ac20f9c36106be1e520b4c1691112223c10e888c82d3122c1118168839318640a68905029618620dbc97f02a2239a0dac98313a6051c50d41af8a3e00520d4c97d028e27320d3c2c90efd06964ad82811289064e27f89308317085447d4169843e278209dc14502d104661b98228816b11341ba813b023202d2074c36701d206da0b9c5090f45059e0ac83c482cb0fec3d1402d87fa080405d802c82c3116411c84f682bb0634576411980b204620a1cad10f3102e605c82ca80870214021411986ea04ea087c34b041101461b9822c809f290c536821314a90106028804f01e50046008810f002a0e941d3800f0082062a087c44d02ca059c3ec401182ba046400880150bae0e8c007844d0572050c108408d889a043a003c005000e02320aec011001e00542eb83a3074204640ae82ab055a0584106800503fa091c2fa814b08d105762eb83c5041208440b9815c8303178411c85de82e70abc0fb403f807e08320b0c1f704210576158829d01b60e5c53a81cf0012041208cc011002a175c1de8119002a175c1d08261074611340588143841a0014006803f0fd9046600a85d7077a0e84226851f021f031c09b81c1016b015c07940118022113405a83a9010e043a05ac015001e02d4156816102320c741a58623016102d600783a10169004600883ad0f5e00540c0817707361ee43458687048a19fc2388143029a23a40d68974821b0dd409b401180221ebc00a8505002a05cc0078459021a0c7418f834b069a188c0588391154e075c0e7819703261a2417486330d2a1a8c07b80c102ba0c2a0c9c5d301fd043608683ab041a0dac002800d010a080c1ba801500f2147a0b9c6cb02e61d8a086c015001e0434311818a8233046400a418b872602c208cc3ab041204361ba836b01631fcc09f814d13de279c10d8890802304641d2800f0742188c05883a303da08340028011010a18440864119874608241d283a10c4602c600a800f01620ef408c418780b203ca08cc1190572147a08cc7f3027e05341e6410d889a112c55d826d030d02e61f180b881cf105416780c30469031e1ba8134812b01d428f40478a62060c2ba4015812a0054155872b0e36011c372867b0dee04341fe80bb15d2129c26c82a28163028c15c8210812b00541578047012a0e8c089801507360aac10480e7018e02c433b86670cde17e438440c78ce6031c36f40e78dda19a437882010ba60d8445740b18ba60d8430a887a812b06a43988459008e06a437186790dea043400a82ab0e5205d45748a7d0819005604a801503521cdc1d18047054209341e282ad152602c206dc35701fe086418840b1814607fc1084095802a02541d0800f016202d6579824d16220f12058c047002a02541d1811301ce0e6c1f480b103ae073406d82ad039102c6023809502320fec1d1811301ce0fa4058828f016a102c1b0866c816b011c05a8119088e112c288850b09aa12740f981a704c6062c0e783f101b60f8416b81b482331b5c33481790bd1039e36e86710dde031e08685d306c2) (q (ReplayFast.packedGroup 6 0x640f681f1061a293c2d58003059a012a001c00303de07c42cb80d10b5d005e538800303de07c40688596801709642da40038b6a000c0748594800716dc00181f10266155400181b10586005c2da800b0b62116407b8a1509c22a54112400b803216aa001c0710b5e000c2d3804b003216ac16681ed03e20ab42d6825b04020c34527400380e20c3c2d780c5083a002c2d985a70006164404081d5087215fc09681b90962124c05483c0801700642d580710a2a155403885af0b6a107417a81db0016130401380ce8017115c005805f09e101c62d785b1003201c42d585b500320ca418c81eb03e2075c17583f3085901c616285aa80bf0fec2ca40198b6a0aac00c85ac8097075c2aa4019808e017c017804b0652006418c83250642000c0ea82af017a073c2ad85c50b26066c2cf80c3083a04b40dc84af0a1a02e41b0857280bf00bc025800303aa073c0eb805f08b20fe417b80710ab215342a9854f018a107409681b9095a13cc1cf855680e3165c2d782c901b9017e0ed81df0b1d012e16e81b0808f075c017c31906520fbc00c81ed03320eda013c017055a29c2009c33d005d002e1ce85a68007000c005802700260c8408b846f02a62a32013c15f1519005e16d81b08017000c043801703a60cac5734003808e01c404b80730aaa074c00185630632002c0138017064a012c0e8813904aa0e4c03a80ba8097009c29d82c30b6616c41dc85b6804f14ec17381d30afe009c2d9804b060616da025c183061a169c1218a0e80070ca418c800305ca0b9c1fa802703a615fc08385b30b6e16ac1be83eb136d000e29d82c30006041c0e9832906320c9419085810b1a02f403f839d030a090c07c8a910776139409480988007038c0098321022e0c641948019033214ec161832503c207b40f7825503a60e4c2bf85a70b6616c40bf807f04860e7407c845b057a0eec4678347131a26944b389ad06b2017c0258191031e0d94001407380260c94190811700e6022429d85570ab60904044855b058615743ac818d0abd025e0388097008d02ee11f85b1152e16ca04bc09703ae154204bc0970aa215f418c8017064a038c0e68139072e098a04bc1d30aa101c6023809700e2072c29d80bb00fe17042cc859501d216fa05dc0710a760b0c2ca80cb0396004c19081ef03e2077405d80bf018603042ce85a50b320b0420884470b4611441fd8ab1022e14640b684ed02aa0e744e085a081970bcc17b82f90b760ab42dc40bb839603d40098321017613ac28980cb02ba039c08b812281cf039c07485c901fa16fa065c51303ba03ac25384b3019605762d281650b45032e0ae87b10b9502ee0ee81cb01ea004c190847908e602ec08b812300260c8408b80cb0556046c2b782250ad1048e08d857681cf02ec15680cb8b3603a42e140718afe01c418c8325019501c629d80d5002e002c0388319064a0e4403080e70306232c475837d020e15da073c25f0ae9025e02381d501aa005c0058071012e063418c8017064a073c09c839304c5025e29d80e7031a16342b1818501aa005c00582c3064a073c21c8139012e092c12a81230afd025e07a832906320c9419080bd0b76167c2e3806100fe090c0608096831b10e44e040e78a7602240ea857f0b66018416d80f50586060c2d785a7018601fc121809680e7074c0e682d8808f011c29b80e70a920fec03980890a8a116429e82f9065200640f681ef03ae06c42978543059213bc0e78539031a10cc5118231144d039e2a5854900e602242a2832900320c640f781f104ce03440e68543034214bc0cc83ef01ee0f9c07389b1033a28b2133c53701d214e2039c54900e614fc15781eb03da095c10840738a8e0d6c29e823b03d607c403982010a820ab412b8a63147a09ec532407383d607b40f88a53146e09ec528404780e6075c02340cb872e2702023c013064a0c8402381d304cd011e0e985b70b66032c0238319064a0e440c282e106070df42bf42e183de07c45038a1314de285a023c319064a0e440f781f10aea15dc2b88563008e0df45038a13056a285a133c1cd05c101ce00b800b00e6099a125c241049616f2170c11705b106c60f781f10361091620b824484cf099c1bd8319064a169c2aa82e1072e009c2db81cb0112165c2d8841704820912170c5550ada075417042678aaa15b417085a70aaa0c0c2d9839d0ada061407a807f03aa16dc22982668607022454585b1046e0c0c0e5859703aa2b3c2db43038ada0b862bf825f820e2b320d0c1a1059e0b542e241a18ab60b1c2ac40cb8196132a06ec0c101ee116412f84e309be138428684ab152a0b8406e81a115b50ade2188362848b0b5407b851a845b1aac35b83830c5d00d6181803484530dac1b6844e83f70c5458441e7865a113a08ec11d048a2664198899680af0dc402b418782aa2b52097c0830459015e0f1813500ae05c2000c00103f1005600a83be824b27dc0ce8934806b00d44cd412380e208fa015c02b05ad042617f847a820709441e140fd84820d2207dc1a1130d02a61cd8011025d029e0818057030d018e19b8304806f0c9c18d8396806b0c0c510819d1291009e1928319071d007e00f87ea800703f4001401f85f6007c013802504461e9a013c24f1075007e00f8027104e00c415b4027869e1e9a00fc7a7003e20d403182fd0452) (ReplayFast.packedGroup 6 0x57403940a7827a2b641b182ed041a01ca04fc15d056e0832032c10700ca027a00bc13d022e075c1ca81cd002e003c053851e822f003c2eb8017013a0214007813d0232073c05381168233005c04e8085027a0e540ec80570a3e070c0ae41178a3e034e083843102b9005e00785d7002e0bb4018800f027a0ae43218313062a0984058804504050006000820e802f005c00785d6802f005c0398117027a073c0eb8ad9046a0a6c069841f0036012c0244017822e026c0a78017027a076200bc00f00e60a0408d8117027a073456c8237002e046207ac0f50221046635981770d1618a434383af0d19045e039800f027a0494101813f063a09840b440d3808a0104069409f80ce052c0934073801e019c099813f02ae002a022c09b0049003e0078117001e011409e800f00e610c404f802280e7003c0398117874a0602083c161029605040a38183043621b2039c00f02320116022816d02d60ea401f80b0808b003c0a4403d820e051c0958851028221b2011c16d02de00f408b400f801e2a34022813d00220efc09e8057154215840118001002f0ab4105400f827a003c00b8a7900e61cbc0e681d7063a0c8c0fd8025032e00fc1db4017808a005c002803102c5049e0c681270442062a0b8c0010415058e0ae8132801f04f40b18561002e011404381710896003c07c82b90265058e0b18017027a053c56c8116829f03840124057878e015c53d414d81c203ea02bc05704360ec40a688cc80af052c0a783c709fa29ea022c13d06e205cc21881cf03c600340c78045001e0124096805682e704f41ca83a5078603c40b9418f85b2045e0268116831b23cc47b821b10a9040e0448102830723340a0897083030f0c044839904a105fe14480f282cb03cc14689c682c3118c09f81470766214201ac2cb006a08741ab4065868201920afc08104e5057600d820c82a305444a38867042a25320a8c1510442084c432415190c6086c4a0402384ae008c0e44149954202c2099c067029a04ca07fc03501fe0884165414792ea0504468402b80562a9a09cc1c100b2078a099c309097e22a410988b080170b7c099800b111504ce1098215111d04b61a88116824b11a409288730446265a092c21d043e21ea091c341072d046609e8394811b0464046411f839206dc507411983460492080c1a9140901c64c089d1028e285a02dc05b00e10266291805d013225fc0a289ce815702ac0cc40fd86f2060207dc087004903e60248001053500b617c81dd005903d601e802481e703cc07a895d050e250a07ac27b04fa2522079c1a512bd03c604380250732070402c81e31381000600082948037000400d40478002011a077c0010615039e000822881c700040f340a78002029a06ec00104ed0106000804081b3000418340d580020b5a066c00105a103260008282815f000410b40ab80020f6204bc0010191020600080ae809b000455940498002113a012c00101e5007e00082950419007618f83f28003013400e801f0092020404b802504261f8414c8000812f0204012821b012d020606680ab004a025c11782210101033600e801f05fe1f8c012879f04421f8414b829906260d12055c04d0f92068c4194097809a1ea40d1879c8103013441681a30f8d013600e801f086e0362024c2fd05fe03741b780e30f9d00a61ad835f0c69007600e81d303aa03d200ec2fd05fe02041b7804905f600a43c4870d003a0f7c0f4804d029a081c15a880a8103037417e82ff01020a4c0ca408180920bec17e80290f121c3404b801d810202ac00e829f0fde05243ed40ab83d20544026409785f60bf4014878907be013404b82b5103206743e74097902a06743e540818f761eb43da8147056a0972024c049067e2a9c1918435072d01363f282b50fd1012602482fb00521c3435881070f79012601482fb05fa0bbc3c4870d05fe1ac408380ab0fca0dbc15a80e280530204024804d089a03c417e80cd0c7e18bc1cf864f012e05c4083810b0fca08c401440498092020616180ef01ca0bf40eb81cd01ce035408387dd01e2020405082650f3e1f8408f82150051035635b82c70d5d020617d8311048e094408287e70f9a067440b4049809a012407a866107f2116417e865d039e195427c8652809b0bf416480d5019a01343c586af07f2020207ac2fb05fa03ac3c98789059e197a075c0eb0cc60b1c32e40eb85920b543c640e78e160b1c38940e39086068c3f440dd81560da43eb40ab8156207c0ce87f081a3034416981a681a319741628658819f0c8c18b8392819b0bec17e87790ef60b2432b40cb83f207dc0028a84818b232c472819f11d9030e49a8929033e243a02fc05f0ad5006e1a582a88007000c00d40c18006033205ec003066502ee0018aee80d3000c03440b9800626fa054c003155d026604c813f11b902664b98141119d025e262822b02320b8a046c0fb12f502061b0816080a70a7457f401780a6005a03fc375011901d622a83b480e7054c3ea4071844e25fa02fc1010235012e153820e808f0ef416b402f9422009e49781a312fd006616082bb083e0bc200bc1530659002e11089e48007011c2aa80030186005c2d88019001616aa00bc2ad03d607b40f880270b5a005c2d38201146a292c10e8a50804f169c01380178032005c2d54027804e08042d64027805e))) (q (q (ReplayFast.packedGroup 6 0x3b400280510016072c082400581da005c156800500ea0eda002c00301da110c00b82ad00522a74560830d004200140f982ca804303b401f401780061eaa005c033158201ec07a8017001600a4001811b0cf619c431386790cd2115c1f483fb0812144427380210cee0ab418781710cb6084200bc0330016003400b8031043100ce001800b013601040198ad90cda046c096808d09b500ce0058029001a02441568a9d15b2082c0ff400b812a0ab4051830d013a02141058087010600a4001804700162b5401e8037022a046c019804c8017000c014809d010a021c023820b014a046c0058751062a0c8c1bb83f3087608b2005c08f023a002a023c20b0a2e2bfc0fb8313062a04543a8811b04c6013201fc08102be06cc039401d8626007201ec0290006022a014c2ab0052028456081710421002e03381270276002a01ac46702ea0162019c06700160514093402980520a74001803300de00d415582af05da0ae41898315062e00f4043809b007e1d4411c805b005e1344026403d812e011a01ac02900660a4415c831b006a01ac07080b3007900d60148079006700a414c844301c900a60508ac100f600a407a811a805302841558ac102e201ec0518291055e0a6414e80030052072c11c806106ad00a61768055009a0aec006804f0096006c019843b005200d2052c443151a03d2050c2af01210256001826a809b119c281804c812729a44d581a312ad0246001824e809b29644a681a3133d00a60a18361009a00a416782d50d8d022e19f808a811b09a4071408b819e0fca03ec003048d00ee0d5803a80eb0acc045820a80e30d5c0f2842b0129017608d805c80db0244025402d805a0a02034c09301c900b6550802d054605aa031c4d112fe28340948898809b2b7c3694019822603d400c804c80c3065c0d980ee80771f0401d8a3b0436291a01cc0030071017e31780610bb9017634d862f0d6e2b3c358405986be1cda023c0510335001602380f305160012028c0ad0049013e0278982808b0034022404f9266068c50e404b811a030a022c5ed0cda06143874029805219941b08632808705e40c2874e806f0c4c19a4035801a01c2019c153009500560068014805b017c054401b87ba006a010c459142900661ee8036800b09fc0bf8a40800700140ea8003049a00140b38003049a028a001c0050006072c3c887930eda03a43b94003800a075402f801900420aac002806d00de01740a98159015e0e641508237008a02fc1df80cd0242010c08d800301d6037c31b87590c69008600c82ab0042014c0028a8d013a021410580a303960edc07783bd0161008604e808500320aac1058a8d088603d403e80a3046e09e401a83ad011e00cc010811b0176029403381ff024e05440c481a30932125c2368485016e0a3c07b807501ae1a6435e802d0d8900661808005056200640fb851703f22a74065815b062e0a845788009088602840fe84c50a4e09d2023c9c702ca28fc0794019809e0064023800502a60e6409083be808f00641e2804f008a02fc180800500de0bc404d823715e20ac4561811b00b20144152805d02a6037c318862907e2011a028c04303fa0204034404f80322bc4150830105620274221808301420bc41f883bf01f2014429380eb00c6013a00cc301000a056404e8005151a110c07a8387025e0a141588033017609b405e840106aa012415280b303a600640df84228163001405a815a815f14ac0024047808e064a050c1d3000b001401a866c800b03c408d80f5000a0442032c3a50241006e0df81968003006c0004037838e02b40cd403580ca003409e8035006e09c405080c1014f0d0410c40a180ca04f401a8363001a0ef405380e70092048c050809b00f207640e28024814f09c41b18403013e028403c8ad9041a07fa050c09d007e07fa04fc2ab0a2d00d6032813d086a073c0eb809f014608d400b8105006200d204fc1d7039e01941c48435001a04f41de80ef01420ae456c809f03fd028609e809d010a027c1db409581a21e243c082cd0cbd016631782d30d550016002805880ff0a741f84077801a089a032c00d027a01944e083bf074606b403b81b500fe086c080407f8536119400f407981c2011203bc00d04650196131806506ea0efa032c263027a03c431040598c86110a02bc0590a41012e0dd8197064604c2023c91f02ca173a01ec0bb0141005e0208078801f0354547400d802e00f4032800f077e0e8400680b1008e0a6a006c00f007a04f40d6810d00ae003414d4047827a00140068137012900f600b803d00ca017c007813d0862075c03b8385039e04d4083801b017200440848208807b005c09e8011078600f40238aa6807b003c09e836300fe00f4176834114ea048c00280e70096041a01ec13d001e0194008807f088a00f4032813d04de0c440e680dd01fd01fe09c83710ea2009201ec03d065e0f9c1fb407381b209ca032c065002e01cc007813d0a3e01fc1df4065802e01cc03280e1001e04f41df81cd0896111c06380f9016101ce09e8073088602bc04f800f013a020c0c3810680e7019409e80e105da075c1b1801f00e5019600b800f027a01941df80a700fe06ba053c13d002e0efc00781ad15b20a6c0584065801e029c04e80850106061c069813d06c6083403240a7827a029c2188ad905da) (ReplayFast.packedGroup 4 0x1430081850d05000e002817d02f61772000c001077e019408d800900020efc4e0800300160abc087800f00a607e40fb8007062e009415f83b6801f002400083bf0016043c157800f03aa0fc401d400f801200041df810f002a07fa005c0010071002600082ad0071000600c801f0046008400780010016072c0e980ef01fe0edc28b82af0039000602580ef037a006c05580490012000417481fe80470f0c00fc3a3077a008401181cb0716007c53a809f00120824082807f01b5007e01080230396074c1de83a30422043c00f82ad055601f41f8820500e1008e1de83a10022029c1cb4021800610e4218838d070a075c0e7826f00422aac01183bd061e006407e80990cd9008e1c681cf03ae000c137843501de006400580c500be19b2010c3a500460b6402b80c88033046c032810b0056008400c806c8043046c0328016803b07640aa838b046e00b402e40178006040a005c00d0cd900061538000800b001400b802100de002c014800301c205340b8801f055a0c7401b801d0472098402d80350125008600b800b00522a7410840178146002e00580790009002e0028003088601a2002c00b000a00a40ea83f0800b005c0028029153a03ec001800b0396018407f4017812a0ab404e80850416000c00280fb0016072c03083b6800b)) (q (ReplayFast.packedGroup 3 0x3a006c02f00222824497827f00190046031892f001e0d0c4bf819d15a627ca007c9fb12fe24bc0ce89f307aa002c55381fb002604f408f81f500ed00365528a0a8017073c57d4009800a00041294007849208ec30b4003800e00240018005008a072c0ea800b001a03a43ba81850c25003630f81850f2d002e3b781850c1d001e001800d0cda07540e586b70d2203a434d40038006003400387110d6a1e64002861d030a1e541d283c3138202240e581d3046e0dec3c88777048a1982004c003074a005a003c00d000e00241df838d0e21002600281d50089001e0ea80108007000400280030c36010c35940038006) (ReplayFast.packedGroup 1 0x4800300020014003877d047a186a001c003001a009c508829312fe24bc0ce83f1001627ca006c00d004e284414e827900c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15011 : (runProg 6 (evenMask 217) (s15011,get4 s15011 0) p15011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h76 h82 h88 h90 h91 h92 h94 h96 h100 h102 h103 h108 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u92 (R u76 Z601 76) 92) 108)
  have u74 := (R u108 (R u92 (R u76 Z607 76) 92) 108)
  have u80 := (R u108 (R u92 (R u76 Z610 76) 92) 108)
  have u68 := (R u108 (R u92 (R u76 Z611 76) 92) 108)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s15011 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6336,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u36 Z1770 36),(R Z7530 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z3061 127),(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u15 Z320 15),(R (R Z6765 u68 68) u88 88),(R u15 Z320 15),(R u15 Z320 15)⟩,Z2144,Z3467,(R Z5210 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7015,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2454,Z3830,(R Z5361 u124 124)⟩,⟨⟨Z1195,(R (R Z7211 u82 82) u88 88),Z1195,Z1195⟩,(R Z2776 u38 38),(R Z4284 u103 103),(R (R Z5798 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u36 Z1834 36),Z7596,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z3166 127),Z4898⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z6817 u68 68),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,Z2189,Z3572,(R Z5252 u84 84)⟩,⟨⟨Z977,(R Z7062 u74 74),Z977,Z977⟩,(R u113 Z2532 113),Z3879,Z5399⟩,⟨⟨(R u26 Z1298 26),(R Z7263 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u127 Z2834 127),Z4504,(R Z5968 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z2039,Z7758,Z2039,Z2039⟩,(R u63 Z3237 63),Z5081⟩,⟨⟨(R u15 Z621 15),(R Z6892 u74 74),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2347,Z3658,(R Z5297 u84 84)⟩,⟨⟨Z1079,(R Z7128 u74 74),Z1079,Z1079⟩,(R u113 Z2573 113),Z4028,(R Z5442 u91 91)⟩,⟨⟨(R u94 Z1481 94),Z7361,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R (R Z2909 u88 88) u128 128),(R Z4648 u103 103),(R Z6112 u74 74)⟩⟩,⟨⟨⟨Z261,(R (R Z6735 u68 68) u74 74),Z261,Z261⟩,⟨Z2102,Z7817,Z2102,Z2102⟩,Z3326,(R (R (R Z5163 u38 38) u102 102) u124 124)⟩,⟨⟨(R u94 Z705 94),Z6944,(R u94 Z705 94),(R u94 Z705 94)⟩,Z2384,Z3759,Z5323⟩,⟨⟨Z1155,(R (R Z7171 u74 74) u116 116),Z1155,Z1155⟩,(R u36 Z2667 36),(R Z4190 u84 84),Z5499⟩,⟨⟨Z1659,(R Z7450 u116 116),Z1659,Z1659⟩,Z2961,(R Z4780 u84 84),(R Z6196 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6368 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z7546 u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R (R Z3094 u28 28) u44 44),Z4809⟩,⟨⟨(R u79 Z340 79),(R Z6783 u68 68),(R u79 Z340 79),(R u79 Z340 79)⟩,Z2154,Z3495,(R Z5219 u84 84)⟩,⟨⟨Z887,Z7033,Z887,Z887⟩,Z2478,Z3858,(R (R Z5384 u38 38) u102 102)⟩,⟨⟨(R Z1208 u32 32),(R Z7217 u82 82),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2790,Z4298,(R (R Z5807 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6560 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1918 u102 102) u103 103),Z7611,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,(R Z3199 u30 30),(R Z5058 u84 84)⟩,⟨⟨(R u1 Z415 1),(R Z6846 u68 68),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z2241 u75 75),Z3579,(R (R (R (R Z5277 u38 38) u84 84) u102 102) u103 103)⟩,⟨⟨Z986,(R (R Z7082 u74 74) u88 88),Z986,Z986⟩,(R u113 Z2537 113),Z3883,Z5405⟩,⟨⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z7274 u82 82),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,(R u127 Z2850 127),(R (R Z4593 u38 38) u102 102),(R Z6028 u68 68)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6700,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u36 Z2049 36),Z7775,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u127 Z3255 127),(R Z5086 u124 124)⟩,⟨⟨(R u79 Z647 79),(R Z6902 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2352,Z3680,(R Z5306 u84 84)⟩,⟨⟨Z1086,(R Z7136 u74 74),Z1086,Z1086⟩,(R u49 Z2598 49),(R Z4044 u124 124),(R (R (R Z5473 u38 38) u102 102) u103 103)⟩,⟨⟨(R Z1499 u95 95),Z7394,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2920 49),(R Z4716 u124 124),(R Z6136 u74 74)⟩⟩,⟨⟨⟨Z276,(R (R Z6747 u68 68) u74 74),Z276,Z276⟩,⟨Z2110,(R Z7831 u116 116),Z2110,Z2110⟩,Z3395,(R (R Z5195 u84 84) u91 91)⟩,⟨⟨(R u15 Z731 15),(R (R Z6956 u88 88) u116 116),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2395 u102 102),Z3763,(R Z5340 u91 91)⟩,⟨⟨Z1174,(R (R Z7185 u82 82) u116 116),Z1174,Z1174⟩,(R u49 Z2719 49),(R Z4208 u84 84),(R Z5506 u124 124)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),Z7460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u26 Z2981 26),(R Z4786 u91 91),(R Z6212 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u36 Z1819 36),(R Z7551 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z3124,(R Z4835 u91 91)⟩,⟨⟨Z365,(R Z6791 u68 68),Z365,Z365⟩,(R u108 Z2164 108),Z3536,(R (R (R (R Z5238 u38 38) u84 84) u91 91) u102 102)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z7043 u74 74) u82 82),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u49 Z2524 49),Z3863,(R (R (R Z5388 u38 38) u102 102) u124 124)⟩,⟨⟨(R u26 Z1239 26),(R Z7226 u82 82),(R u26 Z1239 26),(R u26 Z1239 26)⟩,Z2801,(R (R Z4336 u38 38) u102 102),(R (R (R Z5812 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6592 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1989,Z7632,Z1989,Z1989⟩,(R u94 Z3212 94),(R Z5066 u84 84)⟩,⟨⟨(R u65 Z452 65),(R Z6854 u68 68),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R u108 (R Z2289 u100 100) 108) u124 124),Z3594,(R (R (R Z5281 u38 38) u84 84) u102 102)⟩,⟨⟨Z1048,(R (R Z7089 u74 74) u88 88),Z1048,Z1048⟩,(R u49 Z2542 49),(R Z3984 u84 84),Z5412⟩,⟨⟨Z1447,(R Z7289 u82 82),Z1447,Z1447⟩,Z2872,(R (R Z4608 u38 38) u102 102),Z6064⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6714 u68 68) u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z7784 u116 116),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,(R u63 Z3265 63),Z5101⟩,⟨⟨(R u79 Z660 79),(R (R Z6914 u82 82) u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2360,Z3697,(R (R Z5310 u84 84) u124 124)⟩,⟨⟨Z1095,(R Z7144 u74 74),Z1095,Z1095⟩,(R u113 Z2635 113),(R Z4140 u91 91),(R (R (R Z5479 u38 38) u102 102) u124 124)⟩,⟨⟨(R u94 Z1536 94),(R Z7407 u88 88),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u113 Z2943 113),Z4753,(R Z6156 u74 74)⟩⟩,⟨⟨⟨Z294,(R (R Z6751 u68 68) u82 82),Z294,Z294⟩,Z2131,Z3424,(R Z5201 u84 84)⟩,⟨⟨(R u79 Z755 79),Z6970,(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z2400 u102 102),Z3769,(R Z5346 u91 91)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z7193 u82 82),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u113 Z2733 113),(R Z4236 u84 84),(R (R (R (R Z5623 u38 38) u91 91) u102 102) u124 124)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),Z7488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3014 u90 90) u124 124),Z4792,(R Z6232 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u36 Z1825 36),(R Z7563 u88 88),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u63 Z3137 63),(R (R Z4872 u38 38) u102 102)⟩,⟨⟨Z378,(R (R Z6799 u68 68) u88 88),Z378,Z378⟩,(R u108 Z2173 108),Z3550,(R (R Z5246 u84 84) u91 91)⟩,⟨⟨Z971,(R (R Z7051 u74 74) u82 82),Z971,Z971⟩,(R u113 Z2528 113),Z3873,(R Z5394 u103 103)⟩,⟨⟨(R (R Z1285 u90 90) u91 91),(R Z7255 u82 82),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,(R Z2805 u102 102),(R Z4484 u103 103),(R (R (R Z5816 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6624,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u36 Z2035 36),Z7739,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u94 Z3223 94),Z5073⟩,⟨⟨(R u15 Z529 15),(R (R Z6882 u68 68) u116 116),(R u15 Z529 15),(R u15 Z529 15)⟩,Z2342,Z3620,(R (R Z5289 u84 84) u103 103)⟩,⟨⟨Z1074,(R Z7098 u74 74),Z1074,Z1074⟩,(R u49 Z2548 49),Z4004,Z5416⟩,⟨⟨(R Z1471 u30 30),(R (R Z7317 u88 88) u116 116),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2883,(R Z4628 u103 103),(R Z6092 u116 116)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6724 u68 68),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z2083,(R Z7795 u116 116),Z2083,Z2083⟩,(R u63 Z3270 63),(R (R Z5158 u38 38) u102 102)⟩,⟨⟨Z689,(R Z6932 u88 88),Z689,Z689⟩,Z2375,Z3722,Z5315⟩,⟨⟨(R u94 Z1122 94),(R Z7157 u74 74),(R u94 Z1122 94),(R u94 Z1122 94)⟩,Z2660,Z4172,(R Z5492 u124 124)⟩,⟨⟨(R u94 (R Z1551 u90 90) 94),Z7422,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,(R u113 Z2953 113),(R (R Z4771 u84 84) u91 91),(R Z6172 u82 82)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z6757 u68 68) u82 82),(R Z298 u102 102),(R Z298 u102 102)⟩,Z2136,Z3458,(R Z5205 u84 84)⟩,⟨⟨(R u15 Z767 15),Z6999,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u63 (R u15 Z2421 15) 63),Z3813,(R Z5351 u91 91)⟩,⟨⟨Z1188,(R Z7201 u82 82),Z1188,Z1188⟩,(R u113 Z2745 113),Z4254,(R (R (R Z5791 u38 38) u102 102) u103 103)⟩,⟨⟨(R (R Z1760 u100 100) u102 102),(R Z7522 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u63 Z3024 63),(R Z4797 u124 124),Z6280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6340 u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u36 Z1771 36),(R (R Z7536 u88 88) u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z3068 u91 91) u124 124),(R Z4805 u103 103)⟩,⟨⟨(R u79 Z328 79),(R (R Z6776 u68 68) u116 116),(R u79 Z328 79),(R u79 Z328 79)⟩,Z2145,Z3488,(R (R (R Z5213 u38 38) u84 84) u102 102)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7019 u116 116),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2475 u44 44),Z3831,Z5362⟩,⟨⟨Z1198,(R (R (R Z7212 u82 82) u88 88) u116 116),Z1198,Z1198⟩,(R Z2778 u38 38),Z4286,(R (R (R Z5800 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u36 Z1837 36),Z7601,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z3175,(R Z4901 u124 124)⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R Z6839 u68 68),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,(R Z2214 u44 44),Z3574,(R Z5255 u84 84)⟩,⟨⟨Z980,(R (R Z7065 u74 74) u116 116),Z980,Z980⟩,(R u113 Z2534 113),Z3880,Z5400⟩,⟨⟨(R u26 Z1308 26),(R Z7264 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u127 Z2837 127),(R Z4508 u124 124),(R Z5992 u68 68)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z6672,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z2040,Z7765,Z2040,Z2040⟩,(R u63 Z3238 63),Z5083⟩,⟨⟨(R u15 Z622 15),(R Z6893 u74 74),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2348,Z3661,(R (R Z5301 u84 84) u124 124)⟩,⟨⟨Z1080,(R Z7131 u74 74),Z1080,Z1080⟩,(R u113 Z2575 113),Z4032,(R (R Z5445 u38 38) u102 102)⟩,⟨⟨(R u94 Z1482 94),Z7363,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z4688 u124 124),(R (R Z6116 u74 74) u88 88)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z6738 u68 68) u74 74),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z2107,(R Z7820 u116 116),Z2107,Z2107⟩,Z3375,(R (R Z5164 u38 38) u102 102)⟩,⟨⟨(R u94 Z717 94),Z6945,(R u94 Z717 94),(R u94 Z717 94)⟩,Z2386,Z3760,Z5324⟩,⟨⟨Z1167,(R Z7172 u74 74),Z1167,Z1167⟩,Z2700,(R Z4192 u84 84),Z5503⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),Z7451,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2965,(R (R Z4782 u84 84) u124 124),(R Z6200 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6372 u88 88),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7548 u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R (R Z3095 u28 28) u44 44),(R Z4811 u124 124)⟩,⟨⟨(R u79 Z343 79),(R Z6784 u68 68),(R u79 Z343 79),(R u79 Z343 79)⟩,Z2155,Z3496,(R (R Z5220 u84 84) u124 124)⟩,⟨⟨Z917,(R Z7034 u116 116),Z917,Z917⟩,(R Z2479 u44 44),Z3859,(R (R Z5385 u38 38) u102 102)⟩,⟨⟨Z1235,(R Z7218 u82 82),Z1235,Z1235⟩,Z2792,Z4300,(R (R (R Z5809 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1919 u102 102) u103 103),Z7617,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,(R Z3200 u30 30),(R (R Z5060 u84 84) u91 91)⟩,⟨⟨(R u1 Z426 1),(R Z6847 u68 68),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u108 (R u76 Z2272 76) 108),Z3589,(R (R (R Z5278 u38 38) u84 84) u102 102)⟩,⟨⟨Z989,(R (R Z7085 u74 74) u88 88),Z989,Z989⟩,(R u113 Z2539 113),Z3885,(R Z5406 u124 124)⟩,⟨⟨(R Z1363 u28 28),(R (R Z7275 u82 82) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2855 u103 103),(R (R Z4596 u38 38) u102 102),(R Z6032 u74 74)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6704 u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z2050,Z7776,Z2050,Z2050⟩,(R u127 Z3257 127),Z5087⟩,⟨⟨(R u79 Z648 79),(R (R Z6903 u82 82) u88 88),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2354,Z3683,(R Z5307 u84 84)⟩,⟨⟨Z1088,(R Z7137 u74 74),Z1088,Z1088⟩,(R u113 Z2632 113),Z4048,(R (R Z5474 u38 38) u102 102)⟩,⟨⟨(R u96 (R u94 Z1528 94) 96),(R Z7396 u116 116),(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,(R u49 Z2921 49),(R Z4732 u124 124),(R Z6140 u74 74)⟩⟩,⟨⟨⟨Z284,(R (R Z6748 u68 68) u82 82),Z284,Z284⟩,⟨Z2121,Z7839,Z2121,Z2121⟩,Z3399,(R Z5196 u84 84)⟩,⟨⟨(R u15 Z741 15),(R Z6957 u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2396 u102 102),Z3764,(R (R (R Z5343 u38 38) u91 91) u102 102)⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z7187 u82 82),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u113 Z2727 113),(R (R (R Z4218 u38 38) u84 84) u102 102),(R Z5508 u124 124)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z7471 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u26 Z2984 26),Z4787,(R Z6220 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6416,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u36 Z1821 36),(R Z7555 u88 88),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u63 Z3125 63),(R (R Z4840 u38 38) u102 102)⟩,⟨⟨Z366,(R Z6792 u68 68),Z366,Z366⟩,(R u108 Z2165 108),Z3540,(R (R (R Z5239 u84 84) u91 91) u103 103)⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R (R Z7044 u74 74) u82 82),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,(R u113 Z2525 113),Z3864,(R (R Z5389 u38 38) u102 102)⟩,⟨⟨(R u26 Z1241 26),(R Z7248 u82 82),(R u26 Z1241 26),(R u26 Z1241 26)⟩,(R Z2802 u102 102),Z4356,(R (R Z5813 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z6600,(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z2001,Z7734,Z2001,Z2001⟩,Z3220,(R Z5070 u84 84)⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z6855 u68 68),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,Z2295,Z3595,(R (R (R Z5282 u38 38) u84 84) u102 102)⟩,⟨⟨Z1070,(R (R (R Z7092 u74 74) u88 88) u116 116),Z1070,Z1070⟩,(R u49 Z2544 49),Z3986,(R Z5413 u124 124)⟩,⟨⟨(R Z1468 u30 30),(R (R Z7290 u82 82) u116 116),(R Z1468 u30 30),(R Z1468 u30 30)⟩,Z2875,(R (R Z4612 u38 38) u102 102),Z6072⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6716 u68 68),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z7791 u116 116),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,(R u63 Z3266 63),(R (R (R Z5118 u38 38) u91 91) u102 102)⟩,⟨⟨Z669,(R Z6915 u82 82),Z669,Z669⟩,Z2361,Z3706,(R Z5311 u84 84)⟩,⟨⟨(R u94 Z1110 94),(R Z7151 u74 74),(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R u113 Z2636 113),Z4144,(R Z5484 u103 103)⟩,⟨⟨(R u96 (R u94 Z1540 94) 96),(R (R Z7408 u88 88) u116 116),(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,(R u113 Z2946 113),Z4765,(R (R Z6160 u74 74) u116 116)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z6754 u68 68) u82 82),(R Z295 u102 102),(R Z295 u102 102)⟩,Z2133,Z3452,(R Z5202 u84 84)⟩,⟨⟨(R (R (R u79 (R Z757 u75 75) 79) u80 80) u95 95),Z6992,(R (R (R u79 (R Z757 u75 75) 79) u80 80) u95 95),(R (R (R u79 (R Z757 u75 75) 79) u80 80) u95 95)⟩,(R u63 (R u15 Z2411 15) 63),Z3773,(R Z5348 u91 91)⟩,⟨⟨Z1183,(R Z7195 u82 82),Z1183,Z1183⟩,(R u113 Z2738 113),(R Z4240 u84 84),(R (R Z5676 u38 38) u102 102)⟩,⟨⟨(R Z1737 u38 38),(R Z7494 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z3015 u90 90) u124 124),Z4793,Z6244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6436,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u36 Z1828 36),(R (R Z7564 u88 88) u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 Z3139 63),(R (R Z4873 u38 38) u102 102)⟩,⟨⟨Z383,(R (R (R Z6803 u68 68) u88 88) u116 116),Z383,Z383⟩,(R u108 Z2174 108),Z3563,(R (R (R Z5249 u38 38) u84 84) u102 102)⟩,⟨⟨Z973,(R (R Z7052 u74 74) u82 82),Z973,Z973⟩,(R u113 Z2529 113),Z3874,(R (R Z5395 u103 103) u124 124)⟩,⟨⟨(R Z1286 u90 90),(R Z7256 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2806,Z4492,Z5846⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6640,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u36 Z2036 36),Z7740,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z3224 u128 128),(R Z5075 u91 91)⟩,⟨⟨(R u15 Z531 15),(R (R Z6884 u74 74) u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2343,Z3632,(R (R (R Z5290 u84 84) u103 103) u124 124)⟩,⟨⟨Z1075,(R Z7100 u74 74),Z1075,Z1075⟩,(R u49 Z2550 49),(R (R Z4016 u38 38) u102 102),(R Z5417 u124 124)⟩,⟨⟨(R u94 Z1478 94),(R Z7329 u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2884,(R Z4636 u103 103),Z6096⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6728 u68 68) u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z2084,Z7796,Z2084,Z2084⟩,(R u63 Z3272 63),(R (R Z5159 u38 38) u102 102)⟩,⟨⟨(R Z692 u30 30),Z6937,(R Z692 u30 30),(R Z692 u30 30)⟩,Z2377,Z3739,(R (R Z5318 u38 38) u102 102)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R Z7159 u74 74),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u36 Z2664 36),Z4176,Z5493⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),Z7444,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2955 113),(R Z4772 u84 84),(R Z6176 u82 82)⟩⟩,⟨⟨⟨(R Z299 u102 102),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z299 u102 102),(R Z299 u102 102)⟩,Z2141,Z3460,(R (R Z5206 u84 84) u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7006 u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u127 (R u79 Z2437 79) 127),Z3817,Z5356⟩,⟨⟨Z1189,(R (R Z7202 u82 82) u88 88),Z1189,Z1189⟩,Z2753,Z4256,(R (R (R Z5792 u38 38) u102 102) u103 103)⟩,⟨⟨(R (R Z1761 u100 100) u102 102),(R Z7524 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z3025 63),Z4798,Z6292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6344,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u36 Z1774 36),(R Z7537 u88 88),(R u36 Z1774 36),(R u36 Z1774 36)⟩,(R Z3092 u44 44),Z4806⟩,⟨⟨(R u79 Z331 79),(R Z6778 u68 68),(R u79 Z331 79),(R u79 Z331 79)⟩,Z2146,Z3489,(R (R Z5214 u84 84) u103 103)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7020,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R Z2476 u44 44),Z3832,(R (R (R Z5382 u38 38) u102 102) u103 103)⟩,⟨⟨Z1201,(R (R Z7213 u82 82) u88 88),Z1201,Z1201⟩,Z2781,Z4288,(R (R Z5801 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6548,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u36 Z1843 36) u44 44),Z7604,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,Z3177,Z4902⟩,⟨⟨Z406,(R Z6841 u68 68),Z406,Z406⟩,(R u108 Z2217 108),Z3575,(R (R Z5256 u84 84) u124 124)⟩,⟨⟨Z982,(R Z7067 u74 74),Z982,Z982⟩,(R u113 Z2535 113),Z3881,(R Z5401 u124 124)⟩,⟨⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R Z7265 u82 82),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,(R u127 Z2841 127),Z4512,(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z6692 u116 116),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u36 Z2047 36),(R Z7766 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3247 63),Z5084⟩,⟨⟨(R u15 Z634 15),(R Z6899 u74 74),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2349,Z3668,(R Z5302 u84 84)⟩,⟨⟨Z1082,(R Z7133 u74 74),Z1082,Z1082⟩,Z2594,Z4036,Z5450⟩,⟨⟨(R u94 Z1483 94),Z7369,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R (R (R Z2911 u88 88) u116 116) u128 128),Z4696,(R Z6120 u74 74)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z6739 u68 68) u74 74),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z2108,(R Z7827 u116 116),Z2108,Z2108⟩,Z3378,(R Z5190 u124 124)⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z6946 u88 88),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z2387,Z3761,(R Z5325 u124 124)⟩,⟨⟨Z1168,(R (R Z7174 u82 82) u88 88),Z1168,Z1168⟩,(R u49 Z2706 49),(R (R Z4201 u84 84) u91 91),(R Z5504 u124 124)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R Z7458 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2977,(R Z4783 u84 84),(R Z6204 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6380 u88 88),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7549 u88 88) u116 116),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R Z3096 u28 28) u44 44),Z4812⟩,⟨⟨(R Z349 u103 103),(R Z6786 u68 68),(R Z349 u103 103),(R Z349 u103 103)⟩,Z2156,Z3498,(R Z5221 u84 84)⟩,⟨⟨Z922,Z7036,Z922,Z922⟩,(R u108 Z2491 108),Z3860,(R (R Z5386 u38 38) u102 102)⟩,⟨⟨(R u26 Z1236 26),(R Z7220 u82 82),(R u26 Z1236 26),(R u26 Z1236 26)⟩,Z2794,Z4304,(R (R Z5810 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1920 u102 102) u103 103),Z7629,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R Z3201 u30 30),(R Z5061 u84 84)⟩,⟨⟨(R u65 Z449 65),(R Z6849 u68 68),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u108 (R u76 Z2275 76) 108),Z3591,(R (R (R Z5279 u38 38) u84 84) u102 102)⟩,⟨⟨Z1025,(R (R Z7087 u74 74) u88 88),Z1025,Z1025⟩,(R u113 Z2540 113),Z3886,Z5408⟩,⟨⟨(R Z1364 u28 28),(R Z7276 u82 82),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2859,(R (R Z4600 u38 38) u102 102),(R Z6036 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6708 u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z2076,(R Z7779 u116 116),Z2076,Z2076⟩,(R u127 Z3260 127),Z5090⟩,⟨⟨(R u79 Z657 79),(R Z6908 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2355,Z3684,(R (R Z5308 u84 84) u124 124)⟩,⟨⟨Z1089,(R (R Z7142 u74 74) u116 116),Z1089,Z1089⟩,(R u113 Z2633 113),Z4128,(R (R Z5477 u38 38) u102 102)⟩,⟨⟨(R u96 (R u94 Z1529 94) 96),(R Z7402 u88 88),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,(R u49 Z2932 49),(R Z4751 u84 84),(R Z6144 u74 74)⟩⟩,⟨⟨⟨Z285,(R (R Z6749 u68 68) u82 82),Z285,Z285⟩,⟨Z2125,(R Z7850 u116 116),Z2125,Z2125⟩,Z3418,(R (R (R Z5199 u38 38) u84 84) u102 102)⟩,⟨⟨(R u79 Z748 79),(R Z6958 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R Z2398 u102 102),Z3765,(R (R Z5344 u91 91) u103 103)⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R (R Z7188 u82 82) u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u113 Z2731 113),(R (R (R Z4220 u38 38) u84 84) u102 102),(R (R (R Z5621 u38 38) u91 91) u102 102)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),Z7472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3008,(R (R Z4790 u38 38) u102 102),(R (R Z6224 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6420,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u36 Z1822 36),(R Z7556 u88 88),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z3127 63),Z4846⟩,⟨⟨Z375,(R (R Z6796 u68 68) u88 88),Z375,Z375⟩,Z2167,Z3545,(R (R Z5244 u84 84) u91 91)⟩,⟨⟨(R Z966 u84 84),(R (R Z7046 u74 74) u82 82),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u113 Z2526 113),Z3866,(R Z5390 u103 103)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R Z7250 u82 82),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R Z2803 u102 102),(R (R (R Z4436 u38 38) u91 91) u102 102),(R (R (R Z5814 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z2002,Z7735,Z2002,Z2002⟩,(R u94 Z3221 94),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u26 Z478 26),(R (R Z6866 u68 68) u116 116),(R u26 Z478 26),(R u26 Z478 26)⟩,Z2300,Z3596,(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124)⟩,⟨⟨Z1071,(R (R Z7094 u74 74) u88 88),Z1071,Z1071⟩,(R u49 Z2545 49),Z3988,Z5414⟩,⟨⟨(R Z1469 u30 30),(R (R Z7291 u82 82) u116 116),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2878,(R (R (R Z4616 u38 38) u102 102) u124 124),Z6080⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6721 u68 68),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z2080 u102 102) u103 103),Z7793,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R u63 Z3267 63),(R (R Z5129 u38 38) u102 102)⟩,⟨⟨Z671,(R Z6916 u82 82),Z671,Z671⟩,Z2364,Z3713,(R (R Z5312 u84 84) u124 124)⟩,⟨⟨(R u94 Z1111 94),(R Z7154 u74 74),(R u94 Z1111 94),(R u94 Z1111 94)⟩,(R Z2645 u116 116),(R (R Z4156 u38 38) u102 102),(R (R Z5486 u103 103) u124 124)⟩,⟨⟨(R u96 (R u94 Z1541 94) 96),(R Z7409 u88 88),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,(R u113 Z2947 113),(R Z4768 u84 84),(R Z6164 u74 74)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z6755 u68 68) u82 82),(R Z296 u102 102),(R Z296 u102 102)⟩,Z2134,Z3455,(R Z5203 u84 84)⟩,⟨⟨(R u15 Z760 15),Z6994,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u63 (R u15 Z2417 15) 63),Z3774,(R Z5349 u91 91)⟩,⟨⟨Z1185,(R (R Z7199 u82 82) u116 116),Z1185,Z1185⟩,(R u113 Z2739 113),(R Z4244 u84 84),(R (R Z5677 u38 38) u102 102)⟩,⟨⟨Z1758,(R Z7499 u88 88),Z1758,Z1758⟩,(R Z3016 u90 90),Z4795,Z6256⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6440 u116 116),Z35,Z35⟩,⟨(R u36 Z1830 36),(R (R Z7565 u88 88) u116 116),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u63 Z3140 63),(R (R (R Z4874 u38 38) u102 102) u124 124)⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z6804 u68 68) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,(R u108 Z2176 108),Z3564,(R (R Z5250 u84 84) u103 103)⟩,⟨⟨Z974,(R Z7055 u74 74),Z974,Z974⟩,(R u113 Z2530 113),Z3875,Z5397⟩,⟨⟨(R u26 Z1296 26),(R Z7258 u82 82),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u63 Z2814 63),Z4496,(R (R Z5960 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6660,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u36 Z2037 36),(R Z7751 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u63 Z3232 63),Z5076⟩,⟨⟨(R Z536 u12 12),(R Z6886 u74 74),(R Z536 u12 12),(R Z536 u12 12)⟩,Z2344,Z3635,(R (R Z5291 u84 84) u103 103)⟩,⟨⟨Z1076,(R (R Z7104 u74 74) u116 116),Z1076,Z1076⟩,(R u49 Z2551 49),(R Z4020 u103 103),(R (R (R Z5434 u38 38) u91 91) u102 102)⟩,⟨⟨(R u94 Z1479 94),Z7331,(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2888,(R Z4640 u103 103),(R (R Z6104 u74 74) u82 82)⟩⟩,⟨⟨⟨Z247,(R Z6729 u68 68),Z247,Z247⟩,⟨Z2095,Z7802,Z2095,Z2095⟩,Z3317,(R (R Z5160 u38 38) u102 102)⟩,⟨⟨(R Z694 u30 30),Z6939,(R Z694 u30 30),(R Z694 u30 30)⟩,Z2380,Z3756,Z5320⟩,⟨⟨Z1130,(R Z7162 u74 74),Z1130,Z1130⟩,Z2665,(R Z4184 u124 124),(R Z5497 u124 124)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),Z7446,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2956 113),(R (R (R Z4775 u38 38) u84 84) u102 102),(R (R Z6180 u82 82) u88 88)⟩⟩,⟨⟨⟨Z300,(R (R Z6762 u68 68) u82 82),Z300,Z300⟩,Z2142,Z3463,(R Z5207 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7007,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u127 (R u79 Z2443 79) 127),Z3828,Z5359⟩,⟨⟨Z1192,(R (R Z7206 u82 82) u88 88),Z1192,Z1192⟩,Z2768,(R Z4264 u91 91),(R (R (R Z5793 u38 38) u102 102) u103 103)⟩,⟨⟨(R Z1762 u100 100),(R Z7525 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 Z3037 63),(R Z4800 u91 91),(R Z6296 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6364 u88 88),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1783,(R Z7544 u88 88),Z1783,Z1783⟩,(R Z3093 u28 28),Z4808⟩,⟨⟨(R u79 Z334 79),(R (R Z6779 u68 68) u88 88),(R u79 Z334 79),(R u79 Z334 79)⟩,Z2153,Z3491,(R Z5218 u84 84)⟩,⟨⟨(R u26 Z875 26),Z7021,(R u26 Z875 26),(R u26 Z875 26)⟩,(R Z2477 u44 44),Z3854,(R (R Z5383 u38 38) u102 102)⟩,⟨⟨(R Z1207 u32 32),(R (R Z7214 u82 82) u88 88),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2783,Z4297,(R (R Z5802 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6556,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1896 u38 38),Z7608,(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3194,(R Z5057 u84 84)⟩,⟨⟨(R u1 Z414 1),(R (R Z6845 u68 68) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u108 Z2223 108),Z3578,(R Z5257 u84 84)⟩,⟨⟨Z983,(R Z7080 u74 74),Z983,Z983⟩,(R u113 Z2536 113),Z3882,Z5402⟩,⟨⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z7271 u82 82),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,(R u127 Z2847 127),(R (R (R Z4592 u38 38) u102 102) u103 103),(R Z6016 u68 68)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z6696,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u36 Z2048 36),(R Z7767 u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u127 Z3254 127),Z5085⟩,⟨⟨(R u79 Z645 79),(R Z6900 u74 74),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2351,Z3670,(R Z5303 u84 84)⟩,⟨⟨Z1083,(R (R Z7134 u74 74) u116 116),Z1083,Z1083⟩,(R u49 Z2597 49),Z4040,Z5453⟩,⟨⟨Z1492,Z7387,Z1492,Z1492⟩,Z2912,Z4712,(R Z6132 u74 74)⟩⟩,⟨⟨⟨Z275,(R (R (R Z6745 u68 68) u74 74) u116 116),Z275,Z275⟩,⟨Z2109,Z7829,Z2109,Z2109⟩,Z3380,(R Z5193 u84 84)⟩,⟨⟨(R u15 Z727 15),(R Z6952 u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2390,Z3762,Z5326⟩,⟨⟨Z1171,(R Z7181 u82 82),Z1171,Z1171⟩,(R u49 Z2707 49),(R (R Z4203 u84 84) u91 91),Z5505⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),Z7459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u26 Z2978 26),Z4784,(R Z6208 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6388 u88 88),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1817 u103 103),(R Z7550 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R Z3097 u28 28) u44 44),(R (R (R Z4829 u38 38) u91 91) u102 102)⟩,⟨⟨Z353,(R (R Z6790 u68 68) u116 116),Z353,Z353⟩,(R Z2159 u44 44),Z3525,(R (R Z5235 u84 84) u91 91)⟩,⟨⟨Z940,(R (R (R Z7039 u74 74) u82 82) u88 88),Z940,Z940⟩,(R (R Z2504 u80 80) u128 128),Z3861,(R (R Z5387 u38 38) u102 102)⟩,⟨⟨(R u26 Z1238 26),(R (R Z7224 u82 82) u116 116),(R u26 Z1238 26),(R u26 Z1238 26)⟩,(R Z2800 u102 102),Z4324,(R (R Z5811 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6588,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1922 u102 102),(R Z7631 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z3203 u30 30),(R (R (R Z5064 u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z450 65),(R (R Z6853 u68 68) u116 116),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u108 (R u76 Z2281 76) 108),Z3593,(R (R (R Z5280 u38 38) u84 84) u102 102)⟩,⟨⟨Z1046,(R (R Z7088 u74 74) u88 88),Z1046,Z1046⟩,Z2541,Z3980,Z5411⟩,⟨⟨(R Z1366 u28 28),(R Z7277 u82 82),(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2871,(R (R Z4604 u38 38) u102 102),Z6044⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6713 u68 68) u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z7783,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z5093 u38 38) u102 102)⟩,⟨⟨(R u79 Z659 79),(R Z6910 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2358,Z3686,(R Z5309 u84 84)⟩,⟨⟨Z1092,(R Z7143 u74 74),Z1092,Z1092⟩,(R u113 Z2634 113),Z4132,(R (R Z5478 u38 38) u102 102)⟩,⟨⟨(R u96 (R u94 Z1530 94) 96),(R Z7404 u88 88),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,(R u113 Z2940 113),Z4752,(R Z6148 u74 74)⟩⟩,⟨⟨⟨Z287,(R (R (R Z6750 u68 68) u82 82) u88 88),Z287,Z287⟩,Z2130,Z3420,(R (R Z5200 u84 84) u103 103)⟩,⟨⟨(R u79 Z750 79),Z6969,(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2399 u102 102),Z3767,(R Z5345 u91 91)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R Z7189 u82 82),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u113 Z2732 113),(R Z4228 u84 84),(R (R (R Z5622 u38 38) u91 91) u102 102)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R Z7486 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R Z3013 u90 90) u124 124),(R Z4791 u103 103),(R Z6228 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u36 Z1824 36),(R Z7562 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u63 Z3128 63),(R (R (R Z4868 u38 38) u102 102) u103 103)⟩,⟨⟨Z377,(R (R Z6797 u68 68) u88 88),Z377,Z377⟩,Z2170,Z3546,(R (R (R Z5245 u84 84) u91 91) u124 124)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R (R Z7050 u74 74) u82 82) u116 116),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u113 Z2527 113),Z3868,(R Z5393 u103 103)⟩,⟨⟨(R (R Z1283 u90 90) u91 91),(R (R Z7254 u82 82) u116 116),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,(R Z2804 u102 102),(R (R Z4480 u38 38) u102 102),(R (R Z5815 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6620 u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z2030,(R Z7738 u116 116),Z2030,Z2030⟩,(R u94 Z3222 94),(R Z5072 u84 84)⟩,⟨⟨(R Z481 u12 12),(R (R Z6881 u68 68) u116 116),(R Z481 u12 12),(R Z481 u12 12)⟩,Z2318,Z3613,(R (R (R Z5284 u38 38) u84 84) u102 102)⟩,⟨⟨Z1072,(R Z7097 u74 74),Z1072,Z1072⟩,(R u49 Z2547 49),(R Z4000 u91 91),(R Z5415 u124 124)⟩,⟨⟨(R Z1470 u30 30),(R Z7292 u82 82),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2880,(R (R Z4620 u38 38) u102 102),Z6088⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6722 u68 68),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z7794 u116 116),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R u63 Z3269 63),(R (R (R Z5157 u38 38) u102 102) u103 103)⟩,⟨⟨Z676,Z6930,Z676,Z676⟩,Z2367,Z3719,(R Z5314 u91 91)⟩,⟨⟨Z1112,(R (R Z7155 u74 74) u116 116),Z1112,Z1112⟩,(R u36 Z2653 36),(R Z4160 u103 103),(R Z5487 u103 103)⟩,⟨⟨(R u96 (R u94 Z1542 94) 96),Z7421,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,(R u113 Z2952 113),(R Z4769 u84 84),(R Z6168 u74 74)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z6756 u68 68) u82 82),(R Z297 u102 102),(R Z297 u102 102)⟩,Z2135,Z3456,(R Z5204 u84 84)⟩,⟨⟨(R u15 Z762 15),(R Z6998 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u63 (R u15 Z2420 15) 63),Z3810,(R (R Z5350 u91 91) u124 124)⟩,⟨⟨Z1186,(R Z7200 u82 82),Z1186,Z1186⟩,(R u113 Z2744 113),(R Z4252 u84 84),(R (R (R Z5678 u38 38) u102 102) u124 124)⟩,⟨⟨(R (R Z1759 u100 100) u102 102),(R Z7500 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,(R (R Z3017 u90 90) u124 124),Z4796,Z6260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u36 Z1831 36),(R Z7566 u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u127 Z3153 127),(R (R Z4875 u38 38) u102 102)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z6815 u68 68) u116 116),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,(R Z2187 u74 74),Z3570,(R Z5251 u84 84)⟩,⟨⟨Z976,(R Z7058 u74 74),Z976,Z976⟩,(R u113 Z2531 113),Z3876,Z5398⟩,⟨⟨(R u26 Z1297 26),(R (R Z7262 u82 82) u116 116),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u63 Z2826 63),Z4500,(R (R Z5964 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6664 u116 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z2038,Z7755,Z2038,Z2038⟩,(R u63 Z3233 63),(R (R Z5079 u38 38) u102 102)⟩,⟨⟨Z618,(R Z6888 u74 74),Z618,Z618⟩,Z2345,Z3641,(R (R Z5296 u84 84) u124 124)⟩,⟨⟨Z1077,(R Z7105 u74 74),Z1077,Z1077⟩,(R u113 Z2572 113),Z4024,(R Z5439 u91 91)⟩,⟨⟨(R u94 Z1480 94),Z7356,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R Z4644 u103 103) u124 124),(R Z6108 u74 74)⟩⟩,⟨⟨⟨Z259,(R (R (R Z6731 u68 68) u74 74) u82 82),Z259,Z259⟩,⟨Z2096,Z7814,Z2096,Z2096⟩,Z3325,(R (R Z5161 u38 38) u102 102)⟩,⟨⟨(R Z695 u30 30),(R Z6943 u116 116),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2381,Z3758,Z5321⟩,⟨⟨Z1153,(R Z7169 u74 74),Z1153,Z1153⟩,(R u36 Z2666 36),Z4188,Z5498⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),Z7449,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2958 113),(R (R Z4776 u84 84) u103 103),(R Z6184 u82 82)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6763 u68 68) u82 82),(R u15 Z309 15),(R u15 Z309 15)⟩,Z2143,Z3465,(R (R Z5209 u84 84) u91 91)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7008,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u127 (R u79 Z2446 79) 127),Z3829,Z5360⟩,⟨⟨Z1194,(R (R Z7208 u82 82) u88 88),Z1194,Z1194⟩,(R Z2774 u38 38),(R (R Z4280 u38 38) u102 102),(R (R Z5797 u38 38) u102 102)⟩,⟨⟨(R Z1763 u102 102),(R (R Z7528 u88 88) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z3056 127),Z4801,Z6312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15011 ok15011)
