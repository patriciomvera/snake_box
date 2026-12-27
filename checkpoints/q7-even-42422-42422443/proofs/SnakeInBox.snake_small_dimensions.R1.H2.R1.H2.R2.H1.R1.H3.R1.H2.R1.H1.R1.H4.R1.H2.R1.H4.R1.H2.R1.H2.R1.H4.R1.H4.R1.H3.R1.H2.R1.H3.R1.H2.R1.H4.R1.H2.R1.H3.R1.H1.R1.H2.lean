import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s21644 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963853888912785432) (lf 90119) (lf 90119)) (node (lf 15771984011) (lf 1004418176765280294) (lf 15771984011) (lf 15771984011)) (node (lf 7047274535) (lf 9002902902068126203924) (lf 7047274535) (lf 7047274535)) (lf 3293511)) (node (node (lf 5033385995) (lf 1134992876326617116) (lf 5033385995) (lf 5033385995)) (node (lf 16845856947) (lf 1098987168514957382) (lf 16845856947) (lf 16845856947)) (node (lf 7852679219) (lf 9003056033251550101540) (lf 7852679219) (lf 7852679219)) (lf 3506559)) (node (node (lf 1237015) (lf 102261024309300) (lf 1237015) (lf 1237015)) (node (lf 1663117) (lf 8560036922513145774088) (lf 1663117) (lf 1663117)) (node (lf 8255332443) (lf 1098989367538040888) (lf 8255332443) (lf 8255332443)) (lf 107214866432044)) (node (node (lf 14832345229) (lf 738667311078342668) (lf 14832345229) (lf 14832345229)) (node (lf 9224371956933029675162) (lf 7748515293456293724172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260681) (lf 136347495235600))) (node (node (node (lf 1089541) (lf 963853890657894424) (lf 1089541) (lf 1089541)) (node (lf 63225878454323) (lf 891810589130145842) (lf 63225878454323) (lf 63225878454323)) (node (lf 13282196226605860044840) (lf 6272640672762163413028) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3359067)) (node (node (lf 9887652990688889487364) (lf 5234917416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1630403) (lf 1062964968028889170) (lf 1630403) (lf 1630403)) (node (lf 68727597867061) (lf 9002956955159259398182) (lf 68727597867061) (lf 68727597867061)) (lf 13087146000)) (node (node (lf 1253401) (lf 1135043453861691444) (lf 1253401) (lf 1253401)) (node (lf 6107619411) (lf 7748515291257270468616) (lf 6107619411) (lf 6107619411)) (node (lf 1711438235534573684) (lf 8560235113882099269700) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 100066497658934)) (node (node (lf 1237135) (lf 122610311593996) (lf 1237135) (lf 1237135)) (node (lf 1585337444088922144) (lf 9003056020057410568204) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3375389) (lf 136347495333904))) (node (node (node (lf 11074117765) (lf 85769423487004) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 14967078968) (lf 64325255864341) (lf 64325255864341)) (node (lf 15906726059) (lf 801730897383931940) (lf 15906726059) (lf 15906726059)) (lf 3342697)) (node (node (lf 1204243) (lf 1117010363385823272) (lf 1204243) (lf 1204243)) (node (lf 14564253893) (lf 1099005860212703327) (lf 14564253893) (lf 14564253893)) (node (lf 16712130803) (lf 1062970469747884074) (lf 16712130803) (lf 16712130803)) (lf 107212853018652)) (node (node (lf 118757524668552) (lf 1117012562409160794) (lf 118757524668552) (lf 118757524668552)) (node (lf 186924762021956) (lf 8707529812508821061644) (lf 186924762021956) (lf 186924762021956)) (node (lf 1007735) (lf 1062970472432238674) (lf 1007735) (lf 1007735)) (lf 13087146080)) (node (node (lf 1400995) (lf 1004413777510744084) (lf 1400995) (lf 1400995)) (node (lf 1892515) (lf 7231871355800711905300) (lf 1892515) (lf 1892515)) (lf 3309863) (lf 1135043453861691408))) (node (node (node (lf 11208417415) (lf 981870486713958428) (lf 11208417415) (lf 11208417415)) (node (lf 1107986125593821334) (lf 1044942872669577284) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1957999) (lf 9002893903664964468772) (lf 1957999) (lf 1957999)) (lf 3449251)) (node (node (lf 29139004465171) (lf 136347495333932) (lf 29139004465171) (lf 29139004465171)) (node (lf 1777801) (lf 972858892499451912) (lf 1777801) (lf 1777801)) (node (lf 13872496543863466164280) (lf 9002920932959310135346) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107214597963816)) (node (node (lf 14698373275) (lf 1004410478170505224) (lf 14698373275) (lf 14698373275)) (node (lf 16711885015) (lf 7231889365801174908940) (lf 16711885015) (lf 16711885015)) (lf 8658034785) (lf 1134990677302771728)) (node (node (lf 31338833174565) (lf 909817291058266148) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852564517) (lf 8560090972305744085012) (lf 7852564517) (lf 7852564517)) (lf 3522871) (lf 963853888912687128)))) (node (node (node (node (lf 1138821) (lf 1134990677303001112) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 1098969576328912934) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638257863) (lf 8560235087493820203028) (lf 15638257863) (lf 15638257863)) (lf 3244363)) (node (node (lf 11476770955) (lf 3490021416) (lf 11476770955) (lf 11476770955)) (node (lf 1532061) (lf 118760812568650) (lf 1532061) (lf 1532061)) (node (lf 16846332147) (lf 9002812839971183280166) (lf 16846332147) (lf 16846332147)) (lf 107212852920336)) (node (node (lf 5838675991) (lf 6443089972) (lf 5838675991) (lf 5838675991)) (node (lf 1941701) (lf 8707628889501600137224) (lf 1941701) (lf 1941701)) (node (lf 16980599003) (lf 14765719608) (lf 16980599003) (lf 16980599003)) (lf 13087014956)) (node (node (lf 270351) (lf 1004400582834143244) (lf 270351) (lf 270351)) (node (lf 14832853149) (lf 9002893890470824935436) (lf 14832853149) (lf 14832853149)) (lf 3244301) (lf 102258474057744))) (node (node (node (lf 4630585349) (lf 83570400690200) (lf 4630585349) (lf 4630585349)) (node (lf 837769598262853778) (lf 120958225211442) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136355080093924) (lf 990883188492779556) (lf 136355080093924) (lf 136355080093924)) (lf 3408225)) (node (node (lf 85771370446980) (lf 138546787024936) (lf 85771370446980) (lf 85771370446980)) (node (lf 1459221259480481796) (lf 14967079128) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104933028083) (lf 8560090984400371990570) (lf 139104933028083) (lf 139104933028083)) (lf 107212584583192)) (node (node (lf 10330428900450345598996) (lf 9298276005921082507318) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 63228026183699) (lf 1062968268442927112) (lf 63228026183699) (lf 63228026183699)) (node (lf 139105067245789) (lf 1098997069488488516) (lf 139105067245789) (lf 139105067245789)) (lf 102265520914490)) (node (node (lf 2214830105) (lf 1062972117002059788) (lf 2214830105) (lf 2214830105)) (node (lf 876647) (lf 6567779561946705330196) (lf 876647) (lf 876647)) (lf 3490077) (lf 1135007169977434128))) (node (node (node (lf 13221798021) (lf 819740897712635932) (lf 13221798021) (lf 13221798021)) (node (lf 11363716797751741415444) (lf 134148203995192) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16846250155) (lf 9002812838871671652388) (lf 16846250155) (lf 16846250155)) (lf 3342701)) (node (node (lf 10134659219) (lf 136347495694376) (lf 10134659219) (lf 10134659219)) (node (lf 1908935) (lf 5460866824533992112136) (lf 1908935) (lf 1908935)) (node (lf 16577880279) (lf 9003074050948594499626) (lf 16577880279) (lf 16577880279)) (lf 107212853329948)) (node (node (lf 6107144219) (lf 1135043453861691504) (lf 6107144219) (lf 6107144219)) (node (lf 12618104422856248672326) (lf 738667308461096972) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 974943) (lf 134155184308340) (lf 974943) (lf 974943)) (lf 1135043458626453624)) (node (node (lf 88255274378863047984037892) (lf 1044957719029415956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1990851) (lf 9002758786880050085908) (lf 1990851) (lf 1990851)) (lf 3309867) (lf 6715317487938654404632))) (node (node (node (lf 22541129293829) (lf 1134992876326256668) (lf 22541129293829) (lf 22541129293829)) (node (lf 31339772715033) (lf 1098986069003329604) (lf 31339772715033) (lf 31339772715033)) (node (lf 1958123) (lf 9002920925262728740900) (lf 1958123) (lf 1958123)) (lf 3187075)) (node (node (lf 1946361877) (lf 102262098051116) (lf 1946361877) (lf 1946361877)) (node (lf 1663051) (lf 6125057697579801018376) (lf 1663051) (lf 1663051)) (node (lf 136905775554777) (lf 8707908135768241799218) (lf 136905775554777) (lf 136905775554777)) (lf 119859854393384)) (node (node (lf 10477894764999764770828) (lf 1004418174752014344) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136354006220952) (lf 8560054939110678544396) (lf 136354006220952) (lf 136354006220952)) (lf 3219847) (lf 837755296490422288)) (node (node (lf 57728185999399) (lf 118758262431780) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638241477) (lf 891794094777892884) (lf 15638241477) (lf 15638241477)) (lf 3506491) (lf 1116976278524985368)))) (node (node (node (node (lf 1138823) (lf 9150404799263056248856) (lf 1138823) (lf 1138823)) (node (lf 1400975) (lf 1004411579963850794) (lf 1400975) (lf 1400975)) (node (lf 16577781927) (lf 1062968269248233492) (lf 16577781927) (lf 16577781927)) (lf 3457359)) (node (node (lf 11476885643) (lf 117653515894824) (lf 11476885643) (lf 11476885643)) (node (lf 516155) (lf 1044946171204460618) (lf 516155) (lf 516155)) (node (lf 16577880243) (lf 1044926379994841126) (lf 16577880243) (lf 16577880243)) (lf 13086654480)) (node (node (lf 12282175639) (lf 117654187327540) (lf 12282175639) (lf 12282175639)) (node (lf 1941645) (lf 891787497708126216) (lf 1941645) (lf 1941645)) (node (lf 16846250203) (lf 127558113624120) (lf 16846250203) (lf 16846250203)) (lf 13086867508)) (node (node (lf 778267) (lf 1004410478438940684) (lf 778267) (lf 778267)) (node (lf 794719) (lf 9002956940865608237068) (lf 794719) (lf 794719)) (lf 3457297) (lf 136347495268368))) (node (node (node (lf 2483200005) (lf 1134990677303492632) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579237) (lf 1098976173398679602) (lf 31339638579237) (lf 31339638579237)) (node (lf 7315742763) (lf 6567806592340562624548) (lf 7315742763) (lf 7315742763)) (lf 3514795)) (node (node (lf 1171595) (lf 100063074762792) (lf 1171595) (lf 1171595)) (node (lf 12027736550504854511682) (lf 129757339123820) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138555110105330) (lf 120957688021034) (lf 138555110105330) (lf 138555110105330)) (lf 107212584615960)) (node (node (lf 84122774184073) (lf 1135009369001033786) (lf 84122774184073) (lf 84122774184073)) (node (lf 981902380672499858) (lf 6051198665889813790732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549869) (lf 9003056050843736145988) (lf 16980549869) (lf 16980549869)) (lf 10939531342)) (node (node (lf 6509830169) (lf 1004393986301149204) (lf 6509830169) (lf 6509830169)) (node (lf 1892581) (lf 7748371182666264117268) (lf 1892581) (lf 1892581)) (lf 3490079) (lf 1135009369000722448))) (node (node (node (lf 2617319431) (lf 981870486713892892) (lf 2617319431) (lf 2617319431)) (node (lf 93696104730989123407757334) (lf 909834883244310596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68727060930667) (lf 1044925280483213348) (lf 68727060930667) (lf 68727060930667)) (lf 3441009)) (node (node (lf 12013723795) (lf 1135043453861691432) (lf 12013723795) (lf 12013723795)) (node (lf 15637995657) (lf 7231754255613330292744) (lf 15637995657) (lf 15637995657)) (node (lf 16577650871) (lf 120958224891954) (lf 16577650871) (lf 16577650871)) (lf 1116999920441557020)) (node (node (lf 10537361555) (lf 1004384089891045384) (lf 10537361555) (lf 10537361555)) (node (lf 135804250415315) (lf 990882087370522636) (lf 135804250415315) (lf 135804250415315)) (node (lf 2056431) (lf 1099005867192123496) (lf 2056431) (lf 2056431)) (lf 83566373568528)) (node (node (lf 15302172834) (lf 1099000914557960212) (lf 15302172834) (lf 15302172834)) (node (lf 7315726437) (lf 990885386442326036) (lf 7315726437) (lf 7315726437)) (lf 3309875) (lf 702645112269930520))) (node (node (node (lf 10268778631) (lf 837755300114546716) (lf 10268778631) (lf 10268778631)) (node (lf 66524279119913) (lf 1004418178912763974) (lf 66524279119913) (lf 66524279119913)) (node (lf 13577380161132323242088) (lf 120960775913508) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3416479)) (node (node (lf 86321931657363) (lf 136347495694380) (lf 86321931657363) (lf 86321931657363)) (node (lf 12175328513094792527882) (lf 7231862342004387381256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905708437720) (lf 118760409694264) (lf 136905708437720) (lf 136905708437720)) (lf 13087146024)) (node (node (lf 1279039888305586188) (lf 122610311561224) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12765696389844702937114) (lf 8560090967907697573900) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3285391) (lf 1116978477548142608)) (node (node (lf 57727112224777) (lf 1044925280483532836) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906676901) (lf 120956211626004) (lf 15906676901) (lf 15906676901)) (lf 3178821) (lf 963853888912719896)))) (node (node (node (node (lf 1204363) (lf 837753101091291160) (lf 1204363) (lf 1204363)) (node (lf 130853293572238) (lf 1098971775352168490) (lf 130853293572238) (lf 130853293572238)) (node (lf 62129454227497) (lf 1098999265290518548) (lf 62129454227497) (lf 62129454227497)) (lf 3424597)) (node (node (lf 1155085) (lf 136347495268392) (lf 1155085) (lf 1155085)) (node (lf 581699) (lf 1099000918181838922) (lf 581699) (lf 581699)) (node (lf 2007157) (lf 972885282792177702) (lf 2007157) (lf 2007157)) (lf 117660831105040)) (node (node (lf 12282159239) (lf 136347495694388) (lf 12282159239) (lf 12282159239)) (node (lf 43435743043599) (lf 120955406319624) (lf 43435743043599) (lf 43435743043599)) (node (lf 2072701) (lf 1099005860212703288) (lf 2072701) (lf 2072701)) (lf 13087146036)) (node (node (lf 86441664369572614215221262) (lf 945832893937762316) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1827035) (lf 1098997065730392076) (lf 1827035) (lf 1827035)) (lf 3408153) (lf 5234917392))) (node (node (node (lf 10000343173) (lf 819740897712603164) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412517) (lf 122608834625592) (lf 64324987412517) (lf 64324987412517)) (node (lf 7181262891) (lf 972870989006585892) (lf 7181262891) (lf 7181262891)) (lf 3309923)) (node (node (lf 1224988445433233416) (lf 102261024309288) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 15503909063) (lf 129757339156588) (lf 15503909063) (lf 15503909063)) (node (lf 2023543) (lf 8707755008982864412714) (lf 2023543) (lf 2023543)) (lf 107212585041944)) (node (node (lf 84122707067016) (lf 7516979278) (lf 84122707067016) (lf 84122707067016)) (node (lf 7852417093) (lf 7231790286609372577804) (lf 7852417093) (lf 7852417093)) (node (lf 1056891) (lf 120960776290386) (lf 1056891) (lf 1056891)) (lf 117660831318102)) (node (node (lf 352291) (lf 122605479067668) (lf 352291) (lf 352291)) (node (lf 1876131) (lf 8707601874500905631764) (lf 1876131) (lf 1876131)) (lf 3227941) (lf 136347495694352))) (node (node (node (lf 10134560903) (lf 1134992876326191132) (lf 10134560903) (lf 10134560903)) (node (lf 100617260679318) (lf 118760409915460) (lf 100617260679318) (lf 100617260679318)) (node (lf 13429788191944845590572) (lf 972885282657959972) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539313)) (node (node (lf 14161436819) (lf 117653515960364) (lf 14161436819) (lf 14161436819)) (node (lf 15638143173) (lf 6567707497755597504520) (lf 15638143173) (lf 15638143173)) (node (lf 66528306077753) (lf 972885283597484082) (lf 66528306077753) (lf 66528306077753)) (lf 4496654376)) (node (node (lf 12550627475) (lf 1004400582565707784) (lf 12550627475) (lf 12550627475)) (node (lf 8191327264458147414166) (lf 747674507715854348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658067577) (lf 981868287690473488)) (node (node (lf 10847144904496058220550) (lf 122606552809508) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7852630117) (lf 7231925398996240449556) (lf 7852630117) (lf 7852630117)) (lf 3522869) (lf 83566373699608))) (node (node (node (lf 2885787659) (lf 1134992876326469660) (lf 2885787659) (lf 2885787659)) (node (lf 11585104751532957909018) (lf 122610312069190) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1657395039200723048) (lf 1044956070835716132) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539325)) (node (node (lf 85772108734610) (lf 1135043453861691436) (lf 85772108734610) (lf 85772108734610)) (node (lf 1053962173196812426) (lf 8707601867903835865096) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389615731) (lf 1098986069003108408) (lf 8389615731) (lf 8389615731)) (lf 3490021411)) (node (node (lf 14832345243) (lf 1098953083654496264) (lf 14832345243) (lf 14832345243)) (node (lf 120410684874907) (lf 120955674755084) (lf 120410684874907) (lf 120410684874907)) (lf 3350935) (lf 100059182333968)) (node (node (lf 10994736873683535806474) (lf 1004400584578973734) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 9003074085041038983332) (lf 972885281584218132) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661) (lf 1116976278525018136))))) (node (node (node (node (node (lf 286727) (lf 981868287690702872) (lf 286727) (lf 286727)) (node (lf 1053944578863022218) (lf 122610043371558) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6912794663) (lf 9002920916466635718676) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 5033517067) (lf 1116978477548830748) (lf 5033517067) (lf 5033517067)) (node (lf 12550758555) (lf 1099000917913403462) (lf 12550758555) (lf 12550758555)) (node (lf 7986896979) (lf 9003074047650059616292) (lf 7986896979) (lf 7986896979)) (lf 13086588963)) (node (node (lf 1677910035) (lf 102262098051124) (lf 1677910035) (lf 1677910035)) (node (lf 14832722117) (lf 8707610875103090622472) (lf 14832722117) (lf 14832722117)) (node (lf 8255135803) (lf 118761349333048) (lf 8255135803) (lf 8255135803)) (lf 13086867500)) (node (node (lf 990878240020267148) (lf 1004392886252634124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9224371956933029609626) (lf 972885281047347212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293449) (lf 138546786926608))) (node (node (node (lf 872488965) (lf 9298122867041077215256) (lf 872488965) (lf 872488965)) (node (lf 92487031301390908245950482) (lf 1004411580500721714) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13282196226605860028456) (lf 747687701855387684) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3391835)) (node (node (lf 9887652997285959254020) (lf 119852807651368) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1663171) (lf 1062972121699680338) (lf 1663171) (lf 1663171)) (node (lf 8121131109) (lf 1044953871946678310) (lf 8121131109) (lf 8121131109)) (lf 136352529055760)) (node (node (lf 13745439023113) (lf 100062001217590) (lf 13745439023113) (lf 13745439023113)) (node (lf 7718232147) (lf 9002893888271801679880) (lf 7718232147) (lf 7718232147)) (node (lf 1711438235534573676) (lf 120960776175684) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 107214598438966)) (node (node (lf 1826967) (lf 1044912086343999500) (lf 1826967) (lf 1826967)) (node (lf 1585337444088922144) (lf 9003074034455920082956) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3391773) (lf 138546787024912))) (node (node (node (lf 13221601413) (lf 1116978477548240924) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 127550328922168) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040943819) (lf 972875387053162532) (lf 16040943819) (lf 16040943819)) (lf 3178861)) (node (node (lf 3422724115) (lf 1135024762163740712) (lf 3422724115) (lf 3422724115)) (node (lf 15637995717) (lf 1099005867393450088) (lf 15637995717) (lf 15637995717)) (node (lf 16712130791) (lf 1098999266766913578) (lf 16712130791) (lf 16712130791)) (lf 107212853051420)) (node (node (lf 1946378259) (lf 136347495825504) (lf 1946378259) (lf 1946378259)) (node (lf 186924762021908) (lf 9002677717688710758412) (lf 186924762021908) (lf 186924762021908)) (node (lf 1007727) (lf 1098999269451268178) (lf 1007727) (lf 1007727)) (lf 138549404860512)) (node (node (lf 1466531) (lf 122610043224084) (lf 1466531) (lf 1466531)) (node (lf 1990891) (lf 7748380189865518874644) (lf 1990891) (lf 1990891)) (lf 3326247) (lf 702645107438092312))) (node (node (node (lf 13356032135) (lf 85768349843484) (lf 13356032135) (lf 13356032135)) (node (lf 31339772813353) (lf 1044957722250641476) (lf 31339772813353) (lf 31339772813353)) (node (lf 7584211051) (lf 8707755005684329529380) (lf 7584211051) (lf 7584211051)) (lf 3473785)) (node (node (lf 3556941843) (lf 138546787024940) (lf 3556941843) (lf 3556941843)) (node (lf 1908873) (lf 990873291008933896) (lf 1908873) (lf 1908873)) (node (lf 13872528070710259417144) (lf 1062968271261499442) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107214866432040)) (node (node (lf 8043618171440365453450) (lf 1004411577682149384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14564384921) (lf 7305676342096147333132) (lf 14564384921) (lf 14564384921)) (lf 8657969249) (lf 85764591550480)) (node (node (lf 22542605918217) (lf 1004413778584485924) (lf 22542605918217) (lf 22542605918217)) (node (lf 6778560549) (lf 8707664924895688933396) (lf 6778560549) (lf 6778560549)) (lf 3359035) (lf 981868287690604568)))) (node (node (node (node (lf 1204357) (lf 6863008534118911098904) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 1099000915765919782) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638257831) (lf 9002956945263654748180) (lf 15638257831) (lf 15638257831)) (lf 3342667)) (node (node (lf 13624254603) (lf 100059182366760) (lf 13624254603) (lf 13624254603)) (node (lf 2072763) (lf 122610043666506) (lf 2072763) (lf 2072763)) (node (lf 16443662547) (lf 882796790993584166) (lf 16443662547) (lf 16443662547)) (lf 10939072528)) (node (node (lf 5838921751) (lf 7516831796) (lf 5838921751) (lf 5838921751)) (node (lf 1613965) (lf 801715504221143048) (lf 1613965) (lf 1613965)) (node (lf 16980598971) (lf 127557845188664) (lf 16980598971) (lf 16980598971)) (lf 13087146028)) (node (node (lf 778273) (lf 76972189745164) (lf 778273) (lf 778273)) (node (lf 16980353181) (lf 8707754992490189996044) (lf 16980353181) (lf 16980353181)) (lf 3293453) (lf 117653515894800))) (node (node (node (lf 1409392645) (lf 1116976278525444120) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322978) (lf 122610311905330) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1925227) (lf 8560036937906308562980) (lf 1925227) (lf 1925227)) (lf 3440993)) (node (node (lf 1171471) (lf 100060793061416) (lf 1171471) (lf 1171471)) (node (lf 1876165) (lf 127557845188703) (lf 1876165) (lf 1876165)) (node (lf 139104933028069) (lf 9002812842170206535722) (lf 139104933028069) (lf 139104933028069)) (lf 83565836787736)) (node (node (lf 10330428896601853558792) (lf 102261024473146) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 102158438020456222074355730) (lf 1044956068956667912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599029) (lf 1044956072983199812) (lf 16980599029) (lf 16980599029)) (lf 107214866743354)) (node (node (lf 2214830097) (lf 1098955282677751820) (lf 2214830097) (lf 2214830097)) (node (lf 942187) (lf 738671706507608084) (lf 942187) (lf 942187)) (lf 3522845) (lf 102259816349712))) (node (node (node (lf 7231862348606289805445) (lf 837755296490553372) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1499191) (lf 134155384815672) (lf 1499191) (lf 1499191)) (node (lf 15772246187) (lf 882795691481956388) (lf 15772246187) (lf 15772246187)) (lf 3285391)) (node (node (lf 10403094675) (lf 138546787385384) (lf 10403094675) (lf 10403094675)) (node (lf 1630345) (lf 6051162634893771505672) (lf 1630345) (lf 1630345)) (node (lf 16577880247) (lf 882803388063350834) (lf 16577880247) (lf 16577880247)) (lf 89620667432988)) (node (node (lf 3959644179) (lf 14967078975) (lf 3959644179) (lf 3959644179)) (node (lf 12617996332616565440534) (lf 7231862344203410636812) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 909407) (lf 1062977069904658536) (lf 909407) (lf 909407)) (lf 702645106632753168)) (node (node (lf 88255274414891845003001860) (lf 1062972117538930708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597603) (lf 6567806583544469602324) (lf 1597603) (lf 1597603)) (lf 3391789) (lf 702645109988229144))) (node (node (node (lf 22541666230281) (lf 819740901605031964) (lf 22541666230281) (lf 22541666230281)) (node (lf 66524279136297) (lf 1099000917779185732) (lf 66524279136297) (lf 66524279136297)) (node (lf 1958119) (lf 972892979239469092) (lf 1958119) (lf 1958119)) (lf 3219847)) (node (node (lf 3556974613) (lf 6443089964) (lf 3556974613) (lf 3556974613)) (node (lf 58829174300683) (lf 6272631650169745866760) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905775456473) (lf 9003056040948131495986) (lf 136905775456473) (lf 136905775456473)) (lf 10939531304)) (node (node (lf 1279039888305635348) (lf 118756383383560) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1794139) (lf 9002776796880513089548) (lf 1794139) (lf 1794139)) (lf 3227907) (lf 85767141687312)) (node (node (lf 57727112241161) (lf 122610043355172) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638241445) (lf 909808493555810324) (lf 15638241445) (lf 15638241445)) (lf 3522875) (lf 1134990677302902808)))) (node (node (node (node (lf 1204359) (lf 9297978751853001097240) (lf 1204359) (lf 1204359)) (node (lf 1958059) (lf 122610043404330) (lf 1958059) (lf 1958059)) (node (lf 15503777959) (lf 1098997066267262996) (lf 15503777959) (lf 15503777959)) (lf 3539279)) (node (node (lf 13624369291) (lf 119852807585832) (lf 13624369291) (lf 13624369291)) (node (lf 516151) (lf 1062960569982378058) (lf 516151) (lf 516151)) (node (lf 16846315731) (lf 1062940778772758566) (lf 16846315731) (lf 16846315731)) (lf 107214597963792)) (node (node (lf 14429659287) (lf 119854284357684) (lf 14429659287) (lf 14429659287)) (node (lf 15906611397) (lf 909801896486043656) (lf 15906611397) (lf 15906611397)) (node (lf 16846250171) (lf 129757136912440) (lf 16846250171) (lf 16846250171)) (lf 119852807651363)) (node (node (lf 188431) (lf 891789698409218060) (lf 188431) (lf 188431)) (node (lf 778331) (lf 120960775716876) (lf 778331) (lf 778331)) (lf 3490065) (lf 138546786959376))) (node (node (node (lf 4630683653) (lf 9298275989428408090648) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 1099000916571226162) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449960491) (lf 765702100364902436) (lf 7449960491) (lf 7449960491)) (lf 3539297)) (node (node (lf 1171591) (lf 1116992771199516712) (lf 1171591) (lf 1171591)) (node (lf 12027664488512300269574) (lf 134155385634932) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136355885498596) (lf 1062942977796014122) (lf 136355885498596) (lf 136355885498596)) (lf 107212584681496)) (node (node (lf 119307280507029) (lf 1135009369001164858) (lf 119307280507029) (lf 119307280507029)) (node (lf 1089988771729391762) (lf 6272559594774731063308) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980549853) (lf 9003074065242245660740) (lf 16980549853) (lf 16980549853)) (lf 13087014990)) (node (node (lf 6509830161) (lf 1004396185324437524) (lf 6509830161) (lf 6509830161)) (node (lf 1925349) (lf 972867689397911572) (lf 1925349) (lf 1925349)) (lf 3522847) (lf 6443089936))) (node (node (node (lf 4764803079) (lf 85768349777948) (lf 4764803079) (lf 4764803079)) (node (lf 100617327796375) (lf 1004413780731969604) (lf 100617327796375) (lf 100617327796375)) (node (lf 62129722712109) (lf 1062939679261130788) (lf 62129722712109) (lf 62129722712109)) (lf 3457393)) (node (node (lf 14161207443) (lf 100059182432300) (lf 14161207443) (lf 14161207443)) (node (lf 1777861) (lf 8707493781512778776584) (lf 1777861) (lf 1777861)) (node (lf 9150697582724241866934) (lf 1044932977064607794) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135014318951071772)) (node (node (lf 10537361547) (lf 738665112055087112) (lf 10537361547) (lf 10537361547)) (node (lf 119311441748119) (lf 8560027917512914272268) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023663) (lf 1099008066215379052) (lf 2023663) (lf 2023663)) (lf 819738698689216528)) (node (node (lf 125355399856260) (lf 1004393987374891044) (lf 125355399856260) (lf 125355399856260)) (node (lf 7852597349) (lf 8707628896098669903892) (lf 7852597349) (lf 7852597349)) (lf 3391797) (lf 9150287705672744402968))) (node (node (node (lf 10268778629) (lf 85768350056476) (lf 10268778629) (lf 10268778629)) (node (lf 66524279119897) (lf 118760544133190) (lf 66524279119897) (lf 66524279119897)) (node (lf 13577380161132323242088) (lf 1044953871812460580) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3441021)) (node (node (lf 86321931657349) (lf 138546787385388) (lf 86321931657349) (lf 86321931657349)) (node (lf 12175328519691862294538) (lf 972867688592605192) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905708339416) (lf 120959432949816) (lf 136905708339416) (lf 136905708339416)) (lf 136352529055784)) (node (node (lf 86322065875085) (lf 1044909887320743944) (lf 86322065875085) (lf 86322065875085)) (node (lf 121510733439179) (lf 9002812825677532119052) (lf 121510733439179) (lf 121510733439179)) (lf 3293443) (lf 1134992876326060048)) (node (node (lf 57728185999369) (lf 1062972118612672548) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443547845) (lf 1044916484390191124) (lf 16443547845) (lf 16443547845)) (lf 3195205) (lf 981868287690637336)))) (node (node (node (node (lf 1597579) (lf 83569326800920) (lf 1597579) (lf 1597579)) (node (lf 32439284441139) (lf 1099000916034355242) (lf 32439284441139) (lf 32439284441139)) (node (lf 66528037642281) (lf 8707908119275567382548) (lf 66528037642281) (lf 66528037642281)) (lf 3490133)) (node (node (lf 15944059559947) (lf 138546786959400) (lf 15944059559947) (lf 15944059559947)) (node (lf 614467) (lf 122610043732050) (lf 614467) (lf 614467)) (node (lf 8121131123) (lf 8560172046994641551398) (lf 8121131123) (lf 8121131123)) (lf 119859854393360)) (node (node (lf 14429642887) (lf 138546787385396) (lf 14429642887) (lf 14429642887)) (node (lf 12322920488879339945998) (lf 1044909887320424456) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727732084845) (lf 1099008059235991608) (lf 68727732084845) (lf 68727732084845)) (lf 138551552344116)) (node (node (lf 1269911) (lf 118756651819020) (lf 1269911) (lf 1269911)) (node (lf 1827031) (lf 1062970467734618124) (lf 1827031) (lf 1827031)) (lf 3424537) (lf 119852807651344))) (node (node (node (lf 11074084997) (lf 85767141785628) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412501) (lf 122609640030264) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040960235) (lf 990885387516067876) (lf 16040960235) (lf 16040960235)) (lf 3178857)) (node (node (lf 1224996691971784716) (lf 102262098051112) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 14430036103) (lf 134155183489119) (lf 14430036103) (lf 14430036103)) (node (lf 8121147479) (lf 120960775962666) (lf 8121147479) (lf 8121147479)) (lf 107212585173016)) (node (node (lf 972861642219094152) (lf 136347495694414) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5570600981) (lf 7748299120674179547148) (lf 5570600981) (lf 5570600981)) (node (lf 1056887) (lf 1062968273408983122) (lf 1056887) (lf 1056887)) (lf 119859854442586)) (node (node (lf 417827) (lf 882786897200971796) (lf 417827) (lf 417827)) (node (lf 1925351) (lf 9002749779680795328532) (lf 1925351) (lf 1925351)) (lf 3309861) (lf 138546787385360))) (node (node (node (lf 11208302727) (lf 837755296490618908) (lf 11208302727) (lf 11208302727)) (node (lf 135252212596902) (lf 122610043617348) (lf 135252212596902) (lf 135252212596902)) (node (lf 16980484331) (lf 990899681167441956) (lf 16980484331) (lf 16980484331)) (lf 3252619)) (node (node (lf 1220629) (lf 119852807651372) (lf 1220629) (lf 1220629)) (node (lf 14564237449) (lf 666607515399782408) (lf 14564237449) (lf 14564237449)) (node (lf 13872528070710259515496) (lf 8560172053591711318066) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 13086588968)) (node (node (lf 14698111123) (lf 74773166489608) (lf 14698111123) (lf 14698111123)) (node (lf 9076798002144061571222) (lf 8560036924712169029644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658067569) (lf 83569326358544)) (node (node (lf 88859811120682653817520134) (lf 882795693293994020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315693637) (lf 7305712375291212873748) (lf 7315693637) (lf 7315693637)) (lf 3359031) (lf 819738698689347608))) (node (node (node (lf 5033271307) (lf 963856088607408156) (lf 5033271307) (lf 5033271307)) (node (lf 11585104751532957843482) (lf 1044943972181205062) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1657395039200706664) (lf 1062970469345230884) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3359103)) (node (node (lf 83572884127876) (lf 100062001020980) (lf 83572884127876) (lf 83572884127876)) (node (lf 1663173) (lf 9002749773083725561864) (lf 1663173) (lf 1663173)) (node (lf 8389615723) (lf 118760543928376) (lf 8389615723) (lf 8389615723)) (lf 4496719916)) (node (node (lf 10537312397) (lf 1099000913752653832) (lf 10537312397) (lf 10537312397)) (node (lf 138003407855771) (lf 1044912086343680012) (lf 138003407855771) (lf 138003407855771)) (lf 3416479) (lf 5234819088)) (node (node (lf 90068884532266470469812234) (lf 122606687027238) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1892455) (lf 990899680093700116) (lf 1892455) (lf 1892455)) (lf 3162439) (lf 1134990677302935576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 83569326587928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 122610311807014) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040927463) (lf 972892978165727252) (lf 16040927463) (lf 16040927463)) (lf 3162443)) (node (node (lf 9597722763) (lf 1134992876326748188) (lf 9597722763) (lf 9597722763)) (node (lf 16845856939) (lf 945866978798223434) (lf 16845856939) (lf 16845856939)) (node (lf 7718199347) (lf 8707628905994274553894) (lf 7718199347) (lf 7718199347)) (lf 89620398407696)) (node (node (lf 1677910023) (lf 1116994970222805044) (lf 1677910023) (lf 1677910023)) (node (lf 15906463885) (lf 765686707202113544) (lf 15906463885) (lf 15906463885)) (node (lf 16980599027) (lf 120960372588600) (lf 16980599027) (lf 16980599027)) (lf 119859854393388)) (node (node (lf 270363) (lf 1004393985764278284) (lf 270363) (lf 270363)) (node (lf 9224371956382669815962) (lf 990899679556829196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326217) (lf 3490021392))) (node (node (node (lf 1409359877) (lf 981868288093667352) (lf 1409359877) (lf 1409359877)) (node (lf 92487031319405306755432466) (lf 1004418177570586674) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16712016103) (lf 7231871364596804927524) (lf 16712016103) (lf 16712016103)) (lf 3318163)) (node (node (lf 10537246859) (lf 6442876968) (lf 10537246859) (lf 10537246859)) (node (lf 1728707) (lf 1099000918718709842) (lf 1728707) (lf 1728707)) (node (lf 8121131061) (lf 1044956070969933862) (lf 8121131061) (lf 8121131061)) (lf 138551552344080)) (node (node (lf 31337759285257) (lf 1116992771199860790) (lf 31337759285257) (lf 31337759285257)) (node (lf 7718264915) (lf 9002956938666584981512) (lf 7718264915) (lf 7718264915)) (node (lf 1711438235534524524) (lf 1044953873959944260) (lf 1711438235534524524) (lf 1711438235534524524)) (lf 1135014320695902262)) (node (node (lf 1826959) (lf 1044957718492545036) (lf 1826959) (lf 1826959)) (node (lf 1585337444088922144) (lf 6125057704176870785044) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3440925) (lf 100063074762768))) (node (node (node (lf 11074183301) (lf 1134992876326158364) (lf 11074183301) (lf 11074183301)) (node (lf 11363716797751741530132) (lf 129749620613176) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16040943787) (lf 990889785562644516) (lf 16040943787) (lf 16040943787)) (lf 3244397)) (node (node (lf 5570207763) (lf 119853210615848) (lf 5570207763) (lf 5570207763)) (node (lf 13356277897) (lf 1099008059235991647) (lf 13356277897) (lf 13356277897)) (node (lf 16712130775) (lf 8707908131370195288106) (lf 16712130775) (lf 16712130775)) (lf 107212853116956)) (node (node (lf 1946378251) (lf 138546787516512) (lf 1946378251) (lf 1946378251)) (node (lf 186924761907220) (lf 6125057699778824273932) (lf 186924761907220) (lf 186924761907220)) (node (lf 1007711) (lf 9003056058540317540434) (lf 1007711) (lf 1007711)) (lf 138551552344160)) (node (node (lf 1351717) (lf 122610311659540) (lf 1351717) (lf 1351717)) (node (lf 1925315) (lf 990883187419037716) (lf 1925315) (lf 1925315)) (lf 3522857) (lf 702645107706527768))) (node (node (node (lf 1122313) (lf 85769423585308) (lf 1122313) (lf 1122313)) (node (lf 31339772813337) (lf 1062957271447494724) (lf 31339772813337) (lf 31339772813337)) (node (lf 7584211047) (lf 9002902910864219226148) (lf 7584211047) (lf 7584211047)) (lf 3506553)) (node (node (lf 15944596496389) (lf 1116992771199516716) (lf 15944596496389) (lf 15944596496389)) (node (lf 15638143113) (lf 8707529810309797806088) (lf 15638143113) (lf 15638143113)) (node (lf 13872528070710125199416) (lf 1098997068280528946) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 13086867496)) (node (node (lf 1286173) (lf 909801897895477256) (lf 1286173) (lf 1286173)) (node (lf 136903762043033) (lf 972870987395973132) (lf 136903762043033) (lf 136903762043033)) (lf 3162371) (lf 85764859985936)) (node (node (lf 57727112241189) (lf 945846088077295652) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906709733) (lf 9002812830075578630164) (lf 15906709733) (lf 15906709733)) (lf 3391803) (lf 83569326489624)))) (node (node (node (node (lf 1335429) (lf 819738701508034584) (lf 1335429) (lf 1335429)) (node (lf 1351139264859242508) (lf 122606955462698) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 16040911047) (lf 120960775782420) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 11476787339) (lf 102258474057768) (lf 11476787339) (lf 11476787339)) (node (lf 2072733) (lf 120959835824202) (lf 2072733) (lf 2072733)) (node (lf 16443662515) (lf 118758396330022) (lf 16443662515) (lf 16443662515)) (lf 13086556176)) (node (node (lf 10268893331) (lf 138546787237940) (lf 10268893331) (lf 10268893331)) (node (lf 1941725) (lf 9002812823478508863496) (lf 1941725) (lf 1941725)) (node (lf 16846315739) (lf 129756868476984) (lf 16846315739) (lf 16846315739)) (lf 136352529055788)) (node (node (lf 221207) (lf 122604942196748) (lf 221207) (lf 221207)) (node (lf 138553297944732) (lf 972892977628856332) (lf 138553297944732) (lf 138553297944732)) (lf 3326221) (lf 6442811408))) (node (node (node (lf 2483134469) (lf 1134990677303361560) (lf 2483134469) (lf 2483134469)) (node (lf 1089971177395601554) (lf 1062972119552196658) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8255283307) (lf 8707610890496253411364) (lf 8255283307) (lf 8255283307)) (lf 3473761)) (node (node (lf 1140973575) (lf 963870381587218472) (lf 1140973575) (lf 1140973575)) (node (lf 1613957) (lf 127558315868264) (lf 1613957) (lf 1613957)) (node (lf 1135043461982863588) (lf 882798990016839722) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89620398571544)) (node (node (lf 10330428900450345598984) (lf 102262098362426) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 133605361344659) (lf 1098999264485212168) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599021) (lf 1098999268511744068) (lf 16980599021) (lf 16980599021)) (lf 107214866874426)) (node (node (lf 6509830173) (lf 1099000914021089292) (lf 6509830173) (lf 6509830173)) (node (lf 942147) (lf 7231862348601457147924) (lf 942147) (lf 942147)) (lf 3359007) (lf 102262098051088))) (node (node (node (lf 1105927) (lf 85767141818396) (lf 1105927) (lf 1105927)) (node (lf 65424767508519) (lf 891820484734795844) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224444023324234301610) (lf 118758262112292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375473)) (node (node (lf 12013707411) (lf 136347495825448) (lf 12013707411) (lf 12013707411)) (node (lf 15638143175) (lf 6272523563778688778248) (lf 15638143175) (lf 15638143175)) (node (lf 16577781975) (lf 891810587452309554) (lf 16577781975) (lf 16577781975)) (lf 107212853477404)) (node (node (lf 6107127827) (lf 630578720997998600) (lf 6107127827) (lf 6107127827)) (node (lf 12618104422856248672278) (lf 7305649320498383061004) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 115457138689183988937637950) (lf 1099005866923688040) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 83565568262160)) (node (node (lf 88255274414894044026257412) (lf 1098959680724000788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8929278100447367282850) (lf 765693304271880212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162419) (lf 7895909108658213191704))) (node (node (node (lf 9740061023700435124228) (lf 9150404801462079504412) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524279136281) (lf 909835982755938374) (lf 66524279136281) (lf 66524279136281)) (node (lf 62129856946281) (lf 990907377748951076) (lf 62129856946281) (lf 62129856946281)) (lf 3375485)) (node (node (lf 3557007381) (lf 1117012562409111596) (lf 3557007381) (lf 3557007381)) (node (lf 12175328519692063694914) (lf 6567779555349635563528) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905641238745) (lf 9003074055346641010738) (lf 136905641238745) (lf 136905641238745)) (lf 13087014952)) (node (node (lf 1279039888305635340) (lf 122610043125768) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12765570287405265141786) (lf 801717703244398604) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3252619) (lf 85768349646864)) (node (node (lf 31338833158153) (lf 120957285687332) (lf 31338833158153) (lf 31338833158153)) (node (lf 16443613413) (lf 945837291111645204) (lf 16443613413) (lf 16443613413)) (lf 3350935) (lf 83566373732376)))) (node (node (node (node (lf 1335431) (lf 837753098809589784) (lf 1335431) (lf 1335431)) (node (lf 1368207) (lf 122610311839786) (lf 1368207) (lf 1368207)) (node (lf 1908841) (lf 1044956069761974292) (lf 1908841) (lf 1908841)) (lf 3195219)) (node (node (lf 13624500363) (lf 6442811432) (lf 13624500363) (lf 13624500363)) (node (lf 1597507) (lf 1062972121162809418) (lf 1597507) (lf 1597507)) (node (lf 16846315699) (lf 1098969576328593446) (lf 16846315699) (lf 16846315699)) (lf 107214866432016)) (node (node (lf 12282159251) (lf 1135026961187029044) (lf 12282159251) (lf 12282159251)) (node (lf 14832672909) (lf 945830694041878536) (lf 14832672909) (lf 14832672909)) (node (lf 16846119099) (lf 134155183489080) (lf 16846119099) (lf 16846119099)) (lf 10939531316)) (node (node (lf 778263) (lf 1004411577950584844) (lf 778263) (lf 778263)) (node (lf 778327) (lf 1044953870201847820) (lf 778327) (lf 778327)) (lf 3522833) (lf 100059182432272))) (node (node (node (lf 4630814725) (lf 85764860084252) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 107758515421240) (lf 64325255864371) (lf 64325255864371)) (node (lf 8255266891) (lf 7231889378995314442276) (lf 8255266891) (lf 8255266891)) (lf 3162467)) (node (node (lf 10035172900632860393480) (lf 1135007169977434152) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12027736546106338197510) (lf 127558113624159) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554908754148) (lf 1098971775351849002) (lf 138554908754148) (lf 138554908754148)) (lf 878304192119652376)) (node (node (lf 119307280507017) (lf 117654187327566) (lf 119307280507017) (lf 119307280507017)) (node (lf 1089990970752647314) (lf 6567707499954620760076) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980484317) (lf 1098999268645961798) (lf 16980484317) (lf 16980484317)) (lf 13087146062)) (node (node (lf 303139) (lf 1004400583371014164) (lf 303139) (lf 303139)) (node (lf 1990885) (lf 990882087907393556) (lf 1990885) (lf 1990885)) (lf 3178789) (lf 1135024762163740688))) (node (node (node (lf 4765048839) (lf 85769423519772) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418983) (lf 945863680263340100) (lf 135801968418983) (lf 135801968418983)) (node (lf 68727060930605) (lf 1098968476816965668) (lf 68727060930605) (lf 68727060930605)) (lf 3482023)) (node (node (lf 12013756563) (lf 102258474123308) (lf 12013756563) (lf 12013756563)) (node (lf 1908933) (lf 6051198663690790535176) (lf 1908933) (lf 1908933)) (node (lf 2039929) (lf 1062947375842525234) (lf 2039929) (lf 2039929)) (lf 2953117731)) (node (node (lf 12550643867) (lf 1004392885984198664) (lf 12550643867) (lf 12550643867)) (node (lf 135804250415255) (lf 9002749775282748817420) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023647) (lf 9003074085033454960744) (lf 2023647) (lf 2023647)) (lf 837753097467133968)) (node (node (lf 125355399856260) (lf 1004400584444756004) (lf 125355399856260) (lf 125355399856260)) (node (lf 7047258181) (lf 9002776801278559600660) (lf 7047258181) (lf 7047258181)) (lf 3424565) (lf 9297861658262689251352))) (node (node (node (lf 83572078723204) (lf 85769423798300) (lf 83572078723204) (lf 83572078723204)) (node (lf 66524279021593) (lf 122610043633734) (lf 66524279021593) (lf 66524279021593)) (node (lf 1657386792662171752) (lf 1062968270321975332) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3473789)) (node (node (lf 702645114753925252) (lf 136347495825452) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 15772377291) (lf 990882087102087176) (lf 15772377291) (lf 15772377291)) (node (lf 136905574121688) (lf 1044942872669356088) (lf 136905574121688) (lf 136905574121688)) (lf 138549404860456)) (node (node (lf 10537361557) (lf 1062924286098661384) (lf 10537361557) (lf 10537361557)) (node (lf 121510733439131) (lf 882782497342423052) (lf 121510733439131) (lf 121510733439131)) (lf 3318163) (lf 2953117712)) (node (node (lf 10920940896786378440740) (lf 1098968476817285156) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 16443547813) (lf 1062930883168108564) (lf 16443547813) (lf 16443547813)) (lf 3227973) (lf 83569326522392)))) (node (node (node (node (lf 1597587) (lf 1134990677303214104) (lf 1597587) (lf 1597587)) (node (lf 30240126951443) (lf 122607492333618) (lf 30240126951443) (lf 30240126951443)) (node (lf 13282160193960349040680) (lf 9003056024455457079316) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3424599)) (node (node (lf 15944059559941) (lf 100059182432296) (lf 15944059559941) (lf 15944059559941)) (node (lf 680003) (lf 122610312167506) (lf 680003) (lf 680003)) (node (lf 68727329415221) (lf 9002893904764476096550) (lf 68727329415221) (lf 68727329415221)) (lf 10939531280)) (node (node (lf 14429905047) (lf 136347495825460) (lf 14429905047) (lf 14429905047)) (node (lf 12322920488879339913230) (lf 1062924286098341896) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 14020102025499227619436) (lf 972892981386952772) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 878304194132918326)) (node (node (lf 1269903) (lf 122610043158540) (lf 1269903) (lf 1269903)) (node (lf 193522637217886) (lf 1098999264753647628) (lf 193522637217886) (lf 193522637217886)) (lf 3473689) (lf 6442876944))) (node (node (node (lf 13221568645) (lf 963856087935942684) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 14967046200) (lf 31339638464533) (lf 31339638464533)) (node (lf 16846266603) (lf 8560054952304818077732) (lf 16846266603) (lf 16846266603)) (lf 3211625)) (node (node (lf 1224996691971784712) (lf 6443089960) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1035945575395639430) (lf 134155385667700) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147447) (lf 1062968270724628522) (lf 8121147447) (lf 8121147447)) (lf 1135014318682636312)) (node (node (lf 118757524684948) (lf 138546787385422) (lf 118757524684948) (lf 118757524684948)) (node (lf 7852417045) (lf 972858892767887372) (lf 7852417045) (lf 7852417045)) (node (lf 1056879) (lf 1098997070428012626) (lf 1056879) (lf 1056879)) (lf 119859854573658)) (node (node (lf 1351843) (lf 1004410478975811604) (lf 1351843) (lf 1351843)) (node (lf 1990887) (lf 6567788569145960087572) (lf 1990887) (lf 1990887)) (lf 3326245) (lf 136347495825424))) (node (node (node (lf 13355786375) (lf 85767141883932) (lf 13355786375) (lf 13355786375)) (node (lf 135252212596886) (lf 120959433171012) (lf 135252212596886) (lf 135252212596886)) (node (lf 16980484325) (lf 8560172045895129923620) (lf 16980484325) (lf 16980484325)) (lf 3408249)) (node (node (lf 15944596496403) (lf 6442876972) (lf 15944596496403) (lf 15944596496403)) (node (lf 15637979273) (lf 7231790284410349322248) (lf 15637979273) (lf 15637979273)) (node (lf 113643749955258445950943288) (lf 9002893911361545863218) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 10939170856)) (node (node (lf 12550627467) (lf 122604673761288) (lf 12550627467) (lf 12550627467)) (node (lf 9076798002144061472918) (lf 8707610877302113878028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658067553) (lf 83570400100368)) (node (node (lf 12282290311) (lf 1004410480049553444) (lf 12282290311) (lf 12282290311)) (node (lf 7315693605) (lf 972875385979420692) (lf 7315693605) (lf 7315693605)) (lf 3424567) (lf 837753097467265048))) (node (node (node (lf 5033287691) (lf 85769423945756) (lf 5033287691) (lf 5033287691)) (node (lf 12550824107) (lf 1062958370959122502) (lf 12550824107) (lf 12550824107)) (node (lf 1990771) (lf 1098999266364260388) (lf 1990771) (lf 1990771)) (lf 3383707)) (node (node (lf 85771907383428) (lf 100063074762804) (lf 85771907383428) (lf 85771907383428)) (node (lf 1810635) (lf 747672308692598792) (lf 1810635) (lf 1810635)) (node (lf 8389615707) (lf 1098987168514752568) (lf 8389615707) (lf 8389615707)) (lf 13086654508)) (node (node (lf 121506572181645) (lf 666609717040283660) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224371956933029675210) (lf 1062926485121597452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178761) (lf 6442778640)) (node (node (lf 12550758539) (lf 1004410480183771174) (lf 12550758539) (lf 12550758539)) (node (lf 7986815079) (lf 8560172037099036901396) (lf 7986815079) (lf 7986815079)) (lf 3211591) (lf 819738698689445912))))) (node (node (node (node (node (lf 1106053) (lf 83570400329752) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 1062972118746890278) (lf 59926403964965) (lf 59926403964965)) (node (lf 16577798375) (lf 990907376675209236) (lf 16577798375) (lf 16577798375)) (lf 3195211)) (node (node (lf 10403029131) (lf 9298275991627431346204) (lf 10403029131) (lf 10403029131)) (node (lf 1126002723126591642) (lf 1004418179181199434) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577896691) (lf 8560090982201348735014) (lf 16577896691) (lf 16577896691)) (lf 107212584452112)) (node (node (lf 3691192343) (lf 1135009369000722484) (lf 3691192343) (lf 3691192343)) (node (lf 1810629) (lf 972870987127537672) (lf 1810629) (lf 1810629)) (node (lf 16980599019) (lf 1098993765584617528) (lf 16980599019) (lf 16980599019)) (lf 10939531308)) (node (node (lf 270359) (lf 1004396184787566604) (lf 270359) (lf 270359)) (node (lf 16980353243) (lf 8707745985290935238668) (lf 16980353243) (lf 16980353243)) (lf 3178765) (lf 100059182366736))) (node (node (node (lf 2483101701) (lf 981868289167409176) (lf 2483101701) (lf 2483101701)) (node (lf 92487031319406406267060242) (lf 122610043469874) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16712016101) (lf 972868789983297572) (lf 16712016101) (lf 16712016101)) (lf 3375457)) (node (node (lf 10537246853) (lf 7516618792) (lf 10537246853) (lf 10537246853)) (node (lf 1613893) (lf 14765719647) (lf 1613893) (lf 1613893)) (node (lf 8389566517) (lf 8707908129171172032550) (lf 8389566517) (lf 8389566517)) (lf 878287699444989976)) (node (node (lf 10330320810210796666888) (lf 1116992771199991862) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 6107586579) (lf 1044953869933412360) (lf 6107586579) (lf 6107586579)) (node (lf 139105067245805) (lf 1062968272469459012) (lf 139105067245805) (lf 139105067245805)) (lf 107214866595898)) (node (node (lf 122056126677134) (lf 1062926485121916940) (lf 122056126677134) (lf 122056126677134)) (node (lf 843877) (lf 6272631656766815633428) (lf 843877) (lf 843877)) (lf 3473693) (lf 1116992771199516688))) (node (node (node (lf 13221666949) (lf 85765396987932) (lf 13221666949) (lf 13221666949)) (node (lf 11363716796102272647188) (lf 129757338239032) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16846250187) (lf 8707664933691781955620) (lf 16846250187) (lf 16846250187)) (lf 3309933)) (node (node (lf 5570453523) (lf 7516979240) (lf 5570453523) (lf 5570453523)) (node (lf 1777863) (lf 1099008066416705644) (lf 1777863) (lf 1777863)) (node (lf 16712130743) (lf 9003056036550084984874) (lf 16712130743) (lf 16712130743)) (lf 878301993364799516)) (node (node (lf 3959660571) (lf 1135043453861691488) (lf 3959660571) (lf 3959660571)) (node (lf 1761367) (lf 6567779557548658819084) (lf 1761367) (lf 1761367)) (node (lf 974959) (lf 129757137797228) (lf 974959) (lf 974959)) (lf 138551552344176)) (node (node (lf 29140078370853) (lf 1044916484390510612) (lf 29140078370853) (lf 29140078370853)) (node (lf 1925283) (lf 8560036929110215540756) (lf 1925283) (lf 1925283)) (lf 3162411) (lf 702645108243398680))) (node (node (node (lf 22541129293831) (lf 1116978477548339228) (lf 22541129293831) (lf 22541129293831)) (node (lf 66524279136309) (lf 1062972120760156228) (lf 66524279136309) (lf 66524279136309)) (node (lf 7584211023) (lf 972888581192892452) (lf 7584211023) (lf 7584211023)) (lf 3539321)) (node (node (lf 29139004497941) (lf 1135007169977434156) (lf 29139004497941) (lf 29139004497941)) (node (lf 1044953874094915720) (lf 9002677715489687502856) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 136905775554793) (lf 1098999267303784498) (lf 136905775554793) (lf 136905775554793)) (lf 117660831105064)) (node (node (lf 10477894764999764770828) (lf 1004413776705437704) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16711884953) (lf 990885385905455116) (lf 16711884953) (lf 16711884953)) (lf 3187075) (lf 85765396856848)) (node (node (lf 31338833174537) (lf 1004418176631062564) (lf 31338833174537) (lf 31338833174537)) (node (lf 16443580645) (lf 882786895388934164) (lf 16443580645) (lf 16443580645)) (lf 3440955) (lf 83570400231448)))) (node (node (node (node (lf 1597573) (lf 819738702581776408) (lf 1597573) (lf 1597573)) (node (lf 1400999) (lf 1004410480452206634) (lf 1400999) (lf 1400999)) (node (lf 16040911015) (lf 1044953870738718740) (lf 16040911015) (lf 16040911015)) (lf 3408207)) (node (node (lf 13624270987) (lf 5234851880) (lf 13624270987) (lf 13624270987)) (node (lf 16912957596) (lf 122610312101962) (lf 16912957596) (lf 16912957596)) (node (lf 16577880275) (lf 120957419585574) (lf 16577880275) (lf 16577880275)) (lf 13086588944)) (node (node (lf 10268893319) (lf 981902372551442484) (lf 10268893319) (lf 10268893319)) (node (lf 1810573) (lf 882780298319167496) (lf 1810573) (lf 1810573)) (node (lf 16846315707) (lf 134154915053624) (lf 16846315707) (lf 16846315707)) (lf 138551552344108)) (node (node (lf 221199) (lf 882782499154460684) (lf 221199) (lf 221199)) (node (lf 1826911) (lf 990907376138338316) (lf 1826911) (lf 1826911)) (lf 3408145) (lf 7516553232))) (node (node (node (lf 4630618117) (lf 1116976278525575192) (lf 4630618117) (lf 4630618117)) (node (lf 1089973376418857106) (lf 1098976173398417458) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7315742795) (lf 9002758795676143108132) (lf 7315742795) (lf 7315742795)) (lf 3490145)) (node (node (lf 5301739535) (lf 100062001020968) (lf 5301739535) (lf 5301739535)) (node (lf 1630279) (lf 129756868477023) (lf 1630279) (lf 1630279)) (node (lf 1135043461982863588) (lf 118758664765482) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 83567380365336)) (node (node (lf 10330428900450345582600) (lf 1116994970223116346) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1089990970954113218) (lf 8707908112678497615880) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599005) (lf 8707908145663846449220) (lf 16980599005) (lf 16980599005)) (lf 1135014320964337722)) (node (node (lf 2214797329) (lf 1004392886789505044) (lf 2214797329) (lf 2214797329)) (node (lf 106994141370981130044981282) (lf 7305649324896429572116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695) (lf 1116994970222805008))) (node (node (node (lf 1006706695) (lf 963856087935975452) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 1004411581708681284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1941613) (lf 120957285367844) (lf 1941613) (lf 1941613)) (lf 3408241)) (node (node (lf 14161191059) (lf 138546787516456) (lf 14161191059) (lf 14161191059)) (node (lf 14564253833) (lf 630578718380752904) (lf 14564253833) (lf 14564253833)) (node (lf 16577781943) (lf 118759201636402) (lf 16577781943) (lf 16577781943)) (lf 107212853608476)) (node (node (lf 6107389979) (lf 1004379691844468744) (lf 6107389979) (lf 6107389979)) (node (lf 119311441748167) (lf 972867688861040652) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 1099008065946943596) (lf 2056439) (lf 2056439)) (lf 83565836697616)) (node (node (lf 11074289796) (lf 1098959680724262932) (lf 11074289796) (lf 11074289796)) (node (lf 1876069) (lf 972870987932844052) (lf 1876069) (lf 1876069)) (lf 3277107) (lf 702645111196188696))) (node (node (node (lf 9740061028098481635332) (lf 837755297832845340) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 31339638497305) (lf 1004413780866187334) (lf 31339638497305) (lf 31339638497305)) (node (lf 70926084186217) (lf 9002956954059747770404) (lf 70926084186217) (lf 70926084186217)) (lf 3391869)) (node (node (lf 83417800140907063963435012) (lf 7516979244) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12175256455500754599946) (lf 738665109437841416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905708437736) (lf 945863679390810168) (lf 136905708437736) (lf 136905708437736)) (lf 10939662376)) (node (node (lf 1279038238836817932) (lf 120955406639112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12765696389844703002650) (lf 990889783952031756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260675) (lf 85769423388688)) (node (node (lf 57728185999397) (lf 122610311790628) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906676933) (lf 118757188370452) (lf 15906676933) (lf 15906676933)) (lf 3547567) (lf 819738698689380376)))) (node (node (node (node (lf 1597575) (lf 837753100017549336) (lf 1597575) (lf 1597575)) (node (lf 1958055) (lf 1062972119015325738) (lf 1958055) (lf 1958055)) (node (lf 62129454243881) (lf 1062970468271489044) (lf 62129454243881) (lf 62129454243881)) (lf 3391829)) (node (node (lf 7453250302387237781643) (lf 7516553256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 565315) (lf 1098989367538212938) (lf 565315) (lf 565315)) (node (lf 16309182643) (lf 7748515307749944885286) (lf 16309182643) (lf 16309182643)) (lf 13086867472)) (node (node (lf 14429642899) (lf 7516979252) (lf 14429642899) (lf 14429642899)) (node (lf 1062970471896088716) (lf 118756383064072) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9298289549712696230074) (lf 1062977062656868408) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 13087014964)) (node (node (lf 778255) (lf 909804096918732812) (lf 778255) (lf 778255)) (node (lf 778319) (lf 1062968268711362572) (lf 778319) (lf 778319)) (lf 3277077) (lf 102258474123280))) (node (node (node (lf 9463472261) (lf 85765396955164) (lf 9463472261) (lf 9463472261)) (node (lf 29140480991253) (lf 122608700391480) (lf 29140480991253) (lf 29140480991253)) (node (lf 8255266859) (lf 7305676355290286866468) (lf 8255266859) (lf 8255266859)) (lf 3260771)) (node (node (lf 10035172900632860393480) (lf 981886979388424232) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12027736550504384708614) (lf 127558315901032) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 138555110105316) (lf 8707746001783609655338) (lf 138555110105316) (lf 138555110105316)) (lf 107212584894488)) (node (node (lf 119307280490633) (lf 119853210615886) (lf 119307280490633) (lf 119307280490633)) (node (lf 8929206034056095482002) (lf 666609714423037964) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1139548161054703836) (lf 1098997069891141706) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 138551552344142)) (node (node (lf 319523) (lf 81368088772628) (lf 319523) (lf 319523)) (node (lf 1876163) (lf 8560027921910960783380) (lf 1876163) (lf 1876163)) (lf 3195173) (lf 7516979216))) (node (node (node (lf 9597689991) (lf 1116978477548273692) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418967) (lf 1004418178778546244) (lf 135801968418967) (lf 135801968418967)) (node (lf 13429734148749317144620) (lf 7748515306650433257508) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506545)) (node (node (lf 14161240211) (lf 5234917420) (lf 14161240211) (lf 14161240211)) (node (lf 1613961) (lf 6124985639985762959368) (lf 1613961) (lf 1613961)) (node (lf 66528440295481) (lf 1098976173398360114) (lf 66528440295481) (lf 66528440295481)) (lf 10939105320)) (node (node (lf 14698127515) (lf 1004393985495842824) (lf 14698127515) (lf 14698127515)) (node (lf 9076798002144061571270) (lf 6272640659568023879692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 137455464202462) (lf 963853888912556048)) (node (node (lf 1368103) (lf 90166329278500) (lf 1368103) (lf 1368103)) (node (lf 7047258149) (lf 801722101290909716) (lf 7047258149) (lf 7047258149)) (lf 3506485) (lf 83565836828696))) (node (node (node (lf 1138699) (lf 1116978477548552220) (lf 1138699) (lf 1138699)) (node (lf 1531963) (lf 120959567388742) (lf 1531963) (lf 1531963)) (node (lf 1657395039200723052) (lf 1098997067341004836) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3506557)) (node (node (lf 702645114753925252) (lf 138546787516460) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 14698504331) (lf 8560027915313891016712) (lf 14698504331) (lf 14698504331)) (node (lf 2056315) (lf 1062957271447273528) (lf 2056315) (lf 2056315)) (lf 138551552344104)) (node (node (lf 10537361549) (lf 1062972116733624328) (lf 10537361549) (lf 10537361549)) (node (lf 138003407855819) (lf 118756651499532) (lf 138003407855819) (lf 138003407855819)) (lf 3326211) (lf 3489988624)) (node (node (lf 1400875) (lf 1099000915631702052) (lf 1400875) (lf 1400875)) (node (lf 15369543845) (lf 1098959680723943444) (lf 15369543845) (lf 15369543845)) (lf 3293509) (lf 83570400264216)))) (node (node (node (node (lf 7158066364012550996100) (lf 963853889584152600) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 63225610018867) (lf 1004410480989077554) (lf 63225610018867) (lf 63225610018867)) (node (lf 13282196222757368004648) (lf 9003074038853966594068) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490135)) (node (node (lf 24740957921293) (lf 102258474123304) (lf 24740957921293) (lf 24740957921293)) (node (lf 1614019) (lf 1044957723190165586) (lf 1614019) (lf 1614019)) (node (lf 8389599349) (lf 8560235097389424853030) (lf 8389599349) (lf 8389599349)) (lf 13087014928)) (node (node (lf 7896026202252887867526) (lf 138546787516468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728595) (lf 1098953083654176776) (lf 1728595) (lf 1728595)) (node (lf 14020102025499227619436) (lf 990907379896434756) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 107214598160438)) (node (node (lf 1826971) (lf 120955675074572) (lf 1826971) (lf 1826971)) (node (lf 193520556818464) (lf 8707908114877520871436) (lf 193520556818464) (lf 193520556818464)) (lf 3490073) (lf 7516618768))) (node (node (node (lf 10000375941) (lf 85768349745180) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 14764728376) (lf 64325255864357) (lf 64325255864357)) (node (lf 15906726091) (lf 9002776810074652622884) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 1224996691971768328) (lf 117654187327528) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1630405) (lf 1062977062656868447) (lf 1630405) (lf 1630405)) (node (lf 7986667575) (lf 1098997067743658026) (lf 7986667575) (lf 7986667575)) (lf 89620666974236)) (node (node (lf 118757524684936) (lf 117655261151318) (lf 118757524684936) (lf 118757524684936)) (node (lf 7852302357) (lf 990873291277369356) (lf 7852302357) (lf 7852302357)) (node (lf 1056863) (lf 1044956073922723922) (lf 1056863) (lf 1056863)) (lf 10939662432)) (node (node (lf 1368227) (lf 1004411578487455764) (lf 1368227) (lf 1368227)) (node (lf 1892547) (lf 747678905762365460) (lf 1892547) (lf 1892547)) (lf 3162407) (lf 138546787516432))) (node (node (node (lf 11208351879) (lf 963856087936040988) (lf 11208351879) (lf 11208351879)) (node (lf 135252212498582) (lf 122610312052804) (lf 135252212498582) (lf 135252212498582)) (node (lf 138554371817700) (lf 8707745998485074772004) (lf 138554371817700) (lf 138554371817700)) (lf 3424633)) (node (node (lf 1677893651) (lf 7516618796) (lf 1677893651) (lf 1677893651)) (node (lf 1908953) (lf 7748299118475156291592) (lf 1908953) (lf 1908953)) (node (lf 13872528070710259515448) (lf 9002902918560800620594) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13086654504)) (node (node (lf 14698111115) (lf 882780300131205128) (lf 14698111115) (lf 14698111115)) (node (lf 9076798001593970114710) (lf 765688906225369100) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658034801) (lf 1116976278524854288)) (node (node (lf 1035927981061849222) (lf 1004411579561197604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852564549) (lf 990889784488902676) (lf 7852564549) (lf 7852564549)) (lf 3506487) (lf 83568118530072))) (node (node (node (lf 2885902347) (lf 1116978477548699676) (lf 2885902347) (lf 2885902347)) (node (lf 12550824091) (lf 1062972120894373958) (lf 12550824091) (lf 12550824091)) (node (lf 7852679251) (lf 8707908128071660404772) (lf 7852679251) (lf 7852679251)) (lf 3408255)) (node (node (lf 85772108734596) (lf 1135007169977434164) (lf 85772108734596) (lf 85772108734596)) (node (lf 1941707) (lf 972868788104249352) (lf 1941707) (lf 1941707)) (node (lf 8389615675) (lf 118760812396600) (lf 8389615675) (lf 8389615675)) (lf 107214597963820)) (node (node (lf 14832345237) (lf 1004384090159480844) (lf 14832345237) (lf 14832345237)) (node (lf 8191345281055680184474) (lf 1098955282677432332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3211529) (lf 7516520464)) (node (node (lf 15772115115) (lf 1004411579695415334) (lf 15772115115) (lf 15772115115)) (node (lf 7047274567) (lf 9002893894868871446548) (lf 7047274567) (lf 7047274567)) (lf 3227975) (lf 83568118628376))))))
set_option maxRecDepth 524288 in
private def p21644 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee41db8a3d040e364c0e48da9195e323414181e304222c5c01b8da7034e358403a4575809a342c2dd85750bee0fa467883eb052e313401a8da48b9f013468583e919e20fac1f383e51a1a368c5bb8c4d1a1e090c11c8bef199e171e06685bf807e05ec07e456d809a342c1f48cf107d6313401a81b507ce343c1f28d0d079e0ee41d98d590396081c6c985fa8acf048403742ab885e1162026c2ab00990726103820f195d01360268b170ace31340f881b51b16173c68783cf07720ed467885bf0ada072c121823917de333c066822f045a09f408e8caf03922ddc01f817b0b8d15b60268b1719e2362c2b68cff05360f3c2dd85750bee0aa22e3c13f01ed16fe67885cf1a1e0edc1da833f06722fbc6818db90665159e0268b1707ee33c46c5856d19fe0a6c1e782a90be2159c2e385bf1b1e32346cac1b7080207ac02881d89b23018c1734d8f87e2343421783b9039e002c020820f1b3e2ddc657807b1b3607e26c5c029004e36b4678456d8ada0bec67846058c8a16e22b6c5cf1a1e0cfc19c8bef1a12340c0678d8a875707c46ac404d809a0b5c678404d9a12173c687804d00320eac6c58cfe875b35e42f843ab809a173c687856d08fe340c1d683ab00ee00641e783b7076a36442f885670c0a0bcc1b583349b170edc1da83391b3115b66df8d0d07de33c414b83f1189a06d40268077003200442e78d0f079e0edc1d88a3d1b2217c42b386050c6a15b45bb808b011233fc6578439075e0bcc200836b191a0ffc67d82bd07720edc1da83b103be0cd4325456d879e173c687804d07de33c46c885f70aea16ec2fa856d0b120fc462681b51b6e00641dc83b51b1633fc6c78caf1b2a072c11c8d9d199d363e2f885670b8e0fc462681b500ee081421c81f89b1706d403b8019001228f404a8093011e32bc10280a31b1605946c78bee9b7f01342e78d0f079e36fc62683f719e20a5c6c885f10ace18d46e08cff012a32bc0dc8431075e0ffc1658cfa9b230a5c154802f16ee021c6c84dc1885e01346df8c4d07ee33c414b8019079e18d41658cfb07fe0ebc6cfc1b90376367c6574dbf889e173c20a81c505ae0fe26dec6430cd218d2026c04d19e20c1c6844da987720ecc1038da89b7706d4016820b039936e62e78db91a1d01362e78d0f009a00e46de404d809a173c68783b9076e36ec00f4dbd867e2fba6ddc33f17de36e619c80cf1a0536a61018cae809b0ee400381cf009a31340168da916ed36de1f883ef189a00d46784db5815205cc0d34da780b2015c14181a6809b01346d38c4d000e0ee40e74d9f9b3e333a6d9c2a908b236c62fa86458cb619126d4c05900ae001c51e80a902ee069a6d3c05b191a06dc02c80570026173c68783cf07720ed451e81e5039608e4667822f04fe069a2fdc2391b5232ba026c05d19f6013400985fb19e2369c6d6c3f7189917ee2da85670bf60ffc14c85cf1a1e0edc1da82b7068e0ce41998d029b4f017467d83ff00b632342da85670b7e01340db81e503b1173e6d385cf07ea31341f98cf1006a06d41f68d0d079e0ee41db8a3d1b5a07346ac81e503e2323458b805b1b2a32bc10a8db117de08dc6678db3003e036419d8d029b6710c414b83cf07720ed40058037045e2ddc13b807903f60aa46cbcd970b8d36c61dc83b7007236be064801e9b5b173c1fa8c4d07e633c401a81b507da34341e783b90766082c1038b77195e080c107827d191a333c0f281cb046e2fbc6d5c03f02f602a26d4c20304fa333a6cac1e51b29173e1fa8c4d07e633c401a8297079e0aa41fa8c4d07da34346c9807707e633c401a81b5079e17c42fb85670aea171c2dd8d5903ca323410785cf195d369e2dd85750bee0fd462683f319e200d414b8da5879e0aa26d1cc4d0416113c0168d0f036a0f3c1dc83b5054e0fe46d28da31b1607346678bef019a08bc13b827d195e01e421881fb0b8e159c32184a708b1369614b83b7076a16d42b38605067e0ce45f78d091a06033c19a836b06e633fc03d842f05e5368e0dd83cf07d60f9c6268d0f041608e40e64da189a2047412e4d9f87720ed46cec27d045d366e10482051a1a0fc46264d999a060dcc19a4d978cd217c26cac20f1919364e103820b195e02245bb41c9805e06e410283e30391364614b833f17de00640048a3d055200bc0148d0916ee2c5c0be80851b1f03dc6c6c131034d362e1f082430399192e268811d06b5165e32585969b13139c2ab4d87821212ec09684e31b0b167c31886649b0714241c040ff87d6074207cc0ff001603e26c0c089015113ae27585569abb03d4064c0cb0192069a2e1c1c31ab915e62bc85c29aff1704300c6250c0135f633e864c9af719a43024d798ace17ea6bbc5fb0cd218ea6bac6690b8d18f600c80fc8b9f10c40fc45698ad218f22b8c5710b9d17f62b485fc804300846b74d7387d607526b8c4590c0a19a4321457b8af6168c0b34d6f837a073a6b6c0cd01f935ae2af84de9ad319a42df41d5837a07526b3c401083d359606780fc9ac702fc2c8c62d023719542c84119822e046c00f41158232045400f4d61821e043400f4d5f80c6077a25bc0cd045902d604f80b4896312dc1da84b09abb0334246822c9ab7044409f4d59836a07226abc03f01f92b266ab8ac90046009c5984ac99aae2b540168ac89aaf009401580311595) (ReplayFast.packedGroup 6 0x38d671384789c67051c0b64e3182da368c1d24e2f8aca17c2716c193024d38ae190836e9c53119c23c4e27874a386631786569c1f102c6f64df382da02fc6e2c11b0b4d370632785229b73068409f4db5874a148c6d9c6370c51369e31783a49ae70aa42fb85ae80b301146b9405780ae01640d34da58ae616ba6cec3e50851358e6b18e248333066431a4659817611dc2cac5950cb11a0601b80a9002201d233fc0af017919f601d8d6e8c6715741d245eb8bd618ca33dc0d9092e08ba338c1ab1b3919be01f8db48cd30a5c6d94661837e386209dc1bf0275196e0df8df28cab06b46d2436d87260db21d0c5610741194e1c98e0e8c6306fc6e246258416370230dc2971b4d17ee21c8db886e30e4c1b845ef836a17ea0fdc1b903f507e60dc81f885630a6415842b785320ada128c29304a1076e0db81da83b306dc0ec42f185360bc20e5c1b5039507360da81cc844f06ec113422583760892154c29705510ace14c82b2856b0a6415a432b853a0caa18dc3970635168e2f785a28bd717bc2f545e18bde17822ecc5ef0bb117162f785c48b2b17bc2ca41998c6206622f6c6310c3516a631885a88b2718c42c9459f8c62167a002c5ed000916f62f685bc8b1b17b42c645858bda16122b9c6250ae5162e312858a8c73195432946118caa184230cc6610c31175633085d48c3b198430e46378ce219ba311c6710c45185e33886168bcb19c42f245d38ce2174a2e5c6710b9516ce33e85b28aef19f42bb46218cfa1882306c67d0c19178e33e85e28bb719f42ed46098cb618222c4c65b0b1116c633485b08acb19a42b2454d8cfe153231ac6810a9916ce33d854c875f18dc1d745b18c6a0eba2d7c639075d06662d881988b5b16bc0cc45a38b6606622bbc5ad033100162bb80048ae715cc002456f8ade00122b5c56b000915962b28004874706b41c883a30c5219c42d1814702d619bc27f85210c4e19f42f1823b04f30a4413c427b852209ea1b7c39306dd0d261ca8348869b0e541a6434b872a0d2a18ec39706390bbe14d82ee85e70a6c17942ed85360bb21cec39107390e7e1c8839e9b070e646c14ded837e37b2700c1c11c0137de1528df6808306f40204e258366370a6d6c4971b5936ee1ee8dba9b270a446c940ff837a03fa2e7c2990b9d388e0228d6e83a306f40e8437d87320df217cc2a305f112de0e184b6865f0a9419741df837e077a101c1c1040508a60e18228845b070c1164337854a0cda198c2a506610d7e1cd835e86bb0e6c1ae435b87360d6a115c1c3045508be0e1822e857b0a8415e4335854a0cd21abc39b06ad0d661cd8358870b0e641c2438187320e021bfc39906fd0e0e1cc838280c70a8403142b986c60ae26fec3f11b3537ae1528dea9bbf07046ef43cb879637f2710c3f503a5192e1cd864a9b17070c6c54e1f82fe03e270ec1291c3718ac2cdc6610b3502d60d5809f016a063c0b34e199abe077c20582e6994305d40d3413b8226328409d461f8c62187a2eec6610bb9327602f81a697832f0464e4e178822102c2774d9180b63642031c06308260af2059c0b30162007a68ec00f076e075264bc4c7180b044412e4bc397860cf419c8bf89787301419f8d1c86670a941994bc197822f0c19f8c9697830cf419c8bc08573044c15c4e15828e05aa68fc33d1a3d348619f833d1a41384e2b08e119c1206b4319816b0b5717bc2d54e0f829e140c190836e9b3b027c6ce81689bcb379462d43a587220e92706c11104b1382e315865f8cc2197a704c391035a0e82703c40b08510fde1f881d480930fdc0244d2d983234b419d8d429c0b153c29b4333892e0cca15cc39b099a0ae41ae4ca18736357c6f684cd06b932765e48ca106763272701c9d1154a0cec535433381b20cca1b6c14906420db2700c2a308960f326ffc03f1b0137f61df801703bd37ee0cd81389bf3068c09c4df7819e0cd26fac00f002e01d26f9cde91bd937c600980749bdf0e6c1b44ded80b6077a6f5c39907360cba6f4c411081e155a111c1bb0445379e15280cf066537965da833b18d9378e15283329bc30ffc029841f00de18fc2c1c6250b05377e2258095040537762ac84a10a41376e1ea841e9bb311ac23483cc9baf06e403c81fa9bab0af41734dd38f72027c43f45879aea161a6e8c54f09e5373e2ad85208bef18942fb4dcd833604fa0e7c3f5095d010602081ce9b9714cc2584049809207526e4c3bb077a145a6afc4131abd371e076816a9b8b0f9420585048c9f19bc338864e9b870e442b183a29b830f7421881b900f236ec0fc8d750b6936fe28285569b7b0a841cd82bc9b73020c0fc45cd8cd217320e9c1bd008a074a6dbcdb707c20f746994db798be0f646304daf984e079c6264dad81b20cda127c293049d36a60e485f29b4f00a41544da587220e8c0b48da38c52367e33885a29afb044c09f45078ac60e44233831d08f235f430645058a0e14141e64d5f837e357a6cec18f01750dc60a483708c5f18c43174d9b808207526ccc03f1b5d364e281814f04f1363e1cc85150aad362e24b80d9045919ae1d78dbd08b117ee1eb81ca8b9f100c02a82b68aff35642bac06d0adb16dc0e4c66b0afd01361e7804d1a160fac1f48c4d19e206d401a85750392173c0e641c9809a342c1f58c4d07ca34341f383e919e215d42b68da316ee)) (q (ReplayFast.packedGroup 6 0x18c5414327864e3d62162c971058a29e27accabd15523cc454e82d30672297a7aacf550612297a7aacf31153f0ce454e43278132272479789c5156e2a3c14d807b153a297c1ea802f062e2a7c15485f11af63d641798325064e16c42b283ff1eaa29e27acc3ed08563d5e298845e9eab0e6c0318a05059601444b84f539af63d462f882a89e7300bc051858d0bf20aa2799c44108bd2ade1698aa8953f06d471089ee94c7033411741cd87c607324e4cab713920c1c53149c9953e0e6479989c91e722ada7a7c48d1ded2ab602a840305692a7e54f8aad14c53d3670584e29b0f09d46c34f17891a033478b4ac38766080a54fcac3067e0ce454f89c8955b0b4c556444b8732025422582f89e9703347a4c48d045d3d1e28c838c9e8b00440544a9f9e622a7a7a1c3f51b353d061cd83991acd3cfe06680fa9e7b123425a4f3b87323ce60bf8f378a660e3279ac1ad1c693cce19f833b15863cbc54f49a58ac638942c4ce1908f115ae2c4856a8a9b140c2a68e92932b26744ca89a49e630e6c1cc8f2c9e5f122c6f54f2d819e0cc26b3c2a51b5926564ca8d67131914d629a817f0719359e0f781f31306253c1fbc03b07ed265679683d5055217e42f985bd0ad2359c26a899512fe3b7c4d688e11306090c0e549959e5a0f5415485f30ad2359c26a85f90b0a0e6c7978368930b26144ca4f2f8736048409b894f1dfa01bc4ca8051130b018c4c24f2d806a00cc4c1897f1e570fc40e94d6787aa0e6c76c899500c6359c4c245258aba1492794c391093e0e84793ce0b09bd3c96738841c9e4709dc1014f2180aa0762584c20516113c7e78f823904762b5278fcad904862bb278ec50906f93c6e2da8d589e3304841b440a180f6028278bc27d045d0bc603d842f05e13c561ff80530569375e21882091bad3c4e1ff841e86bf13441af41cd806a07326b8c07b085e35c41784ad1805a009c5684f118cbe1692787c3ed09693c361d98efa8af315e42fc4f0b84163562784c3ff08393c1e2458de29e0b3bbc0e545af8c0216ba781c1f3005217e42f985850ad201bc1368dda9e03365c1544eff82123ae46c2cd8502510dce1b9832e9deb00d477a81ca9dfb014c0374ecd806204940f68ecc9df70f0c2574ef9800e004c07d4ef78a6212d277ac5b70ad23b62779c053024a01ba778c07901413bbe2dd8eed8bee0aa2775c5bb0bee186a729c4310b61369e21c82f08bbf369c2ef45ef87ae394c2f74ee98ada3562158c3ff05613b9e041843905e53b9603d80a28b3f177c2cf81289dc712341154ee180f2028a76fc53109613b760be8d569db70ffc02982b69db30ffc6ed4ed7819e03ea76ac3b500160752769c03b07ea0752768ce491ab1395624a8e548a4713fc2914e7b882a39ec1734ecf831e02f274bc1b3015e3a5c1d24ecd80de15b40e54ecb83623b26094859b0c560e92763c1610a2a0e02743c55d1d0d3b160a384ff04f13b0e0d9856e8bcb06cc1d2454d8bca1532760c7eb08aa1f9a6d9cdb30a493afe23384769b3302240e08d989d7b150c23840d784da035a128c26d020e12f4128461f89763ae4332862f0c3e0e940c3834c9c53106c714435f823a0d7a75dc4fd1b693ae625d84de81af041c09640d381ae034c0d3412d8ac206c40964eb78ac6115474e4e8182163a0275ac04701f539ce73982a89d67178c13d4eb1891a12ca757c1491b8d19362d9864c9d5b18cc755c591017504162b181b3020916b62d680ba9d5306cc723ce4701793a9e01b80a89d4b0fb42574ea380a2076a750c44904053a7e0d686329d3b13f42914e9b8b3e177a74cce7702d53a5e18d86118c2218b274ac259099608ba749c21b1b2519e60d88e868bb3176433c4e919b66373a747c0cd04513a3608e835c9d17373c6d98e249d13044c1ae4e87874a3a166d985209b6b15746da4e83854a0a8c1bf4e81897e093a73fc2f702be0e0a73ec01301e9184e2ad81ab08aa027c32c45a38b46184a73dc065017939e605e8dc502d516ae2d5816c9cef16a42f44b65828e13fc5b2816c8a7b115429e4573807e02a20a1c5730b91038607081429ceb18242b54e73883e39c62b485f29cdf00e402b801e9cdb015c03a4e6b9b660e9272dc1ad01d2396c7044e69822204f2733c3b3078612ca732c3f503a105a607481688c47188c3144e63835e01ac05e456f815e02ea082c467015e1962081c1050206088c2b8856e82a305440a9801e9cc3122c6f345ad823616b2307c6230c1d397e306864d8c9a11da72ec3a51cb7386c0974e5987e612ca72bc4c90aad395624885569ca7107c728c5690b6d393e0a384ff04f5393607980f1003d392e7138476825b0e9470d812c9c9316f42fc4e478b220e92722c1a10271390e08a825e8b2b165405d4e418a2a0e120a1c14302d538ee0d6809f1c4a38ec316818f023602ea71cc4671c7138fe31085a096cb148c2d5c5ab0cf124860a7850304f524765b2820b197924666e280ba920b044412f48e187e20742433c46706351e86490828d0f4118161ee820b1b76181422c47a190ce2474490828b11c224140a389190f42027c71dc1ad1c75248648e89211232238422a87a10a7b156c71f8e2488f7058428a838288eb11ec29e84749c7f18a431686370c72148c2a184769c7b00ec0ea4e3b9c4a368c0b64e39815e0c6a71bc11b0179) (q (ReplayFast.packedGroup 6 0xc5406f82d312d9037e06d8ac906060a9c06f82d313d5037e0298299059e06d41eb81f101be3bf46f0857d0b0a072426a8d790c8216dc78a82b7083a2a8c25d855f048608f407184df0aca19942f68341064616c41758dcb1531037e0f883d7036a0b3c09080eb01be072c2da85b70aca15a420f84d51bde2a2c03d899c8b7f0cf454e43fb804a3bca160c39b0aaa37e451c4063882a018c1608327153e28041fd42c1873626fa031c2c100c50fee1cd8a74862705ec6b64063882a00844c2839b0626018c1878a78862710540108985061e2812160c9f912c6009c0f883d70736280c1fd85bf06760c4c03182c08627293c53c831506060c4c4c28a6f14fe082c785807b085e3c6a1fdc39b07320a946d68f2f066237ac1fd8f5900260ef411c833f1b7a29e452789ff062a0c4c4c2820f14fe189450842c1858227f24fcc2e1140508962e681bb0b6208942158f22938339440e543fb87360fea167c3ff08020b3c0d1839b0aaa10544fd8a711eb2358c193897f138208c4511806304be170c4fc4d6387fe10044fd83ff080229c47ac8a0305a63d6c797833b0b7d288e16783ff08021054010832712fe26144e082310b8e288a538c2cf082a08fc1208a70954707c40e54a9f85a6280a500c33f067628047ac4a71864e2702500cf2f0b7d0b3e1ff8401059e280a1fdca2300c627e2167c40107fe0b3c7a083fb154616fe1cd8a0100c629c21fdc40107fe0b3c20a85be859f2a7c7b182cf07f6155420a8def09de0ffc7978a7115470cec55143fb88020fec1cd839900c636f416080131eb60cec1988a00859f068c2aa825d07fe10041fd8df9059e37b44ff49638736258c0318956953f10041ff89fb082a036c19389c103de2a7c01a80271eb60b0416d8962953f0e9c0e585bb0bee2a7c551c2d31eb52a7e1d382a8947313bc1b445bf92fe033401085bf130927ee1cd8a3900c627ea4c2c39b13092a1e066803f01f527061cd89c0944b0fb477b4a179e6228ec11885c71449088601083110441281e01a82a893bf0e6404582f892ff00844bf830f1389272e14680a8936706cc6b14995826e37ba323c1b907a2394a193ce23064d179e1168286864f0084020897e8443265418489908043008417f80211392179c1108647089626cc1e88303137a00bc1934647938a088611080210c8e0bf44f7464780420bf43234327855210c41048079005e0c9a324ce711bb5191e17d8f310c8e2a7c52f46479c422af22f3c22113e601244e589f314ce3cc45518e2106722b1a2e9c5d30491088601089c913be08841eb844b140e00b42f38d590b7617dc15482fb14cd179e0f78a46893b006407a4221942e008422589df140e00b44e483d704423b842c6858b0bf216ec78581ef05520bec51b42218042277c50b84310896281c01689c907ae0bf417d864708ae116411085bb0bee0aa452f4221886200b41eb81b51e1636ec0f78417146e0a5c15485f11aea16c46eb84f9044212740a38279048a17542f34647805a0f5c32386490bee16f478581ef055228da50bc02108960bf450a4a078416081450b49df85fe00824d8c3ed1e9d159e06680f4864f0e647b4405d835639e2010cf71064e01744ef8a870ace26c4217807b053600844e483d11e36281c78581ef03ca3dbc1708a3c9edf0eac0da83d11e620e6c1cc896912f6255c23f806312c605fc1ff838d0a3219aa503c3271ede3dcc4aa8307064e01747b789b1140e27727b9c2e113d53dc61938f3b00b93c6e1cc85bb0b72162c78d49b19e763cc418389b09edf388c02e4f698bf217d42c68f1b8c8a028c22c8a9582ca3d1a503c9c9150e0c9c02e89df0ace10bc03d802107a20e6430d86690bf214642c680a302ca0e32010c02d004600bc01089dd05ae25522b3c567005e00b4533804913e5159e7b48977140e2a5403d829b1392159c2f885f90b1a16f41d589f3008a3c6c07e816501453c6e06080cd0aca06ec51643ab87ae0eaa2b3cf6912ee2a544e48f1b13e607c42b34f1b808a3dba2b3c3d70ace3c6a7b7c1d500920f3c7b74567940e01ec14d81b507ae15946ac80c10b76160c2b380471edf0aa45334567940e159c07d4f6d87ae35627b4c0391ed2004c7b5c17f01f93da67b3813715613d9e01c8074940f0e6c029805114fe018c5034a8793be0c9c02e8a871e623cec1838aa3158e0ce45334a87864e0c1c02e83270416388c798839913ba279c0bf838d0a660ce44fb49df80ba0c9c29ac3990a69274e2208202938310041ff89bf93a6018c4ef49b1950e294c19c8a9880bb0c9c4e0805d136226f401789c907aa0aa418689cb00f617d432285f30ad20e647b38165071a14644df82aa9ecf0c344e589bd005e27241ea82a90be615a42fc858d014626fe10589af0cfa26f415789c905ce25441cd89b91bf207cc1b484d51db126c616989c28653159419485b080bb0c9c4df8307137a27244d8895100ba3d9c6de89d107620ef47b2c533096926c601783d5073626fc03189b11ec607ac0288f649ecf27241cd89bf00c626c47b18f67059625427b3c3d300a207ac0118f65855217c40eccd6903b10c9e19389c49ec70e6c20083ff1362018c4df4f619566136451e45a38b460c6a7afc3d503e2107a7aec0af1d513d6e1cd840107fe29d64fe8063149d280e1cd8a0300c629d27acc39b1416) (ReplayFast.packedGroup 6 0x384a764c55d1d913d4614588e89b0b041c25e8d849cbb15740738e5c9e9f051c6e34ec9836203ac7644f458876117a794c1bf0386096a793ce0b09c139760d483a50c5618a42cd8d9f1cba04a26eecddd074919b63368520880b10142144e999d8a051c74c4f258ab2127c26f4e1b81d20e7c70d81269e4703ac2528d849e430a9415083568d5b1ab435883cc8e131c1c38483cc9c3b08ec621453b836203a470e8e0889cb04641ae44e189ca14ec2704f1f8aba0e7278dc49f0a413c5e1c383829bbb18ac314865f0c6e137c2a08ddc887310e41cf4f0b894e1e8277bce6b0a453bd6074812e8ad715ac0514d859b0a137a779c0e71ca53bb631586190685098670e839e823b04741304dad83521564292ce6b0a49042e085834c9b4703a407588648a9b03a4075884685270a4c2a644399b4610e20b7c16f1b593bae145822e9da30c841a64a2d836228b2766c107049d3a761c1837d02b6378a128c56103620942746c1070251177e2b1839c84a3177c1284a2d8ac628b41d2451b8a3616ca2bac0270756014c2ba4e79823a097a739c3f3062d358e01a81848b57100c790418781aa358a0c2ced113f505c60a485ab1d3905be0e28f1f15ce08dc586412f82de06140b8412b825e061c0954e7181da384a72ec18d02d5394e74f8da302e10e8e2ae83a29bd701840ef4a7f810e29fa6f0c2891d4d36f61c385369b6705841434dad9e3e2bea6d4c4a11e4e0e926b9c16102ae0a3a6b1c27f045d32760d884bd020e15841d2862b0b36177432f824f025208ec26f491997fa246460e4ad181d612941244ac98ac206c41d24ab1800e3d12551c273111129fe0bb80a88c0300fc53f45c18b8218042e74a9f8506080a54cc0eb02512a2e26c8d4e94ff05ec07a8a75803202a219bc0d3066d29c67a683a494df00a40368a4f9b52186a51cce0b074928b631684718c7211c2513c4a7094a23e2511c0d10459285e79282a894270f547394a1183623972334c3db0cd1282e01782a8940f15647944a03847a3b3233cc55d0cf1258e202896294030f5c55149ff805a3c2a181c031060527f61f68f5685570f6c15543a187220e824fdc3e3140d277e10489de8757009c1d549f9806a2b422fdc1b90bf527ce06d832693c70f5430d49df80f210c40fc49bf808a3daa4d4c0c901f926262688e8c8c2310142038556849f12f4127431d874a184418e49879b663a7a4c2c23d04822bea4b3c19b0305110e22182f892c710ec1f283cc92330cfc60a490f9bd2077c0878c9c8e2739541174413837e0a842098504848b086c122447788aa156c23b45ed815e119c18e45d18112080a2e3c467134915c60a48438895f06b40b54439835a05b21d7c09f044302bc48c8e328393158475c4003800607241838aa88393000c0318299059e10540e483d501be0084193897f04423cc41d7899d13d62ac454d8a27036a00d42428d73085610bc4ef8a8a875f105406f897f0006088419381c91e960f544f58ab1147a00d40f782a90bf216f46ac820704fa284a060c0c1066d072652d8003882a000c16981c914ce037c1104341891a12ba0e4c0031cca0b4c4ee806301be0722191c23d111107261eb81b51e5e295c20a802112fe264418082e114a6258401381c90756081c50782eb82f637fa0e4c053085e0a6416785b51af216c419182b680070d0400183af05d610e417081c888730f5420a802901be00844bf8221130626a477581cb1ab208c410389891e2e261a0e4c4150392253a175c41505d50ebe732834103de000c20a81c913050d06001841503922632192c3ed062711047ab42eb81be0c9a001c0630006037c1754303847a072a175c3d507361054193897f1e62279c51d8035142e07bc0e58ef51dd613544b4813706d1000e031841500063d0c06f897f044227cc52381ef05d608c42e38a2c85d70f541cd841512fe08844f9803503963bd42dd84d50b060da409081371dfa25da111c03700b601d2001c00305d607bc0f98f4304450bae7a189d903e20b844ae40039e86000a111c2e112a9000e031841501be25fc01f822300060bac79d8a4104620c4c51542eb9e7627ba111c029006a25544f7813702fa03e2001c3d505320b3c1cc82231ea235e417585b100060adc190871285d70e6c1cc8323064a243a111c3d5085610bc4ef89e31dea072c26a8eeb132a259a0e4c0df0041038e19d8a3a81bf088c18180df00c60bac0718a5f0392296a071cf2f00620f5c19d80e315350bae1118f2f05d60cec1708a9a85d7037c1708a5a84470c0c01883d7036a037c0318299059e0e6c1cc834113fa29ac121833d14ae0a946d683311bd6287c0608019077a11f41e182f914a60bac4b08ded0496088c2b883af041e10e45074341860600c41eb80df01b60e6c1cc833f1c06282c1528dad066237ac51980c100260ef423e82370682088c12581de85d70f5c0da829900a62a8c2da8d790aca16c41758f1486833bb42e8430381be0c0c1a085ed13ba190619f89f68bdb036c1cd83990c820cfc2f68e028c830e6c1cc8a570bdb0cc476a8dea86830c0c06f80631e5e295c4f383d500662a6c76980e39476036c4b48df901c50c0e06f806306760cf44ee8a6b14be296c76981c983920f441868a668393258401280db1bf228dc071cdef03e6049426a8de081bf0b5c0318049156e)))) (q (q (ReplayFast.packedGroup 6 0xcec5f742c387760ecc214429b877e0edc214422587820ee421441b5898e24120c2cb61196e317c1028b868247100420e40c39822349c19d8d3a810310c422c405580aa27bc0618327156e297c091833b157a3cbc54e407d836e341a02ac08100aa01f44b8405587c600d402a82e31ca20612091c33f06723ecc4e240c385be2aa2040cab714bd01f602a83e308fe358a02ac1b50536297c14b803507c601544b882c5151e089403e89a10586008403d80c30c360bac717407d844a0b14547805512e20a6c52f83e3006a0a5c0da894b071e02641888ab90c3617c42fc858505d616fc0378a6f024206bc30089c50186048c2b2808100fa16b22dfc05512e211fe0f68a4085d701447db42c588962854103820515720c144d0405580aa0b2c53c405580aa0b8c73c89c903ca0a6c52f89fb0be235a42d542c380aa0f9c105820515720c4c50a429b8616268410583091571015602a8225942a081c1028ebc80ab2af42258a8f05d608944d0807b1eaa090c01880c307c206d47a0844b151e0a6c2b2820f140a015402882c4844b2af417582430186112c547829b08fe0f840448fb50b7e28ac7dc822505863eda7dcc3e1048600c47a0c5b503963d047dbc20f14093d060f281e313920b744b845bf9e8216fa161c2cf080627241618a789f6b2af41758f55867e297a175cabd05d63d544e24fb39e622a72175c9c51572082c17589a09d7b26841888ab88cdb0f9422f40c3818a030c3364e51939207bc520447f890211fc336ca2b1e822a72292c55d0a49176e1eb81f107563944789424f84ce086c27f8559094219b42ed85e3049d3abe75e851e9c7f3abc71f86529f6313141ab446b88d6155a718c1ad1c6139060af8e409f5f106c3f04e4182b6007a288c1611c811436286851107991276004849c9ea700bc7a982ef872e0e4c1774fad872e0e4c21782ec85630e5c1ca82b085df01ec1774fab819e007a7d4cd791db5052e02982b280ff35d403f81fb02961592781c42f05e53a8e20080510be23c0c6b48ea29f4f119c7274f9786ca3e5a7d2c4c70aad3a860e3845518a5361e0d7806b1b0d02de0c980b696df2d4411c8b6e850b0a147504fa39caa08aa3a4cf0b0e92129438d4f0b893e3c2a0b7c06b02dd123e249848f0aad31b619c8c6c9f43102c0ef4f9f843639da243c489090e155a0b6c1ab013e05b27cec3f509693a162ae84a709fe3a141ce4a3d947a069a7cdc4c309820f322f2c4bb09c5136e2af85e50c5618b432f863909b63e662a384789f2f13141ae4f95894a3e520a9c0f301e202cc0d381531c9924665d88d2112313e563d084a711a1350e1908d429f27044409c4f8d8bee27ea77dc3ed1df6117a79ac48b065d2ec65d88d309e0b0ec41dd845e9d9b071c20d827118a105c60d5809f02e13a6e21e845e9cf3000c4e44e4f8ac63cd2505c3db141533be1f18cee9bab113c7c64d4584da3b32500c027140127fe1ee89fe997b134473c4329853a0ca22d1c3970b45040e08381029967393c6ea440d9c9e1032647cd0b189a07946464c35986a07bc0f48c26986b31cc0f08ca29867082c6194c2983d207bc6144b9f991e34440f28c4e96c32d84105820918692d865b0820716951ce639c83210e792c2663f8b09173d30e61f180351e092e0619e8b809763351419d8c1c972f2e5c7c98bba972f0ce419f8bb0923b24745cb4b2f8abe3bfa45bc149028e22da094c10702523a6c7404669805e19a2581cc39165e07a45814c3983e6079c6534b7d9872314c5be8af8987330e45be81e1160530e658e81e319252df60f681e718592bae6298b7d040a32ca130c1ad01d20982566caeb1599247648e8c3904122d3a575c20904162baa5cbccbd172e081463a4da7836209826d2c0831b4d341e02a8da4985731b45da833d18f9308e5e18c7697db0f7c6404b2397ce2fdc19c8bec9637073457bce4913f52ba66118b0115ee2ba40f48aee96032c6c0f781e116012c6e5918b1a9847308c0f981e703da30aa611cc91184607ac6284c9183e2078c6484cef87b60f5463f4b2587ae0f741f18d2e9647079457e4b2183ca17ba56fcadf067e0cec6834adf99f20cf46774add96422b7456f833915cd2c86590833f06762c92590cb23067a2c827c9c33b18dd315e62b8bad067a318221cc1ad08713e4658b8c4d03c63232662cc8d1a1607ac58b4acd959a081c5654b09840a3312569cad316122be248ec20712393e3e5d9812518993de66b0813e892f125c7bc4f8d87b636da7c5ccad040e312a7b9c1ad1ee53e261b18d7c9b0b09b46c24c07980e0ce45fd4f8787c6358a2efc5df1f0b386423a4e4b8ac6392a7c1c0e9181905a60d481689f0308146384e4f85420a7c17345eb9d3e17ac7274e779b2639dc7574da98ac236a251cc5611472072213cc19b0342025c6b0424f849e063413c4f7f893e3a1a7bec05503b53dee2ac83a48d0b1a1c342811494e3158425d8a709ef3036419a4f778b5204ba774cee900dd3dd6217866a9ee7051c21c40f7819e03da7b8cbb90476311a790c48d045915fe013857e89cb3c84272440d9baa10341734a6f87b629ba0e7c48d039d3dbe0438085034d09fe06a827f04513da610d8e809ca706b47294f638f9e03b4402467989fe19e26eec4a10ac237727adc10909763c8e1398f229eb314ec0c68f5781d2) (q (ReplayFast.packedGroup 6 0x320c6378c6918ca31246408c6116aa30bc39c842f043e087420b802f00f601f2127c3c907160edc25a800f03aa0a7c152836702fe308a0b7c3c9076e12d400781d5003a37d412780fb02dd05e6126829f05421b2436780af08ce1b0436681b31c4a2694316841b02361b4473d817906ce1a9a0bcc6c9015e06bc05e806b0d81006e0828221003503d620d89a48037093400d80f502f20dc2127c3c9076e0f141df86ad0d7a1aec29e86b882f30edc1e2845f001e07541e4801d077e05e40bf8289045e093c1d786ad0d6e1af435a86b31bea1aa435d81c708aa13fc57c855b08ce3a847b881f308e5093e38f87250e461bfc127871c875f04446028e0d0aaa08540d343718d9e1b4c361853d0d9903d600d83b7001e03d41b8838b0d8a075436086cf05363b34361437181ea0a3436840f58792007414686a70d8e3bac64b401b849a048400d8df5076e003c0ea8121003a0a3436280f50d8201ac1378adb15de090c2998b1e80370dc41db800f03aa04841268df500361c3c37b81c700d609bc577401b86e204841268df5003601ac37286c10db60a2437886e3049f156c233894b0525006e1db800f03aa006c1e283af0d821b6c0c0828908be093c37843af876e003c0ea826f075e0edc00781d5079200743618aef02fe0a2456d822f046e2c2a1d7c1c715dd0dc61db800f03aa0484126801b078a1b1438d86fd1bea1b7c03581810512117c38c824f840611545694221820a093c12682210e1e0f241db83c5077e1c2436d8703015e06ac14f82a11d3e18b408d80bd00d61ac438585c7083639ec1b3870c8443093404f81ab05460a941108735015e02ec2c78d9f02da38cc0a4872d0a221cf2110c24d013e06ac1b883af0e6e088439743af813e06ac2ad845516ca183c3934371854a0a8c288824d013e0dc471d873d0e8e15bc2b843718e821d1439d81718ab605c2127c105049a1464145824f070e0dc4385873d0e6a027c7618dc50ae10dc61c881ab052a158c71d8e250d061c0c38287010db6189c05784670b8e052428182910b66392c20c841706e2188c2418f74849f06ac1e483b7078a0efc3848733075e1caa126c69f0d42093434481ad0ac60e9431386290c42367c31b824f0d461a3c1e58695054a0a8c288869b1d6e0a2c35243cb8ac606b4152814702d60a4c35283870d3603a4329868706b61a62149c4550a45093e12686890d2e119c346841b1c9d093612686930d1a1a4413183b7001e07541c586a50d420edc1e2868f08be3a82126c3c9003a0edc00d83c5001e1a3412686a3098e1a440ea828d05121a84347845f0d4a08bc750825d180a09bc342424d8d220a84152835f0d3212ec2b0868d04e21a8420d8f4d07390416082869700360a7c00782a30d42119c126869f049e0d9c34381b11c961a3c22784550d4a272c18b424f849e1a4c12686970d421a7c2b1846708b210541498687036238d2149c45905c6356a127c24d0d1a093c68482630d21093e34f83670d0e041c1348da701d61a42126c6a30d42093420d868c849b1a8434b869f0d46157c2338589073904160828d3b079200741db83c5053e0a9468e828d0512145c25a822f049e340c1e586e71bca0f045e081e10dca1bc436f86f70dd21b84371839708ce156c12682928dcf0edc1e2845f053e0a8c0bd8316849f0f2414683b7096a0f14144845f1a3a34ec14f82a1054a0a6c3a4886702f637941e089190dce07bc1af86df0dee1bcc370824f0dc51b9e14f82a51bca0f0448c81ef0dd2350c37341058036003c05481048adf06ac2d38d9f023618a474f856f0e6504160828867076e0f1422f4105820a219a6c3c55f0836361a082cd1d089e0f2400e85311dd6041436186c10d8a071c5b7cc7d188a08d462741059a3a06ac717809f020a2dbc5ce41058e321c4408287169c5f1c0c38584670e160f241db83c5077e392c3844da388ce392a433c29f05460c5a307c0af08ce184a1b8c8670c1e0dc26c9c11306b1358e316811b1d85355615082a502260d8c1ac4d4b9a72348c19c8d489a77055c7414d079e9219ec06a8d829a07131c12e825b0346085c2ab4cef828e06b42b08e090c56189c314865f0bc6367c6c9816b046608ec75c449389260cba65bcc6119f208f45ff43778aae0ddc52f443d835a36d221dc43b087a155a650c4a70a4931ae6098bb304722f7262fcda30fa203b44034adf95be1f9a06cc0d90c952fb61c38d82971b3164635833b17652e1e2a984f2964b2c946778c5f07a231725b0c4a909560f32591cc7309b231da545ca8b1a952b7e4668273114d2af60a9813c957314cc7ce4ab798220cfc6a74aa9971a0ce45cc4a9d80660aa2547c67b1b410d6e08984c506ca0d6a53cc3ad13f529be02684291a1514760d983a088e714743278472823b134408e46498c92278a23fcd1b08fe2dfa52fc48f066929061f984b48c4706b46e1862306dd28ae1d983c3096915d60f88574942b3bbc6dd4a059cf2121a4f7c39b1cad15ee2bd858e8313032407d80fd0266328205fc0391f5502e605c8189017d185e1d283450c2e18a24e2c2f51d39141e057850682e311540b849a183ce07ac27149719e0a36724a5c6750c7211da2dfc3b1077a12d22b2cf851c4911fe1048cb488b3131c27943c195be2c8a1c7c3db07aa0f7c6aa42eb87aa2fb2162ccf11a06) (ReplayFast.packedGroup 6 0x75416d833b146d0756167803b12ba07ac3248049146d06de19d8a9a81bf00ec4dc81b703aa016406f429d800e39f20eac23900aa3cec01d8a4a836f015479d803b13e61c0452540df93b200ee0db80ff036e272419380df036e0c9c119824113e60e6c1cc803b1466359c0248e02807706dc193823307ea27240f4829d09aa100c16781d5009200ec50f864912b1100e02a848d15710a766e58054836f06dc14e8403139207a473c440388060a7614e870d019a14d401c8f6b00a914d614e870d019a06dc02a853502fe03f402387228a6b08fc0f6897a836f01540db829d1e621c34066853513ce27dc0bf80fd008e1c7a29ac1b7053a1c34066823f00aa05fc29a8edd01fa2b1c4d6804704163e1c535470d8e1e1c4451941b7836e39e4201c4030e3a0b92201c71d0e1906de02a81b7053a14cc201823d046225fc4da857d87ce3cf2201c1b70806015414e8533135e08cc4ea848d0aaa12c437184f28807015414e85331e5e372c276897f047a08cc4f389d5091a12d41f9833b13b90a7614e89f7048226ba14ec23d047e27420dbc5550346075c12f81b700aa0e64798871d0e1e1c6c2be84ef059a0b64392823f154a28cc5418a6b053a0334747840307c605fc29a822d04fa0e34563847d1436146421882070cd51c9638e87239e62279c390c9f70e3f0ce44ee457d80aa1c6c2aa81a303ae097c38e870f073237bc4ca81210afa2754747817f05160e322bec5550346075c12f8055047e28cc4bd80cd1d1e014401385351dba09dc13e806f158e26b450d857d1aea375a38dc71b0e3b3cec02a471b956608fc4f547199b22077a38bc26d04d63bf238ac20701011c4611f89d48e1f08d411889f68e1706940d1819f0e151c364f5823d13851c2e51e896d024a270a384c9c91cf21ab635689e28e0f119c2b18e5f1c711c16057846708aa1962018c03116410b960d184ed1bde0b9409c43eb80e2007a0e9c1d307d627ca381c0db00411c0611c89d88dff042476546fd836209cc51c406380a2014c03144bf91961284464410b897e042a1dfc55d077e373a37bcba3040a332237ac45b08ba1b4a264c0371cd90e2e76d81f30715045e264811706b11bce04f8eac8de32d245bf823916d91bbe1218bd68ddb14246de46eb898a13c2374cc310412311a373c209190505b66cf816c8dcb163c6cf8e328dc70f9c25a46e1884e10941e645c183663dfa264c3571312132411645af8b5e0ad2211c55309dd10860238ed680fb170403e43a788460e9c21046df9afe16aa007c00f15791b6e0078b60817f003c05f450d801e143236bc00f1c81054600781508da7003c7cd4153801e054a368c00f1c851b3e0078f7884f3003c13c46cd801e258a365c00f1c991b260078d988d8f003c6ec46c5801e39ba318c00f0c611b0e0078dbe8a0b003c2824115801e0452360c00f1ac104660078118803f003c00f43cd801e0f3235fc4a70a411af6103820b16ad1ae65a286b918591aee5a286b98412308235bcc85040a2d7235ac02f16a11ace262836109e51ac65ac81e516f51a960d686a48d5b079c751468b8d162c0210ec03504391aa62848f1685d70f8c17546a781120a12059c00f001a02ca352c55d1ded06ee0d48e1a820706ec08146a38ac23d62350c1a91de51a7e2ae89868d3b119c516469984e62b4230fc5610c3d1a2e0f68c908d0b06a47bd461384e632721e3c207160d00560178ee0801b1a2c398869d015e1c1c3758397038606fc006828d05161b2c38a8729013e051c0d582910d0a16b4390810104b1003634587310d3a02bc38386eb0e7e119c0e18015037a0ee41e381bf001a1d0c22f84550c262df436580750512383439487150d0a1c82345c68b0d2706f40df869305c20b8c61a8c8e8d2706f40df869305be1a6457f8af303c23e4234cc1bf037a1a646d7469b83ce309a34cc1bf037a07b47c84695883611e2345c68b0dad1a4e0de81bf15d11a2e34586ef0d2a1a4a241c1b300d6120a08ec11d06d11a5e0898f968d2b0a3471d86be8d271b5c29e86f48d232ee41198c468d1f324c68b81e518a51a3664681e51a151a26073812b80d604aa343c55b08aa147a342c21b038606f413181c718810a4e2ad82928d0711a410c4623900e1154404460f89d2155a2d9c40107ae079420f4571989a34341038cae8adf158c754451785be2ba21d7c4bf075d120e0578e4688e72b3456943cb805205ba1e4c4bd04ce3c921e2c1af1b090efe33b83b78c5e0e721d7c32102150e2e6bb8f1286e31584704432b84de09d43d042a582923842151c4c709e10a8662a8cb5040a2dfa14fc19f0aad0a6e5548b82852b082c5bb425b898e096a127cd631c4909361ca83930655092e07685331819088666782391a1d087e78089de843b0f8c6ac417987b6082422b8db10c3505be527806e820b153c278407d88063df200ecbc31a52304c19d8d3c803706cc05d401783663aac1d2400f820a0934110801b02f2003c38c80170cae1c6438884670dfa11dc1c5871a802f18bc7128716801f003c36d838b049a1bc437b853d0dd9003e126800f038e0f241db83c5077e1c0c3858709015e119c0d98e25134a18b40f88e36801f060412683c907160edc25a8389002e092c1df81df001e075400e822d078a0a5414f82a105460a9422f816f049e355414d8749164a))) (q (ReplayFast.packedGroup 6 0x8ec5d548019ade07440048ac28e47314c3918bf48e1b35bc0e880070e191d260d381de8e8f06b40d5877c8e8b037c0d384cf03bd045e6c581168e87181419f8d2c899b27bc26683cc8e83099c6d446c398d61b0c70e8c768e7f0cfc5cc473d8362328239dc1b30b821504503438b89b20e2a38fc20307761c7a39cc70b16511cde19d833f17211cd61cd873381a6378a397cb3916860ce459d472d83023602395ccf3067e3452394c33f1a45133e26784cb07991c9e00681fd05061b0406247258dae0e0a391c23719a91c8655b8d268e3f0f0c269471d88820f3208fc019023d1c6e29680de8e2704cc0624711810e02a2386c3b103bd1c2e0928c1082a3077c0a8811501891c262a784ee8e070f5450b4135826a03121a5c0cd003d0d2631586270c3a18841a4834b0a8206341b747018e021d44076874a8e0303a407587668d931b0409e46c58a5a0b3a08cc23d048231da049c11906b1023e049808f05c9196e160822c888f196c2238b8b040a32e2223c20704162d8a1bdc44705f10a7e1bd829e8a1b14341c146c398d6090c11b8ce48cdf310c1198bb28cdb08dc11e8cce8cb72d346318209186d190661d8b51041231ea0acc15d02b2007a31fc4d51e163522318c1110189184605982188c1f018402f80c481f7006407d44eb807213aa302cc07183117be04880c48b73131c277459787ca18c474d458b87da28ac22f42c387da14c43368e9b1e8a038c161435d85960b841ae4581851624022b6cf8f15e5000e0018e6c8993000c26445578006183a2aac0031f4513ae0018d5c8877000c21d437780060dda247c00314bd003e001800e8313000c0c44487800613aa235c00308d5112e001871282a7000c0a9440380063dba1cdc003091d0e660018486866f000c7d24327800626a2172c0031b190b6e001890e859f000c30842c1800639520e9c0030d91034e00180d2839f000c36240578006015a0dbc0030cdd069e0018de8834b000c32d41a380061b0a071c0031b11032600180c881bf000c2ab40c58006069a051c5591e3501564b3813c8077000c247833680671b4c2784021800606fc293845b1bd20f32001c03b000600cc17180a315360cec02a8021061e2672051c03300763cbc7988ab3067e270a01dc1cf14b600ce1708003814625b405180df036e272405181a512c2068c00180e312f60f8406280330076074c0f089570816367450a897683a7028c0d28961000600ec61c41b78346028c071897b000600cc01d82cf09b207bc2f741a5818a028c02a83151bde253c16c87031bf1068e051800300aa00d40168961062a253a071c0a301c6036c16f81a2818b01540628f3b01c50316051855512f613bc16c8961018a3cc419f8950818b028c06241a38042037e0db894e814700cc00181ed007630e406f802700aa0e640e78a6b07c2072c2dd858b061e0c3417e899114ce294c10581d300f62a5405140df8066000c0f6803b039e037c61c8a5a81bf0154187803301be073c06d82df0e1200844c840df80aa0c1c06f40e3834604e4001803b05ca37bc4e48e7912fe1354167803081bf00cc00181ed007630e4001803314b626f4172812501bd000e00189eb0006038c16981a481c70b6c00189af01c60b044e484ed05b21c8216dc56d03460e6c160813906d10b060018955006607cc167841500aa036c0108983062a2774324870909b227da0e9c03b1b7616e432283dd0e2a1814507842f0896294a0dbc30f00a906964ee833b13ce3cbc320419f8b6e15a478440ef876a10a2071c9e71e6226ba019c1a301c6036c0d2819f147a0b4c51b803305ca0b6a019c0db139200cc16040e3800627644ae81a503460e6c0cf89b9147a038c1b48121036e28dc0778a4b05be037e01d89c91cf2037c50041b780aa0b6420140ef9e620ce451d40e393723cc451d84d501c613b416c87011495038e013803b13920b3c0f885ee8007074c07182df00062acc4e1833f0092296a071c003007615544e484ef05823d843d040c592f625a419c896080c70b7c2784003800627240318e2105c9018e79781a3027e2a6c0318e210e15018e01d839b0732200c19088008007105419389f300660154386841513e60c9c01980e300aa3cbc001830714ad000e20a8327018a049400181eb00c6009401d8055073201bc2c0859701de059479b40e3882a0c9c4f9803300aa0c1c4b0403380063cbc019833b12d100ce01981a302720b3c1cd806303d606dc1b484d51bb618fc2c1806f024a038a387c3bd096515b616f89c88a6b082c7c340df8ada037a0e7c30700a9037e013805103c601ba01dc03b034a068c0cf8a3d0076037c50e81cf149614d41cc839b1ace28ec16c87008e1b0c1c51b453580760e641cd80df143a359c51d81cf149614d4380c339146d14d601d81cf149614d4121804913b114d602a840380420c544c642db867e292a0eac27d051d073e01d80df143a01540d18555091a0b6c4e48e7903ae097c11581cf13b214cc13e81e5141a3cf41f983ed146e291c1038f86839f00ec06f8a1d0aaa068c16d8e7903ae097c2e189b91392015429981d509e6073a16dc03b01be28741f3848d1eca015206fc0df0476036c01d81a50346067c52582db13920b9451e42db807608ec525823713b206940d1819f147a0756001803b00aa3cbc51d8dcb09aa) (q (ReplayFast.packedGroup 6 0xa3407c84450fca1f9c3e18fa70fbd111627384250ada08f41188ae117ba25b438581c3157a081c36d8445179d0a8e0d181dd01c606dc24c84150546139c2138969084a03fc21f8f290dc6139c79484270aa22b5a21fca6b18ea1ce411885c319c50f1e6718f4b150e2a920dbc0ff082a04144bb8337036e0a34145855501f21b0a0dbca6b036e1f942ef87e6836f099445788b10d3a22aa071c1dd084a109c07f81a3162e313401381b7114a1f6407f81b70dba313420a83c709ce038c52d896909521b321e3c8a70ac61b7408289771a1e13c419b83e10da622740e581070b6a35ec1e3828d0a7620da1e3c8a711521154686869d1e6610fc6578da519fd06de62681b709ce038c298896881c7313454f8d0d01c6081c1098cae85471f943f387eb08aa193c34f84ff1565077620a81a3111222543eb88970362077454183c7098e13c424c889b054615f468142a389ee3a1a0eec1a3112a1f5c44b888901fe105462681dd09320a8c1e3c28d106a3e9c44742a39136397441a82890cf222320eec889036f04144bb8aa88347068c27a8b871ba239944f98ae914be1a4c0eb84591abe0b9c1f984f3140a1b4c10784b508b60c2c48e41a3882a03fc21384250d360a8c08a81bf03ba3e846f580110026017c10b820f0cb6159427380e3034610ec28789b9123a0f1c31181b70cdd159607f869b054604540ee8fa1042e083c0df8427020a13c43698565051a2ac422d891c8acb10542878753100a1d4440386230ac91d4e13187531019143e13782690f2a23ec47e88ff1c4a386454d41dd81fe1a6c1518115037e109421384c709e2077410b820f042a286c0d183990a1e10ec4dc891d078e2bcc3008a5717663e3c62182330c450f1e0f683c68547109421380ff1f2231341518fa11bd6017c1078caf040a2ddc5238ab0854706fc07f84c70546085c52dc1a301c625a454f469b8d36296c34d8425084e03fc58b8f91037e3e8410b80130dc6313432d8221158f1fb403587848d37109421384c71e522b342788ad1158e12a436381a2822b045434d4ac7884e126456987fb0e9e06cc56380e315af340c24686c695a709bc46f87850ac601ac7ae88d695a3237413787f4959b131c7948425084e03fc7c882a3042e1b8a52dca8314b61fb2563c7f709ee3a443194ac383c22b5a55ec425084e1b8a3a9c263066e09bc4078415102611542b28752956f18bc71246e389ce1b8a559c7dd05121f0a554cd0f04420cdc12182c1045a03345f74aa584fa2472551c64b1abe0d5c1ac84111bd52a7e6268a9f1a1907662d980510802076431d4a9f8416081c5bb86a7195d1b8e0d183990dc51a1e34384769537115423a4a1d84ca0cdc1468a1d10712a663148e4b0c6e1a1e2a186868c9f1154343864f08e92a5622c88ae945b28b419587f904e21fb252fc33714be2a0e541826f04c61fba541c7d704ca222a34dc69b15e529ae53382651d81299e45884551169297e3f6888914b709a44694a5781aa08ba51bc32b04e228da529cbf918b208dc66c4a1587862852527cb9718ad292e199836480632fe464c80311a49291e0bb80c492c7154c4b147fd8f421ff43d0889d04da1f6251ec0e71c211ff613a87fc8a4f2fcc628823719a510ee1f6843b0a4e117a14fc52b0969034e14f80d294773c8406ac0d501a2031251bc263102128ce1958265116528b644c8aa30fad287e2fc8a0a88870dec2218336943b03e47c14a1b866e1d223fec26b0ff9249641582691249285e6928c0f067e3532077c3bd01dd28561da845e941b37240d34559899e15624c8c00b1be1008622e8020928b157435f474383622a6238ac3dd0e29125624a8a0c8da3157c4a24179886205e203fc1b900fd1a5e2af8e28806310040184259932206fc12c46059bce0e122f3c25904be070c26745599e521b420aec01902ba179a247c559094213721b2cd2d0e86347c30240d381a6123a168c69702260d94168813e941f131427944cd899a037a506c2810455281e2b084a51e4e3822500c50901bd27de31881871c1927ce6268d0b03e22c5a08ac1ed03c22bfa04bc19b012e04524f7c333003927ae58c8d1103e2313a113c0c7044d279e65d8f81172527766458c4b03ca33d24ecc1e903de3092358c6b116910cb61968d8293ab32b45ba82051895274601f83268d6f1adc61649cb840e082c5b44987930e1b3a256c52b09592726360801f019204f24e1ccf716ea082465649bd935211cc0f681e70d762df24dccb2903da31d24dacb53041230f24d7c8a90fd609cc46849ad98e607cc57949a995d626a41048c3293532d241038b5e852b343414a8c4c880f101c269499d835e1db224ec49d1b55265613a826d0ef12646267825c8123024454f46c59bbe0e12289c6c512e1143e289850f0dc11b163628d9c931b22e427f88ca930f00fc0a049838abe138a4a2c5610ab22512189c3df07c63754641403388820c4c019497f811611324bdc4551d7525de2a984f081b303646d049638a9e258a4b6c53107da25a621d845e92c71134267496181a2196a4aec5151b65256601b8a7f0991255e48783368e9b1de4132874c823f004408f49558736378a2cfc1070b3d25465ca84d91731253e04f886492970e6425983b109a514be29780de92333a74197490f8a9e0a0412e486780be077a404cc551882) (ReplayFast.packedGroup 6 0x3e9c3b14225884e10940e086e283a735f403e415d9132139c445409583a601f423080950a26050402c8415022a057448e889511321dd444b851d0abe16220aec1d3080a01f409f810f07ce02546ad8fa10a26089407781411b7205ec0ae898683a7025403e8d5b027e043c7d08db90431025610982d500fa050409f810f1b72074c6ad80ef1afa101c28980c90129139e1338888812b037c1428009012a3dac18b44098c7e226a1f4cdcd1ab60b6a08ac07d0282356c09f810f022a0fa420480490cc1045602c8fa1022912fe0bd810d1aad0806100821882bb08642a8830f0a6e057221fc27104c623920aec15d051d104e307874881a7034c0624115822a3e42204ccc50826102457f44299646082c4a8441383d2079c593440983e6079c65143e993e626b40f7843e82c700440b1860e878f2d543738c3e84970f541ed8d16844311ec24b41a397ea2f341048b368233115441940e39e0a32ca06cc26b101901f607180d9145a04a407180d9145a01f43eb87f90fee106c026824b1a1501f607180d9145a01f408c89f3112d046603e80e301b228b44f988991112225408c88910c262b24445862b0c96186418f84a501d60d0a08cc1b10abe3d6a03ec0e301b228b41e384151132222444a81b1009a29bc7038409191a33ec3098a7100f9036607180d902321e842098807100a106c0d180491ade39940e88e2300160ed411087fd003a0fa46f142219c4603fc73280490441068e07181190f4203642098807083610a40d18c73087f07b459343e993121ffc15785070ea1068e3fe87a1100e157c40280ef022a381c1f283e707d226e4311828d03461bb43e38803035a052470486291b3e05ac06d832f003910a607181190f42036420988070836342c06c80e3078d104e07180d9065601340e8824b13e504a60e28128878f0134125ce071f21046606c80e30232092c1958271105d046606c80e304960cac13882631056204408c80491ade39940e88e2300160ed400e875f0a7a20cc0d18de282330364125827101c60cac0e38af3022a07cc63980ef1c0e0f941f389b918ee046422a8235176620cc62183418516298a125c0d9038e04a2110c41b03b333d468c833f17e504a602681d118990366071812915be036445281d9051a22943d088370fb23d5c0a3828b113d07663ec8adf135e1e840ec883703621e84144889f09fe3dfa0ecc455036215843428dad1b6a18b426c854308e103660718129049607740ec87e906820a343e182211cca03643f08413047a08cc621828b0a660f1c3ee40d989a232f46d080d91e92142c10b80de88271f0c3f487e101f22ecc145853304621f745ee83c799de341c3f14221851a1f0c3f480ed078e08846098e2318ed088626c82211ade03fc0228c0e878f08fc2094341935e115425083411cca3bec63a823d04620f1c60843419a9e28541a08c1311c204621a0cf2b18ee08c46728a63150e09f45cc8205197d0766071812904e607641468341087e210a1a0c273051a210c073834104e6210c073841381f2304a1a0c235044235bc0e8800b008a0ed47758bdc844308fc07c8bb283b3092c0db89ae8253038c25f81290fb20764146883701d2139a0ecc8a70f4222a422a8d0d1df6127c687412982521fa40ec828d0f860a2c3ee81471ce107663f387e90fd611542508d0d1df6343a094c129119a076414686a31081076646681b11bba233a094c129009a07440ec822109a232f44c482170826037a110c28d04420d0424c84e701ce1bf441e4341851a3134687824309cd08862b188c11086042429d41d9809a074462681d91a1e08841218bef150e2ddc102820b195e3ccc68641d98ac60134786834104b219b40808eca825304a44668561116212f40d881071e4504a602681d1189a2c5c09481d9051a15b42d9866d09cd07662b181b1009a074462684291a1607642b284a10472090c45a859f1a89076602681d1189a23440ec8455191a34345518efb1b160882094c563036201340e88c4d02520a34287856d093215f433685b385163b8a2beceff1b0a22b22b6cc4d1a1e0884121828b1d1e2fba287c5631166210c083853a8253158c0d8804d03a2313428781290acb343c77d83411a1a19b46c28a668253128411c8243116a04a44614429809a07442148971153e0b3a287c8b311a2041c76444bf914a1f9425f828d107e039c273c0f917dd12fe46388a5097e232c68784551df63432125c8c904e61f920eec1dd0fd2099c3ed41dd84e628ca0d1cda101b23baa071c4d501c613d45c38dd11cca068c52f8d0b162e31341d585db0b6e33ec2b485b3191a11646af41a381c6068c0ee88a5114e1f6427a824b11520a3441b843f81f214cc7c1424b88aa06c424c852483bb038c27a8dd1170e068c0ee843f051a03e4273824b0f85139e2998a1c887f077407184f509322e1c0d18459073229ac273843f0fce1fac3a68e2503662a6221fce651e1e10fa273c7e504ca2a520eec0e309ea39946e88b87189a077419b828d01f22fbc336828b0aa90a8e6e88b8709e60cdc26186d31bd607fc34141dd89ea01345c383990969038e0d1841503ba038c45288a70ac61f640d882a3051a20dc14583a5113e18a4222c1471b3e03a425742a3914e1f6445484550d3a22820dbc4550e79038e07181dd01fe10540d181b70546))))) (q (q (q (ReplayFast.packedGroup 6 0x28b4026451187e20c44186803307720ecc0a981830122279a0a9c057007201d409881528a17052471544979da600ca1adc85310aa0d6c2f7885686b71d940d98dc30c4e178c310835b109218ac2ee869b092e0a2c423884b1d26214450084c5109e3da41318834892f1d940d98dc30c4e18841ad88490c5218dc315861d10b2125c262884f02160c7c147860d0eca211c4a284fd10a214441748e391099125e42c87650366370c31486370d36037c27b8945108d0d6e2a687c50d3604441ad8337121e0a3a1adc54d0f8a325c34d83370a1614244258851092e194c1ad884e8a9b153441a4107820e09943a1454d8eca01ac42981b110aa3894315862d0b36046c73181930a9a049a096c12d03263aa234dc8530bde215c3a688570aa61a6c1b384f28e9b1d0434dc69b0f891d061b3873f85c600ca34dc69b10a51bfe2b18e270d2d1a6e42a8563106a211c2a6826f14221bfc03280330362213c23085631b8618b431c847906c2215c20d88348bdf20d442382710ac21d940d983a510aa106c252869a850b0a142f74683864a1a0c4fe453b8dea14ea39ccb331682081c59846a98d521cde23d828e8e5f00b46ac4727804e3ba238ec5610ac623d2266c52d08b61332387c6a91e0a14321a9c3530e650dee376837b0a6d1c2e16f80328e0b09f428e46fd85a600ca2a0c54109b91bce70589828dcf01ec78146e3978e327c19d8c9a8d7326a436181e903de1ae236fcf0b144e238a36ec2291daa08aa189c3131b6d1b466588c4f040e344a28acae503e22ee2273c4e713d512461d8870e870b145476382fd07090f667068905092227da1c7c38f0da234c41ec8d2e8da30f441e98d328d9b078464d46c586fa14b46b9443b8a9e10ea34ec69d173d1b0e58489b513962c2234ecc7903c2329234dc62b0c5a197c31c8f9909b9146e236851a852b06a414a4693840e2daa342c2110e4d045e4c481168cf30e441ca8397126911ae36d86d308d5025e26380968cc30d9c25844e789ce2cac0f78af48c9f0b8c0a0432d8ab61c120adc15b0659080605882008697070c1a545af83821c720a8c1bf02a10a6614c85ae8c7f11ec2848e7f13a5188e1e084d303d22f02095c2750255133e26780968c272cfc5ce833d171d161e03c8ee10b0e07e2302c09f10c517be10980de8bbf36841b44097812e09722cfc8c9115e09b43f241f7836207da1f5c07307d509e658f8b0f06722c5209fc279027d162602283268a3b03541144221844219ea1a8cc0d1a920cf469c4093819e024a02bc17500ad0bae28e82eb18c20f4c62e40d386a60d44069457d8ac2137a2b9c6d10aba158c4a4456d8366368a07dc00901f515960d78b2e8a770b3c6ce44938a12124a28ec2eb07c20f5c698451398fa31b462d450f9aa234ac19c8d3e88eb106c23a450782ae0dfa278c54f0aa6133222bc0d504590b0e161845689cf07b40f98c7889a72ec46908c0906722ff225fc367006505be014805102dd12be397873717022e221a0ce0d120a132c1a08f92887f1e043bc82670eed10a60d986f2811b02342f74427801629d20aec15d087e1e8413588d2884b029c05286c0881b04cc201c4030ae51026066844a86ef0d441bb4407915e229413287e4880b378c1e043e98a56155a1e4c73f16790d3636f8aac85b71cac5f8423b8476332a161cdb10551025e0d08096854701ac2b08f5c852b06ac3ad41f7836606b43a5407d80fa28dc3fe41dd9f1633da0e9cb1d192607ac68b4163963e090c56d410f87360cba071c0e3047e08d457640e3961a08c457d407d83ba1ff202cc01302c500ce02c803303a60a3403e858b09e901f603e81d3051a35f409f810f1ab601640198a151e0a134c07183ef12d1074e03e813f021e35f46ad8059006636e40a081d30a5a0a2c3a483270012011c4e9840d0431074e03e813f021e35f402c80331b7205040718047064d045645788c904ce229202cc1d3051a01f40a08e231b7200cc08a817b02fe0a2402c84f5170e37441f48399043212d46ef8e7280b312c402c84091131074e03e800d006607dc5c38db91b9a356c6e882db0432074c27a814101920a5414585331bbe03f40238316852b01f4006803303ee36e427984c3027e043c27a8d7d051e0a8c1f98cb283ef045403e8d5b1afa07dc44a8899112e20d444588910eea389431585dd052a226c1458889111a099c7b44295897a06b43a0888883ef07dc03e81411c46247403e81411b7227420fbc07d027e04046be8d5b022a05046e681f7112a22644458891097a158441a80db0eea1474152862b1126187432f834d063e0a5414585090d890a5644d83c9111107de03e81c103a635f46ad8033022a07dc0a0422588aa392a0fbc21303ee232442188cd03ff38ec3c041f79c4607dc258852b1296037a0fbc29508522a2a0e9c089130d04160238d64812b363c14740599a8e31c41058b928067016404a807d07ca36e40068d5b027e0b0c019810f12ee3e8410c4059820a01f40a08059082a045409f84bf123a225444b87750b8e223a082c07d027e043c04a8213041e074c0fb81c1082a36e408a814101b637342128427044a041427884c10da6380410081ff0c0a1b2c203840509ce22dc2578e110b4214e42b185e304f622ea273c8410b8e20ea203c8a5117e20fc45c88c50e8e38fa202c77f0ef6) (ReplayFast.packedGroup 6 0xca05bc1ab025e16942d3859b023602dc09344019082027c44b42c38586147a1ebc7c301da1f621e5c4bd0af90b3e16784f2878b15cc1d2418d8e5235220b4c18d0c52367c0b44251828e28f206bcac90c56197c2b08251097a268406b437788ee11542ad8dc08653157c34a42c38a72150215bc3db0c3617c46ba89de852b06b414a420188d2080215ac37712a9076e1ed82c283630e1c31f419984de1a22091c1b10c65030e3668c5c8183081c65a40839ba22e1c226407f8f4209ac47d40058186307c1e28bff000a2eec2068b430a6a020c60e82e300fe2b9a041c0c3183e00145dd83c517fe10345a180c10a69001633e8005006501fe0f68bf680db16ac2bc861a800b048c5dd82e115ce0f145ff80c3183e0f6c16f82c70c36307460085f107fe014c6ba8d79056e0ad400281eb179201045a1820f13be2f52002c0c3183e0f145ff83db0c3617d432285f90b0a17c40148297139e2734381864900da0f2c237846d097602bc0d781091dfe1ab45e48005010610bc15581db0c8e01fc27c81988107030c60f83c517fe0a5c4e685a3041e2f54218807e800b030c60f83c517fe0f6c14b8453041e2f541048647168611f4002808282470b8457383c517fe030c60f83db05be0b1c4fd8c1d180217cc0f883ff00a615a461c8f5f17ee09cc1e540c391c2048c57380c30e163072061c31116862eec1e28bff018607c47c3820503b7083c5ea419f83e2014c01387271ab215fc2ed819f035e16d42af8eff1f51048e1708c12818307bc5fb40838602300a002cbf7052e019401489e30d5a00cc2f885f9179235e46bd820f17aa06e4773808306d60b1c60083ff00a60adc1948005068e030460540c3979210740618123057e2ffa061c1eb080201440138f6d0b6a35a40ed85bb0b0635e40328c010186176c0cf82b70aea1c5c2b243c585a6304a091c1eb080201440138f6d0b6a35a40ed85b70ad216ec2c183d71ebe01b409185ef0abe0f1220ecbc9084a2d0c1058c1f06121072212cbc9061610765ff86ad17ed10361878c18877308c40004305998e2e841028c80834b3454682833919e505062e9865c822f258c6024113833a05542c4410d822e0cca061cae70e9a300203bc41d06ce39a4144800d027a05045c384f51ba20684089810d00e61b0416b849709e60e644b081a509861a0c10c8201060a1744783828d001a04f40a080730d8201dc0b283b90186109416240c3858a030c5c6840d1112115445343b982ca0b1421283b911511096592866f047a08c45f18b3517b2082c79c441d86ce193a206c1e103de1b8a205c00d08490f9600681cf0d9d0f864ec89dc864703a40758836860b0f343638200860714cc277411f823e023210ec49b094619aa0fecdd1170e286a0fcc1a10279079600c800903fa18420e5c3e1004e08fc0f681ca8117078418140018002322436b8c4903f2078c0f2808b161907e636b8c4903f216ec2fb821d13f6337210ec2d319c907e60fc8ceb0dae3124182821d0e490c1600681f919d61b5c624830516e627fc67683e5040a32ac799852d059e16bc077853b00c50c160fc8ceb0dae312416a8cdd07c608741888ced040e32ac0448dab17ca0c0c66b41f983f22dcc1878ce685bb021417241f983f21b5c624820b0d3633b20fcc6d7189208741d58cdd05ae2c3207bc039026e03da045c2e319d500060008ceb0816083c655821701162dcc0fc8b0d00660b746768d9d0b2e121a16ec6d71892335c0f6802707ba081c6ac85b51aea17ec1808ce083f3022c5b9800119d6083c65586d7189207e401b864d19da081c16e8b1b19b9022e0008ceb041e32ac36b8c4901162c3416e8cdd03f233b44ef8f8d0b9107e60008ceb1c1e102c6ce85971a05022e0008ceb00ca1c2a000ccd70dae31241918b0d07ae083c6558305040e10c41d585b51aea1aa40fc8b730002022c5018be4860b083c65586d7189233b4182820506222dca1d4c17b08190c161918b0d041e32ac36b8c49075616d46ba85fb19c216dc2b48ced19ae07c41eb8a31145e0c145b9873703f20ea421b8433083e135c20e464d99ae085436b8c49047a1d945f243238dae31241eb820f1956085466b81ef06461d4c11e8be50eca2dcc39b82050e5e16d42db8d750ad207e41d4841f09aa1a7451644d78abe135c3264765844629fc1724753841e32ac36b8c4919ae07bc1918215111208145b9822314fe04d4672432399ae1b5c624803700722dcc5f282050645067e1eb81f1033e0eaa3a6c3d703e2014c393474381e2109a24ec17b0153103424e408b807e05ec36b8c49075616d46ba80a91bfe022c65585fb19c11aa610786a88e6f01e41078caa8e4b0b5466e46d781fe012466e8cd719d619f458681f31c46278c5f285f90b0a0fec66f82c700651aa64ef8caa8d3b04dc672469b861a339a2f7c05103c61c9a2eec5d10122060a2a6c35301891446384853687df01ac444405588ba01521dccc3500990d765cf8c290d390156019851107da0ed41dc83ef00aa0c3417f835d13221cdc19a8d4a86bb044c01982cb00e201cc1ae8d930a9e1c946fb813c8a23153418683ef07da0ed4019807100e6352c288832e8a9b0c341f683ef00660ed44c881528a230bfc186805507721b5c35441539bc6352a02ac0330a220c4418683ed07ca13d41dc815300aa)) (q (ReplayFast.packedGroup 6 0x27ec30d83ac82d70c2c07b408b81ee022c18a8aa705a6022a0a5c2e1032d022e045810d81ee0c3c52e408b81ee022c063c30f154d022e04580c70c2a17f4086408b8296022c6bc85f113c603dc1878027156a28a41f384ed1d61052e17080f7061e25ba086c2e105be065a07bc14b021a03dc1cb839110e6027c3d9414b872e0e44475410d857e009c0c5810d02960a9c0b582b3062d062e08682ef02960a9c013816b1e3a0df418b84891e1d05ae177838905aa0bbc1c380db004e12642a283970322062c29f839102d616a433b8521127904360e78391072e0e4c49b82f70e6219e407b82bb0f6604343658873013e23aa086c39707220bf40868923103624241328a3e839f0e441cb810d12460e4c49b82fd05ea0bdc398867901b6052c153802705f60b2424580cf06f2073c40d8357098a1b84272803905cd073e74484f107ce073c173435787220e5c49d80270932062c29f8d8485f7009c24c8397031614fc1c8836306c2206c6c2893a821b19e40868da08593009c24c8393031614fc1c883571f620d646c9854f03360e044a08d851049065632582c706bd043617e80270b863d2c17d848d1bce065408682c908b2009c19cc28b096106562a483970316065429f839106c20d8c49d881b1e46242217dcec705df0e5c1c98391126d0ace2458a24849b3d142ab8efa8297052c159824d057f0e5c1c98391126e055c1c48182849b26ec1cb839110e603b412642b381ee0bec18382b3151a0bbc30385fd01160afc53b42d5872e0e4443942b3860e0b5c4b741cb8a62162a0a5c0f702960afc15981cb13b50ace15f82cb12be0f4c1cb839103e222f2126c397072224220a5c027072e0e4c1c8814b149a0b4c17d8307126e19e423d89891e9624ac4918a21043624220a5c24d05660ce430185bd05aa052c532433981160ce216ac24d067209340138e2113b6082c1ee872f03da28d2159c24d05aa0acc53242d5849a2984158814b82960bfc52842b394c20ac430185bd07a2072c4ed820b0e5e07bc51a424d86120bec16a82d7032e180c2ff85bd0c120bbc548896515260e2c02489e0832f0ac4045897281ef065c07b41cb9c42009a063c485018e09320cbc99b032e0b844a6419793360b7c4d189e30be235e4045819681ef072c4c74027856603dc01381cb85a6266a07bc30b004f0f7c07b82b3004e2a9c4cf804113da072c2da8d7901160b1c53b41cb839628fa1efc0f7154e0b844b743ad85c2254a19cc2e312bd065e163899281ef0acc0cb8027061e0bf44d3898f132e3eb430585bd067e25f41598027067226644cd80cf01ee26fc4c040f78566009c0bf898b01ee072c4a64395819e26fa159c197004e0acc1d682d305be0b1c1708a4d071e29844af839507e10eb60cb8aaf05660eb41ef82d515550f7e39f8a6087a70afc1648a60875b0acc52c82bf05ae29cc4b582b10c0616f402489e90717082c1d542b3832e00bc2a583ad07162abc53982b30a810e2e2a5802707be065c1ca82e107a629f44ba838b14890f4e1ef8f53005e15042f88d79056229b417e8a76875b152c017819707a60b7c1708a7b157e25cc2a083ad01150f4e01383df1ea60f4a2a5c02707be3d4c16383d3954e0bf45444197804e0c240cb83d286eb0dd42a6419787be113c17f830d032e3d4c54643d394b2009c1ca82df058e0b845308a4d12be0f4c1f8c38b14690ace1d682b0837b06f44a981f313e106f60f781ed12e5065e2a583970316065c29f83910f66196449c414b8bfe18241774027829627d40138ac506220c2417f89ab14d22a5c1f18f528297009c5628dfd13560bfc1cb839111d60e4c49b83f1037a0c3438787b302ae027c4394027804e2a5c17e8aba804f009c4fa814b14d20f6c7a980411355052e15f8a81029625e41598d790be20b5c5348565141626aa2b2c027008227d2159c2b10ae9052e1cb839500a60acc2ff86090aca052c4d54565872e0e5402982b31af217c42ff860900460bc454b854105f629a22a0c3db0551009e2b4857914d2009c5408a790115009e01389ab0af229a42b4853503e20b245604027804e16d46bd814b9f5a1592045c397072a052a013c569004e0f740458d5903da2922045c3dd040e150450c803f041e0014504808b149115e62b4802707ba15ec4d582d500862b040f885790b6a15046ac457985aa2b041cb85788af715ec16a8ac08af7082c2b48397075616d42bccd791e2a0afc540456992f215a42bac2e3158115a64bc856913560b5c5348af713fe07bc52445698ad20b5c534456985da15961808a9685db0e5c1c9842f05da35ec2f889fa8a83081c50c872d1575146e03980710d961b22237cb0f1f0e2bba1fec46f1d32385424085a10b620ff428d453b965a31f43a68d3489af1c7c14242c5858a2e34118866d17b9128e2508d18893714ac06f44978e7208241058ba688fb202423e8005046e000223ec2390ddd0f8623e86b0818727741f080c2890f121c0f081ef194d11f623e81e103de2d6a243cc7f03d230b223ecb5303d22d12236c2d70df911a62bd80ba88a708cc000444d846208f45f0415b8032399c259815b05f110de11f80048867002431e41b5836a10dc0888c970aa210cc1b38e68886f085c19b443392ae10220d4c1a91d19023604689c8884b0444007441d87b63c042fd440d80ca) (q (ReplayFast.packedGroup 6 0x5161588280816f01ac05b40e184e607fa029c37d070e1dd41be836b06b622540d686d50db2226c2ae8e9f0c4e18a4316860d1b3e18dc08d888901c21afc25380ed1b8e150c34f8e53031e051404e80bd111e0c6c18e8f0300a639d21bec35b1126052444a837d112d06ee0dd81930add0df62b18e1101da22221bcc52907190d660cd84031bf50d5e258800081270064049420582f209841e382350dd106463208205040e082c5b340f39d2a2412078c0f101e606440ba80b301890b9e173825e86a714ec6a84151842a183c0a8433782e6256401942cf89860b3a198c1a106a50c9e362837e864b05841c24323890e1a3a069c0d30e690c661e084d303de293a18ac65b04aa07ea185c28d05120bee225822f076a3d1216ec23504822ea202bc0570539095e12b80c483d3009c16e81ef03d22e9216ecbb703c22f1a143c005000208cc23e42618de205e416e8b5482b300340ac80730d0a0a1a0ffc1ff119105b62148e9f031e05b431441ff9132233413081ff10850be60ac8dcc84c3233417c88990a7a1e020b4c26102d20e7a17cc28d11a10bde0d68455044a150c21e42f5831e005a178c241047e2ee20b9c0a50d9205cc3a183e485df0abc2f6881c85db2414173ce0d0996298a102cb9b040a330216ec235168d097629584ab08d507062a7890f08120972016c1c105fa00b20e0c2d700460b4c5794023838227e45788023169500b616e8b85005a316a16ec0350d69037e37a80de8587130c2794129830a1b0c22386b907fe284a07bc12901ed0a8616182dd0542081465842a185ce0b7462741a388da0b9c4ea802703460cfc15041a38396068a11dc23b19f10b9e47081a285bb0c340d142c383460c345bc41a39352068c732847e8347068c16189c285a3388c4d441a393520cfc71181a2858701244d441bf891a056c25a4059837e116c02c41bf842e104438d4059842e06fc22e83cd0a0a1d1410b839b051a0c34145805905fe3c72010c3990041087e0888a2283f339a40fc8a3a82b301c40398158825305e45b7404d881a2c5c16b82d11a1a33c4026840d162e04a471e8c4d006a083c6578571043e0c0420e8cfe843f0b44026840d162e04a471e820f195e34346788c4d07c600d410f8b76825304a4626840d162e0b8c34682d11a1a0b5c678853505862dda168c30d1a110b0e1878d08834b06940bc8512857f05d4062429792ce04e2140c4970e722ee41028bd28053090c1158028833f315458f8cfd033e34620fdc0df0502112a0dcc0af031905e611f83b881432f445da8207182d02062138d810c21017635e86b680530b4c6874027804e0afc5f34027804e2fd41868bf0804f2fc4013830f166d009e16a8bf3005e02641ed844f054e0a5c4db805d13c600a42f885f90bea00146ba8d690b1a1914168820f179a068c0dc843100f205e40fd80151de202040d5802680bb2b6c02e867d0585017602e8bf105fa2faa02ecadb00ba0b2c5f4405d80f600bc1ed85411e7217c42fc8d7b0b1a3c0c17880a102920c6402e42d585c61c2a168cd95177d0b0e5d5820b05862fd2164c2e11cd10b0e102804b179900a67328bab17ce07c40148bcd064a2fd429a82c3166d00a67328bab00ca00a45fa8033007f3b7c274896c805300a42a08e49007d0b0e1878bf0857f0b4c5f7427f892a09fc20941c1805e00a401a8aca82c70704115816283832bbc4c28ad48363042476840b58b3216746cf811b016904ee2ad813b0cbe0b0c26e86750a8e11c209dc55b0ca219cc757413585a21aca04ac0390c0236ac53f82dc812320dc4448777114e22a40b888a280970254109820f06221104184821101220c9418680c505fe04ec0f2828908f60a141aa803b05c2012c19383648097012c09a80f8827711041848095061a04ec04882110622274c004828f0312060a09dc44101220844062828b13a600241098ddf0a5a0e0c38d835500760c940c48364812b084c22083090422070402a845f05fe0c340d88531099a00ec6a5400f801e04f40d08e69027637b41de8733081e104470784f309220d4429780950719003e02d813702620034007805b007204dc00682bf042a272215fc0390c790aee6618b9d040a31f213dc6270c5a178c08d8ecf04f50ace46888b504ce22a2158c32307ad08e65d9833f18ed08ae11e8436839f084c225821101a9070e0448ea6825b158403582750259056e298815a826b1c4c09a804a82b716cc29981cf03860c5c1458533091a08bc683815a83871234145822b0a560fcc0e183370965070e24683f303861b1a0e7c28b091a0a34213822e82b7006417c84430766056a0dec5911c49065e00686c6832304c40998032804f009c1fe418d804e16b20c5c0270aed05ae013863482970cc476a832e821b183c0ef40f79a2a313c11c8cd0818f0634606408b8e12286a013c027011603dc1878a76811703dc16380c6807f081c1d54027804e031c07b4027811605ac01f8a5501ee009c0868a8502960bb47a189e4829703dc1888aa0821b0c0407b403f82d60434170818b0296009c24580f7096613b4521819712e6180c014858503223bf41fd8121138e00fc76b419181ee366c0de418b8296009c245841507aa0ffc1588d790c760b84259818b09aa107c0de89d71ebe256a0c5cd9b01ed052e01383cf07ce0fd40a58d790be2) (ReplayFast.packedGroup 6 0x37b46e88ed302b60a3426a80cf01e603e416b82c5171a0d7461c800881e714cc25484ab09e60b0c6e880f300060f9c7008018819f033c79a40f3800612ac0f6828d006e3a9c6c0897e81c70b545c340df90061e6c48980e901a3027c2b182f4819f13144e281ec818f0444079409381d6048a048c0a702e501f620581c280b30a34515405582420792025c1d5047d00fe0d68168806315440e0401b837a006a011c09d10e2027c3d64021819212dc0fd818704ad007e01089b111c20084001844f00960c4418682df05c2008c066830b006203e41b3813305f22ba405a801f007e117422d828b0bce3a3a01fcf95057500c604e80210046033400182e105be238422783d105f22ba2011c30905fe0c34010822106c90086001803100420b4c16f82e106220c3417f88e1004600fc1b084230e12037c50a8919034a139c26a82eb089e007c1d3403f80620084001831105c2238416f82ff061a0b1c02c8055052e0a3c23d803e80ab0c34188800305a60da46d0870d00960bac02a82a10dbe1cac0cf405580060da46d0807c807f03dc27380908043000c1268217004100c6001803f00060b8423688e100060b7c57480b5089e0c441e8804b0542007c0bc80e3072e08d41828c610d5a30ba00fc8a10eee15b445240038e7e00cc1fb804b05fe0c3423681cb0062015c00183bd0572033a001c46d061a00c401c82cb0006007c6d0871900ae024c30885531d1100c60e580c6803f0c4402a830d039613d40018031064e0f8c0af819b033a35cc0ab801f08b613ac1e3825900fa068a018c30d08da072c063830d08da072c7968d4a8013316452980308007000c004822d04520a2c50a40b39bda3734086400981a2033409e89910065000e059803300120bec00183c3076a12341ee830d055a00e40634003816600cc4c8822f0516000c16a84591d49000e059803305f632f40c38057000627ba17dc0b30066264417cc217062902ce6ad8111027a01cc06680b3018a0f6417c805905f50bd617a865487d708ac65b824117590a7e244829e87cf0b5c18b421b986208245a341c984e2106c1948547091d035e06b86670f520f9c3e087bb0ac212f426f84a50f45035e3dd85e10f520f9c3e080d70ec21e8c02683630f6a129474081c9043619943b9862f06e1035e3e087bb0f52035c3c1421b85121e8c10d87b087cf1f041358782801b00341f542f9801a0be209fc00d027d024e0068092866f003419b4173801a05ca06fc00d01bd0f960068424822f003408b43e3801a1c3a1efc00d099d025e006809687bb00342ac43d7801a14320f6c00d0da5079e1eb81e703da2e921ebcac315a903060608c5487ab31540f88d1887030b54574437d8e460df41c042f3808a050a155c07b1dca059421785f10bea35ec32282f305560dac7a343c7945a013214ec3c7053a1bda1e9c68100650f463ba888f0ada22521e7c23f079b155c78643b986ce0132125c2e1009904c61258a9c811b09f40e74075807207fc03a8b8703fa04c400c8211011903f602380fc875b03b423440a389fe028a14bc0f1052d0eae0668314874f143c28989c1074d0e6e3cf894f01390e5e1868c448727071c0768bb2805300a40134239861e11ea08ece0d04b6047201ec23918b1000e01e800280c738140318510863b03e418e80268723282c30d8ace8717225422a88ca823f047c14243758a2a306a19ac37506690e1616a845884bb0b54279405d8d6e017435d414384ba3cfa03cc0790286277a1c1c3991f39048e2538eed0245093621d83ed04990e063488c5286fb08f41188be286470c941c64011958e2222004c011001201d218ecf6301d203ac431415388ce157c23c40cf82a6352c06780c685bb0ba438342cf81f2317c01342bd8a72150c23c425d81e235b2082c42101e204120f9ce250c5a046c0d9867f03e6171a10cc79504d21d420f5c80504d223ea0f2c29503ee26720cccc2b0416184a094c0f90e02009a065c273009903060608d1a80df07ac03740c387ea3cf205fc8951112226c742888c816b231c44b80b50fce02fc45381230c52367c3bf8e85018622ec14488408187027c77a40bf919e0a3442088c70efe0a2c45d84011ee502d605a8841051a233c05a8841118e1dfc14488bb09fe170403b81fe816b229c3bf81ab118e0e7c316811b0c52367c0768671112d020e035819901ce02d201ac1471c6100b623385631d2d007e0398071001a1b0405f813c80330d9c01980730e820d9c01981b500e200b40068b8709ea184400c851b003d00b670781fc803f01cc1b38b870102374416786b300e20b8c5c382d7001a0af40398077006a1b0400f813d019600b201ac20103ca0974147402d9ba239940da800d09aa01942e18e6105ca0564108828f0a321b6c2988bed0856020c0618129030a00d401640c386b6086419180c30cd20f8210cc88b111a224c44487471f3d01de0788076811b0034046821880af00e402b8074853b0f1c1058692850f0afc14e41db86c60cca07ec0cd1d6a03c407e409d813a0d6c4778289051a237c4748e8511ed027604e88f70f1e06ac477839f0c52367c14388de813b23bc74f86290c6e18ac30c855d0f1e237c07684a70d7e1a7c729834509f602740ed42879e9e3d42136c26d035108fe23e8287047e0b7208cc82f02321fe218dc67d0065)))) (q (q (ReplayFast.packedGroup 6 0x3e403f80e502fa04141b4835f055e17b40e487de820b0a9c00f8d4f053600bc17e8d37143e163477240f5894a06cc1d0862b0c320d0c18f865f00f2189c30684d5015a204c07a8823147209c44d740f585de0d7a072cd49032a0da206ec41b0fd502b603f84a5051a1f443a584db08361f0a03fc1ad06e218a46cf8f4f015a01fc3aa40ad894a03b426a816501f20ce4002407f9032205423380f50fb901e613383ca805712ec7924017802e037470840179c4a18a46cf81b300f2039470a4011802e01fc08287851c4a18a431b80ad06b6158c146828911c6235427f85230b8211443d08077002e222403f81050f0a3894316811b0c56166c0d980ad0fda004473180b904f6064c2c3802b024d042e146835a815b062c0c187a100fe06b40828dc30c5618740b28017033204d40da88d9015a234c08583af051e0c7c19288da8333005c3c2807f020a158c3f683ef1cb5062e03f8105002e1e1444481f311ad02b60c187a100fe06b40828dc30c4e188400b801f019e00240a786eb0516236c46c865311a9019e03380ac830701fc0d681051b8618b431c80170f0a1bec37c8889083611d419484db08ca118c24f821c82d712f4135841b1305055e21684fd0a0219aa082c017013902ee1908348802f01fc00b80bb05ee041471d87a2820b02ec00b807f020a119c71d87771c9e105420d87a1019e03ca082ce3b0f3102ee00b816507361e7c03f816d0872247c0a3828b1205005e00b879f0f321d9c233828d05121e8c3cb84ff06ed005e03f81b30176005c432885d08ce04141c3822510d1041603f88650366007c082814f10d20a3c22a82dd08f5053e00486ec820b219403f87a10dfe20da00bc07f051a005c0d78017029e026403f8157003e0e240c1810505d200b2082c37f020a0c5a0a7c017051a01fc0d9832d0331005e0ab8289051a01fc481890b123e0e242ae80af09fe06cc1d280171b6a0264104819b04f6201c03580b4817701fc0d980bb02d60a340c589031216244c48f84ff029e02bc2ae86331d76189c00b82091d65062e03f818b035f14f4486418b88ce06bc32b818b08ee24520d7cab700fd062e233807f0ac617a432b84771d7e241c4908209033105ae03f81b30176007c147886510ba218442d856308ce140c14888370316195c0b584790d2e12e420a87a1060607920c5cab710c902ee144828b10ca21844bd886880ff08840d780bb114a01fc195880501e20b247c940bb91ba245c05d891b0f3a218c0c581ab065a24220d7c8dd122e02ec48d82210f3a06bc480828903162294116820c835f237448b80bb123611542ad81eb035e164c32b8ebf121107ae05d88a504ee0a3c1108077070a07aa0d7c79d045a0d9c40281af0451083610680b8845b22943ce806500d600cc1b38804841b11542c785930b96195c10681ef153502ee46e879d051a218c0c581ab0b02051c05d80cf006601946f940bb8b022374452879d04420a3443181ab0316245c00f87a100fe0cac20d88050dca02ec05c80ab00ca0f643188f931ab6083c1ac8e2305be1b0a114c67f1211088612580150f3a0884402806b1149088648b83b90f42157c1258f89122212ec452841b09c6198c31c8153121108662a7825c837f06fc52541fb840a0a820d0c1a1042a097a0f6ce0d120a056c70241e5801214420e6c53709260d9201ec2d7039a0b8433e803c83ab2edc1208c80839b092c17081cd05ae08ac50b81ef09b230e469441cd84960b8411584f50f41070620d84a281b313542cf827501b106f62af8f5c8377249c134882e83631d7c13487a68347277c6cb8a0a833f220c04f87bc833b26a411e8280833703c40c1409b813a1fe43fa841b0366026a0ccc91f0f46246c127890c832f1f5422a87d0831718143ce417b815e165434b417981d620c20b4c16902e70edc33241699d720f2c456415f851a07fc05a8267022a10fc41c8e3b111504a60578e62817b08ac1788c82815b02b405e4123860208e2087c24b0029043617080028207090c0134015802a11b45874015802a2c741868b18802b005471182a7020600540bd80a90065040e0818acf15de0e0429a4015854e009c00a830f1631005600a8acf161e00bc1ed833f0676013458f8b151632122c15485f11af235ec0868347069e2c442e7820f15f90436197837306d61b9c5894015959e2c3c1ed8b05021a2c7c087839106762c542458b19041217e42c685bd002a03b455c81cd15dd043e013810d163e2c1456782090e16388457781030d1611ba086cacf160a2c640918027021e04345774123867e2c3a087c499072a09e2081c103159d04364ef86251aea190c253871482072c3c01783db055217c46ba89df041e2c12079c00909e9026e4d28dc30a8e1bca03cce250c5218dc6cf86270bc6157414885231d8a051c71984ff0bd6026c2908481020601e40c540e3801236f203cc0ad00f1037e0cc8c171a820cf46a940cf851a0d9c00f8063019e004446e87ed0f0a0d6c0dd809c80c7002403140cf85be0024146836701f20d8400f85b909de108c25c80df01c6027c42f87c7019e218a071c12904321dda06fc361003e0024169830f095e1bb408740cf86ce07dc1cf862b0c3a00240d886ed10c2037c46d4009801200cc1f484ab0952065a004c2e101c60b5425584a90a66283c27984c70586) (q (ReplayFast.packedGroup 6 0x1f94000801d02f6206a01fc363052a0d8401d8059011200fc07483a10c56166c136808701a226543514087816a04ac3d2403f83fe021c0dd819f007d02260038cbc810f07fc2b180e91c1218ac2cd80d1036206a43d340838106004202cc36300b200ec18e405986c60d840038cbd01b224942cf403b8512021c4008213039e0044146808908920f3c04380070112080414283b307760a2440082110426073c6ef801101e205fc0ba82bf01923ad41eb8355007601640d240898512021c4008203011203c407d4089839e00441468007047e17743308dcb06c213a412d811e810f004414480870112029c71181d11ade0ed4005822f0153028415040a781120044043801f13520a74120828102fe0642050c01f00be001411a8b35179608245f1408985aa021c146801f000e0b84732838108e601743618d951ad218ec16384b1088e13542368ed90309021e146801f00da01040508181010e1b4410980890d4e0f3410140a5869a2e2a04bc0011c760072045c2d3062d018600f8be31752082c59a405f8482114a023c0cd1c8a1472022c0bd18a6040c68d404389ea2e1c1c14013803e001c58181d2800f0044003820f003e010c022870d13520a04119824100260a7410a8a3a808b011400380470cfa399407f8f930b72023c2ef40478022001c107801f008626a414082330482004c14e848d04a6061c10a80c4808b083c00f804306362472009c19d04360df2003c007002600e40194013800e083c00f80430026011c030849100be0112030c043041e007c71189a90022050c102405f9cce372c0a18e7307bd011e10c81a7070a01160ef8ded10ce018409f8286800f083c0218013000e01140238143012e077c1d881a7053e385a023c045003e010c0098047062e0d9c70f4045803e010c009820f00be011402383171b96085c054405f842a0622003c00700be0622021c30f011601b4021849d0026085c10a80d3016605dc14680a5014e141c5068150816701b455882e1051e0024295849b0e921344060407f840e08c411e8bca8087010c04582d51b2201e401981fd042e00dc111839914fe39a40598413076212b2021c2d3008629fc0198337001e01fa045c04100f2085404580cd847e004202dc7cf04ea21fa009c05b0cfa023c3858012811f0854045c0d505f1004e02d867d0066388c73282fd042e0124066808b0026023a066c05b0cfa00cc711870d1b4203067c98368811f0ad41b2405b85fe083c18082fd0321003602d8f67011e0032054c0791352004405480cd040902b6008832b01c102a64d48011062a0812050c08700820a3403c806d03020044050867b015208cc11e8c4481532f7c1188bb4814312c4274818100220b4c6f2823d04622f7c7a48ee303420352043c04103020044169807900da08fc33d836480f301e4300407f899200ca03cc0f10e86355a036c07f00da0a24054406d808201fc14482e100da0b7c0088427051619840e58087004e048c05081e706ea09bc1388263000201e408c87ef05f2139c1bc8d0281430b7c169838d17f630545da8ae30d5a3e1c5e2820f0141021e03f828905c201b414582df010e0c3c27340878cc20ac2036c07f05a60044144828b0096109c11f82f9003e0c4c0b1808700da0e0418980ad03ba0cfc06040ad824a08ac1f5824102de30ba036c163004e08ac1f581e7174a1ab403681d5059a2eba043c28906b600441458427047e0be40768027000a079c253889a80ff01fc0aa80871d4e00ca03fc03300fe0a2c14486811bc2021406282e50962004433e823f007a03bc10f407f851200cc1e981c3003101e60cb801d1c7620b40b8882480030004418809d00f21f4400e816d105101e60008831002201e427f8289103101e600088311052157400e81b31cd62512000c82900f200044174079803a20a40d9801f0012053c413828d05161f4440c801101f20b3c62f8e77046a0012000c001002100763ae875b0ac600743a580790eb238243148d9f052a05246e3801080f301e43b0850900221d6c00f801d0e9601fc071875e80f31d3c00e874b0eb60bdc3ae401d851a1d843ad801d0c523c7a00ec637051a1d84008875b05121d5427f89448003129426a80ad000201e400e831f0666039407a810510423894315865f01b90416252800100f2007418f84d5015a0ccc072861e81eb187c3ab40e584660a341ab401d80f2000405684d5003903767d784e0803b0da406d828d09620074183835080f30004056807f094a07dc3e68a3904e20ac2000c07f094a0374000874b0fa2389431586270cbe183403c87c906be0abc2f687ca80030a3400040dd80020a34000807f094a1d2c3e88e250c56197c03c87c905162a3a000c07f094a03d408286290c5a18dc31c80010faa1f44343835a8003039400082890cf5000625280f5020a18ac32f84d5096202b400082330e76138406e817881cb1584252819501ca099c0b983ca820b06cc71286331061039603f87c910263a14144880a815b02b407280f58ec212942b0875d073a18a431686370c721a1c3a740e5894a06cc1d0862b0cbe01e4072880f0c320d0c18f819501ca06cc2528821147209c405a40e5894a06cc1d0862b0cbe01e407a853d0fde03d429e84a503660e84315861906860c7c31686390c4e183432f85610c2e135405684b1000a) (ReplayFast.packedGroup 6 0x24c39e8107128a0d1427c8a0b0a6a17c412385cd044d00ae00880071c1a044406382e702b604e4213867d005500f600880e704e600b2017c0cb002100b60268021004d00a60358e2d1cc50086017801f01e200141ad8367075204dc00880db05be0b4c01682fd1b960e3c01080290dbe0e1c25288f111da1c741524029803e346c67c8b7f1a0200a41c840219b96007c0788e2300a605741fc8ae9041e085410b8021022d00b616f802f003e00141d4813701160ba401e8e2109ce027444a8775005a223a01ec2df058e00f4017801f0752022c078843306f500f60178367000a04dc09086610dbe388c1a9402f81f20a2407c828d000a00bc36f84b105c20b7c7118a2d002a0f5405f402f81f20a3400282e105be0a2470f802f0b72388427380be806b1fd43c6826f00d60052017ce1f000a0b8416f8e2301f20a24747828d1df2004407b85bf03be2ba405f402185820082014c5f90b1a00bc1554025845600a2011c62d0236019c31c86270c42142c1b680bb057a140421a8419082e0a641908e250c5a046c03386390c4e18842b1867f1d8600b475f806900f6055c285836f029a15aa00bc2e30079004e0a3855b0746005a002c00500460484009806d00760a2c08780110cc200d4150827d009603fc024802704760764012801f000e04c42fc8585007e3254028806e807f009c19f823a806b004c002806d003e00d404682d0800b008c009803b051600fc1c68161000a1c4c020821112b90106002801300460a2c330812100da007c00382e1011a0bcc07e89bd08e601740c2831302dd001601d801300460a2c01f838d0cc20b8400281db064900160088007047e017c07f8049000a08d45f08bbd17b21ab456c403f8026008c1458661002201b401f82e100823e4c722804700be001411a8bde808f0044046845700560ed402481be8083004c036801f006a02341798190806b004c011828b0cc200d438982110022388c02d40358022044c141805a804700fc01183688057007c14e8281048226a2011c01300da00fc01d801f000e0b8414580f9004600ac13e80c3137a0512015c013051600ec01f806d004613a400f8007023a047c4ae838d1cca0642011c0f90022008c11f80ff009213bc260802b071a257419182110e6500ae1b282db0e660844050402381f2007c199832306ca012406f4013807e00ec00f8023002600d401580cf00c603e4187804105b201242dc84230aaa0332020c0f9003e0104199823f029e052a020c3c10456293c07f88010b721b74050402b802600aa01ac013004600fc00483688027008c1b380410022004c01a8563007e007c00382e10a6607b47328499000e0e040ff815f02d101061b3803f05c2010402a8f93008d0156008803b000e10cc09982e71d1e135c02d40419c46200400882e11f261b7402080a8806b008c170803500aa016202dc01f019a01e40fd4059807e001c17080b50a2e007c00380491c4603fc0e88d6f039a391431183b500160cd202ac007016a39941c04035807e0da400080230076033c167826f016900ae01f83688047004c01d802306ce15cc0158055110a1efc499809f00690156170801300460d9c015857300aa01643e087b1028e384c06d8f9301ad016604f801b031e38c202ac03b0ee6221c0d988450dfe21e2015c03b0056015429e87690ee213fc24f83be80ab11540d68e3b0d4a149424f87ae805700ac74f86290c6e05b43de80a30f5900ae43888830ede13fc2e04023802600ec0fb802b0c6615743148d9f0c6e015405a800100461dbc43a80591eb9015622a82931b461eac71d886e805701542b1802b108a1dcc3ea848310f1015644287bf1266027c7b9402b8ac6382471d80970c5211143d840239dea03a470a802280270154015801312861edc05a8367013e000407480b680270154015808705c2016c041845505be004a043c1ab052a0d9c3dc40838056015401d8083010e0a2c0088089014e1ee4497893b028e02bc1d640a780aa00fc00f836700c6207c40b83871c7e2092044c09f1ba60d9c00e4087905a0d9c4a340838056015401d808302421ee43dd80cf04de0c7202dc02b00aa00fc0ff877d117e1d1c02d8367013e232c3f28109051622e445e8291028e06e2015c055010e00ac05a874700b500ae0438055007e004413884a10056115420d813a805724fc3db80ed0056027c788812e810f015404387b7016a027c00881c704e203b425282491eee175a043c08700aa004420d81c704e203b4252814109c1021e04384d500aa00fc00382e10efa22fc3f288cb0e8e027c25d801101da12940448d6b0cca16a40b38147051622e2044c3410229021e26a803f1e31016e3be809f065a22f202cc00100d61dba02ac03f007620fc43d80550f9e0d9c43f805904e2004202cc03b10fa106c2af85e50cc618e40a9887280ab00ec3b6887d007e21ec41f82e100d6361c43f810f007621f441f801f000e09bc067888108aa004c07f8b7c807f00ec1b08363007e016402a876d107e016c035810e80ab00ec1b08363007e016402a8087016a220c43a82a30edd021e043883b10ee04b43b540879b8618b408d862b0baa368c04381ff0ec63b0c10586990021021e6e1862d02361bfc094877080b300043e787d303ee1f0c37f87ca807f0d8c1b08295007e007404f80971056))) (q (ReplayFast.packedGroup 6 0x7413780128003000c00b8001000a001c008800909aa00cc125826704e2004c038800d051a0a2c41c82ed1cd1003600982b307ca2112004c003002e0004002800700220024019824b00e2002c0ff8263001a0a34145886d0056073c706400d910e0f94494400b80060014019807305aa01dc00c80f30095002600180170002001400880330026092c131826f001220cc14687d280130004001800505aa116407988128003000c002801100120004019800f016900060048003002e00140088001006602d4125807104c6002c03b83e5124d002e16a800a80030024001800500220004019801304de092a005c88308b221aa004c003000a007c22a80330cfa0022001c00b00221dd40018033001a1e44007c27104950036019877500220b54125845904c61e1a001c00b0eea1e3404e801100061e4c146835b001a1e44138841b140d003600580030f260a341ad809d0f1a158c008828b06ce1e24128801c8007002c3ba809d002200343c882710836128417084e10cce171400181d7070203fc73281c0801b002c3ba878d00220b5435983670f160074084826f1d91002e007800b003e00440108033049628b40ae80230e3a02747348079006619f40328009003615bc7ae80ab08da0b8c1ec80c9164a003400a402391e209c444a4021801e002c04e801100420b840138f9302ba00b40148e250c56197c011809d11f2009444d402991e6008e14680ed06b5003e005801105aa003c01980f308b2092c44d826311cd003e16a801f0d66002c04e801105c20d9c009803503663894315862d0b36046c00786af0d561fec3f8814f0216008c3f9400f81d600a2005c00b001e19f402481d11cca388c01983b5004e3e4c09c833102ba0f02007c00b0a32003c019824b145a05740388e6902220f9401c803102b20a3a007c02105c2009c3308f930dbe05740074027802628b4087806b0135002e013867d097e009c07f85190086004401380ff0d6601240108d6f03a2399400583b50b722a0c20240278a32009c0da836700ee08641478033003205641088704804f0b54008802708b200cc541824a804f0b5404e801100420b842538013006a0e047458217042a13dc069846d0aae0c62012c16b11cd00566b880148007000c0fa401b80062d3a00ac00318cd003e0018c54801331d4001c0030036004c0908011004200240128027058e00143a6800e8007000c00a8033001300440108008802b000c0f781f10029002600482d50075009e01280090006005411e8ad8804b08c411b8026801f00245ed823d199900260048011001e000c012802100650026246800f1482002472c400f801e008400d400f800600cc007848d030e056c00181c50cc2004c1c0827f04a609540d080c4801f003c00dc0030065003e00783110036000c16f808f0d15006e0e28313001e026400180b50026001409081db112a1dd456e801b009e1c9a007c01f005e000c0078037008e2c6a01bc003038a058c115804503c6009c1218b7f192a0adc1078cb4801f003c0028f86805f00440e2822b020632da007c3c90a6a1c82001c065021e0b84017803d000600dc0788039001e00440ff8267016a3834455843f037a22ba01cc0390285000e01e801100ca043c11e823105c2000c0e2822b006e39a40fc813d02ba0df4030807d00fd00f6170802f09aa0b5401e803700e201d201ec2d505c213d40798219006e01dc14781f902b100ee0e2844d0a4d00de009802f802200dc03282e1021e07bc118823d005e08ac16a81f917c100be017803705ae0044032810f03de078411880730076050c11882d5190d00ee0868217041e0b8c1d58ca919b62dc40d18ce8806f015c0088065006e08f408740378022264403281c5021e07bc11882d503d20be45f0402f80ca043c4ac82e101220b8c0f081ef05c2003c6514013806e00fc44a8005002600bc0ff4013807e225400280b5007a0e2c009883f0076156c01b82d50022116425380eb115e101c14488b9131a09142ec851e807f00ec01b803f0eea00440db80b4807f00ec009803d007e0d6c14480be807f14f405a403b807a004c42280371136004401d803305c6092c056826508b222d2009c03d00261e0c00b889a8027004c3be80b505ee1dd2009c037016a005c44a86d50db2004c05a8e250c5218dc31586190baa166c00886a101ce00fa01ec28d006e010402881ff015a00dc026803d000a0d6a028c01f00c501060208053000a0b540794041856203e401b80ad004d00de3f2801d016a00dc3eb828d0a7a1faa01bc01d0f861f5c00bc0470cfa027c003801f0356014401b82cb05c6005c22a832d07c202945ae40178082005c465809f006e0b8c33e800707c100de028804100ca005c04f81ab02ca01b401b8ea70e22021402a8931127a0a440a380af031a04040624055813e02e42c98657000e059423b846101010146032809f0172163c6cf8041000e06ac028806d1c6624b2028c67d05c60f8405a404180ca005c04f81ab0172046c31683c5002e059402080730032012e342828e80830b54032809f0cfa001c0b2868107c226cc05a40178082027c0b280470516005c008867d00f200e4130808d1d1e00ac2b34047800a00ca020ce65000a027c020853317250106002816507a6001401980110012001404a8e6904960e4c0af403f894e) (q (ReplayFast.packedGroup 1 0x39a470683d900e601c40064009800600140268003000a000400380110012002c01981ff00e601c413187a71cd238341ec800d81620d2a004c0010022) (ReplayFast.packedGroup 0 0x180050012013400180050002001c008827304ce09c400e87790066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21644 : (runProg 6 (evenMask 217) (s21644,get4 s21644 0) p21644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h46 h84 h86 h88 h90 h94 h96 h100 h102 h104 h106
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u87 := (R (R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88) u120 120)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u23 := (R u87 Z1129 87)
  have good : Claims4 f s21644 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4973 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1065 87),Z6272,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u49 Z2598 49),Z7144,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3649⟩,⟨⟨(R u1 Z212 1),(R Z5189 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u94 Z1480 94),Z6599,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2921 49),Z7291,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3885⟩,⟨⟨Z512,(R (R Z5528 u90 90) u112 112),Z512,Z512⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6776,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z3136 63),(R Z7666 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4268 u86 86)⟩,⟨⟨(R u94 Z717 94),Z6035,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2344,Z6995,Z2344,Z2344⟩,Z3355,(R (R Z4782 u72 72) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5044 u120 120),Z35,Z35⟩,⟨Z1242,Z6415,Z1242,Z1242⟩,⟨(R Z2672 u36 36),Z7173,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3733⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5227 u84 84) u90 90) u103 103),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6667,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2978,Z7387,Z2978,Z2978⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z565,(R Z5586 u90 90),Z565,Z565⟩,⟨(R u42 Z2084 42),Z6842,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z3200 u30 30) u46 46),Z7756,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,(R Z4454 u112 112)⟩,⟨⟨(R u79 Z751 79),(R Z6088 u46 46),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2477 u44 44) u46 46),Z7035,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3451,(R (R Z4824 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5070 u84 84) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1304,(R (R Z6480 u46 46) u92 92),Z1304,Z1304⟩,⟨(R u113 Z2733 113),(R Z7215 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3800⟩,⟨⟨Z406,(R Z5301 u84 84),Z406,Z406⟩,⟨(R u100 Z1846 100),Z6707,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z3045 127),(R Z7484 u46 46),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5864 u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u46 46),Z6899,(R (R (R u42 Z2157 42) u44 44) u46 46),(R (R (R u42 Z2157 42) u44 44) u46 46)⟩,⟨(R u63 Z3237 63),(R Z7838 u46 46),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4712 u112 112) u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6140,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 Z2533 113),Z7058,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505,(R Z4903 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5110 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1393 u95 95),Z6559,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2806,Z7256,Z2806,Z2806⟩,Z3861⟩,⟨⟨Z465,(R (R Z5338 u86 86) u90 90),Z465,Z465⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z6743 u44 44),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z3095 u44 44),Z7611,(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4204 u84 84)⟩,⟨⟨(R u79 Z660 79),Z5992,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z2276 100),Z6936,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u63 Z3270 63),(R Z4750 u72 72)⟩,⟨⟨Z972,Z6203,Z972,Z972⟩,⟨(R u49 Z2550 49),Z7104,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3579,(R Z4931 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4978 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,Z6291,Z1086,Z1086⟩,⟨(R u113 Z2623 113),Z7160,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3665⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z6611 u44 44),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2943 113),Z7331,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3980 u72 72)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5562 u90 90) u103 103) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6791,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z3153 127),(R (R (R Z7678 u44 44) u46 46) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4300 u86 86) u112 112)⟩,⟨⟨(R u15 Z728 15),Z6052,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z2383 102),Z7000,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3375,(R (R Z4787 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5051 u112 112) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1282 u90 90),(R Z6435 u46 46),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z7184 u46 46),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,Z3759⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5234 u84 84) u90 90),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6676 u44 44) u46 46),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2992,Z7420,Z2992,Z2992⟩,(R Z4056 u84 84)⟩,⟨⟨(R Z588 u44 44),Z5652,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z2102,(R Z6876 u44 44),Z2102,Z2102⟩,⟨Z3209,(R Z7762 u44 44),Z3209,Z3209⟩,(R Z4498 u112 112)⟩,⟨⟨(R u15 Z759 15),Z6096,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 Z2514 49),Z7040,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456,(R Z4837 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5075 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1314 u30 30),(R Z6491 u92 92),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u113 Z2744 113),Z7226,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3817⟩,⟨⟨(R u65 Z434 65),(R (R Z5308 u84 84) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6713,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z3056 127),Z7488,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4160 u103 103)⟩,⟨⟨(R u15 Z622 15),(R Z5872 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2210 u44 44),(R Z6905 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3242 63),(R (R Z7845 u44 44) u46 46),(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4732⟩,⟨⟨Z887,Z6160,Z887,Z887⟩,⟨(R u113 Z2537 113),Z7067,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3524,Z4908⟩⟩,⟨⟨⟨Z153,(R Z5114 u90 90),Z153,Z153⟩,⟨Z1402,Z6567,Z1402,Z1402⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7271,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,Z3866⟩,⟨⟨(R u42 Z472 42),(R (R Z5360 u86 86) u120 120),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1871,Z6748,Z1871,Z1871⟩,⟨Z3100,Z7630,Z3100,Z3100⟩,(R Z4236 u84 84)⟩,⟨⟨(R Z693 u46 46),Z6008,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6943,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3320,(R Z4756 u72 72)⟩,⟨⟨Z979,(R Z6215 u44 44),Z979,Z979⟩,⟨(R u113 Z2570 113),(R Z7109 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3595,(R Z4935 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4989,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),Z6316,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨(R u113 Z2635 113),(R Z7165 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3684⟩,⟨⟨(R u65 Z237 65),(R (R Z5202 u84 84) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6619,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2953 113),(R Z7340 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R u79 Z544 79),(R (R Z5573 u90 90) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6820 u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z3164 127),(R (R Z7682 u46 46) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R (R Z4392 u90 90) u103 103)⟩,⟨⟨(R u15 Z734 15),Z6064,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7026,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3395,(R (R Z4797 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5055 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1290,Z6447,Z1290,Z1290⟩,⟨(R u49 Z2707 49),Z7189,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3763⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z5244 u84 84) u120 120),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R Z1786 u36 36),(R Z6684 u44 44),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z7430 u46 46) u92 92),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4060 u86 86)⟩,⟨⟨Z593,(R Z5704 u112 112),Z593,Z593⟩,⟨(R Z2131 u106 106),Z6884,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u94 Z3221 94),Z7767,(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R (R Z4634 u103 103) u112 112)⟩,⟨⟨(R u15 Z765 15),Z6108,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 Z2525 113),Z7047,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5083 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1366,Z6539,Z1366,Z1366⟩,⟨Z2755,(R Z7235 u92 92),Z2755,Z2755⟩,Z3828⟩,⟨⟨(R u65 Z446 65),(R Z5312 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u100 Z1854 100),Z6721,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z3063 127),(R (R Z7574 u46 46) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4184⟩,⟨⟨(R u79 Z645 79),Z5960,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2218,(R Z6913 u46 46),Z2218,Z2218⟩,⟨(R u127 Z3254 127),(R Z7850 u46 46),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4737 u72 72) u90 90)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z6168,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7078 u46 46),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3560,(R Z4918 u120 120)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5135 u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1409,Z6580,Z1409,Z1409⟩,⟨(R Z2880 u40 40),(R (R Z7283 u44 44) u46 46),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3875⟩,⟨⟨Z486,(R (R Z5413 u86 86) u112 112),Z486,Z486⟩,⟨(R Z1894 u38 38),Z6754,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z7647 u44 44) u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R Z4244 u84 84) u120 120)⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z6016 u46 46),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R Z2319 u46 46),Z6968,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3324,(R Z4766 u72 72)⟩,⟨⟨Z986,Z6223,Z986,Z986⟩,⟨(R u113 Z2574 113),(R (R Z7114 u46 46) u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3632,(R Z4946 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4999 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z6347,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2660,(R Z7169 u46 46),Z2660,Z2660⟩,Z3710⟩,⟨⟨Z247,(R (R Z5206 u84 84) u86 86),Z247,Z247⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6628,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2965,(R Z7357 u44 44),Z2965,Z2965⟩,(R Z4028 u72 72)⟩,⟨⟨(R u79 Z555 79),(R (R Z5582 u90 90) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1990,(R (R Z6825 u46 46) u92 92),Z1990,Z1990⟩,⟨Z3177,(R Z7686 u92 92),Z3177,Z3177⟩,(R (R Z4412 u90 90) u120 120)⟩,⟨⟨(R u15 Z741 15),Z6079,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7030 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3433,(R (R (R Z4818 u72 72) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5060 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1297,(R Z6460 u92 92),Z1297,Z1297⟩,⟨(R u49 Z2719 49),(R Z7197 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3773⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5254 u84 84) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u100 Z1799 100),(R Z6696 u46 46),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3018,Z7459,Z3018,Z3018⟩,(R Z4108 u112 112)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z5832 u103 103) u112 112) u120 120),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u42 Z2144 42),Z6891,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3232 63),(R (R Z7833 u44 44) u46 46),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4684 u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6124 u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 Z2529 113),Z7051,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3491,(R (R Z4899 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5087 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z6551 u44 44),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2778 u38 38),(R Z7252 u44 44),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3832⟩,⟨⟨(R u65 Z452 65),(R (R Z5334 u86 86) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u100 Z1858 100),Z6735,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z3086,(R Z7592 u44 44),Z3086,Z3086⟩,(R (R Z4191 u84 84) u86 86)⟩,⟨⟨(R u79 Z656 79),Z5980,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2237,(R Z6920 u92 92),Z2237,Z2237⟩,(R u63 Z3265 63),(R Z4746 u72 72)⟩,⟨⟨(R Z940 u23 23),(R Z6188 u92 92),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u49 Z2546 49),Z7097,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3570,(R (R Z4923 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5171 u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1470 u30 30),(R Z6588 u46 46),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7287 u46 46),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3879⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z5417 u86 86),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1923 u103 103),Z6762,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z3125 63),(R Z7651 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4257 u86 86) u90 90)⟩,⟨⟨(R u94 Z707 94),Z6027,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2339,(R (R Z6978 u46 46) u92 92),Z2339,Z2339⟩,Z3328,(R (R Z4771 u72 72) u84 84)⟩,⟨⟨(R Z1046 u23 23),Z6244,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2593,(R Z7132 u44 44),Z2593,Z2593⟩,Z3641,(R Z4950 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4974 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1074 u86 86),(R Z6276 u44 44),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u49 Z2610 49),Z7151,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3651⟩,⟨⟨(R u1 Z213 1),(R Z5190 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 Z1481 94),Z6600,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2926 49),Z7292,(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z3910 u86 86)⟩,⟨⟨(R u15 Z513 15),(R (R Z5529 u90 90) u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u102 Z1955 102),Z6777,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z3140 63),(R (R Z7673 u44 44) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4284 u86 86) u103 103)⟩,⟨⟨(R Z719 u80 80),Z6036,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2345,(R Z6996 u44 44),Z2345,Z2345⟩,Z3357,(R (R Z4783 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5046,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1259,Z6416,Z1259,Z1259⟩,⟨(R Z2673 u36 36),(R Z7176 u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3735⟩,⟨⟨(R Z272 u38 38),(R (R Z5230 u84 84) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6668,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u42 Z2979 42),(R Z7389 u44 44),(R u42 Z2979 42),(R u42 Z2979 42)⟩,(R Z4044 u72 72)⟩,⟨⟨Z567,(R (R Z5628 u103 103) u112 112),Z567,Z567⟩,⟨(R u42 Z2086 42),Z6847,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z3201 u30 30) u46 46),(R (R Z7759 u44 44) u46 46),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩,(R Z4460 u120 120)⟩,⟨⟨(R u79 Z753 79),Z6091,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2478 u40 40) u46 46),Z7036,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3452,(R (R Z4825 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5071 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1308,(R Z6483 u92 92),Z1308,Z1308⟩,⟨(R u113 Z2738 113),(R Z7222 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3810⟩,⟨⟨(R u1 Z414 1),(R Z5302 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1847 100),Z6708,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z3049 127),(R Z7485 u46 46),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4128 u86 86)⟩,⟨⟨(R u15 Z619 15),(R (R Z5869 u112 112) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u46 46),Z6900,(R (R (R u42 Z2159 42) u44 44) u46 46),(R (R (R u42 Z2159 42) u44 44) u46 46)⟩,⟨(R u63 Z3238 63),(R Z7839 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4718 u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6152 u44 44),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 Z2534 113),Z7062,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3506,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5111 u90 90) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1396,Z6560,Z1396,Z1396⟩,⟨(R u63 Z2808 63),Z7263,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3862⟩,⟨⟨(R u42 Z469 42),(R (R Z5339 u86 86) u90 90),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z6744 u46 46),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z3096 u44 44),(R Z7625 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4208 u84 84)⟩,⟨⟨Z669,Z5996,Z669,Z669⟩,⟨(R u100 Z2277 100),Z6937,(R u100 Z2277 100),(R u100 Z2277 100)⟩,(R u63 Z3272 63),(R (R Z4751 u72 72) u84 84)⟩,⟨⟨Z973,Z6204,Z973,Z973⟩,⟨(R u49 Z2551 49),Z7105,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3589,(R Z4932 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4979,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z6292,Z1095,Z1095⟩,⟨(R u113 Z2624 113),Z7162,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3670⟩,⟨⟨(R u65 Z227 65),(R (R Z5195 u84 84) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z6612 u44 44),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2946 113),(R Z7333 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5563 u90 90) u103 103) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6806 u92 92),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3154 127),(R (R Z7679 u44 44) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4304 u86 86) u120 120)⟩,⟨⟨(R u15 Z730 15),(R Z6055 u92 92),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z2394 102),Z7007,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3378,(R (R Z4793 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5052 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1283 u90 90),(R Z6436 u46 46),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2700,Z7185,Z2700,Z2700⟩,Z3760⟩,⟨⟨Z300,(R (R Z5239 u84 84) u103 103),Z300,Z300⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6679 u44 44),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z3002,Z7422,Z3002,Z3002⟩,(R Z4057 u86 86)⟩,⟨⟨(R Z589 u44 44),(R (R Z5683 u103 103) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z2109,(R Z6878 u46 46),Z2109,Z2109⟩,⟨(R u94 Z3210 94),(R Z7763 u46 46),(R u94 Z3210 94),(R u94 Z3210 94)⟩,(R Z4500 u112 112)⟩,⟨⟨(R u15 Z760 15),Z6099,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 Z2518 49),(R Z7041 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3458,(R (R Z4841 u72 72) u103 103)⟩⟩,⟨⟨⟨Z87,(R Z5076 u86 86),Z87,Z87⟩,⟨Z1341,(R Z6492 u92 92),Z1341,Z1341⟩,⟨(R u113 Z2745 113),(R Z7228 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3823⟩,⟨⟨(R u65 Z437 65),(R (R Z5309 u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6714,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z3057 127),(R Z7568 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4174 u112 112)⟩,⟨⟨(R u15 Z630 15),(R Z5938 u46 46),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z2211 u44 44),Z6907,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3244 63),(R Z7846 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4733 u72 72)⟩,⟨⟨Z888,Z6164,Z888,Z888⟩,⟨(R u113 Z2539 113),Z7069,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3528,(R Z4913 u103 103)⟩⟩,⟨⟨⟨Z158,(R Z5124 u120 120),Z158,Z158⟩,⟨Z1403,Z6568,Z1403,Z1403⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z7278 u44 44),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,Z3868⟩,⟨⟨(R u42 Z475 42),(R (R (R Z5393 u86 86) u103 103) u112 112),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1887,Z6749,Z1887,Z1887⟩,⟨Z3105,Z7631,Z3105,Z3105⟩,(R (R Z4238 u84 84) u112 112)⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z6011 u44 44),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z2295,Z6945,Z2295,Z2295⟩,Z3321,(R (R Z4760 u72 72) u103 103)⟩,⟨⟨Z980,(R Z6216 u44 44),Z980,Z980⟩,⟨(R u113 Z2571 113),(R Z7110 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3596,(R Z4936 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4990,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R Z6332 u44 44),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨(R u113 Z2636 113),(R Z7166 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3688⟩,⟨⟨(R u65 Z238 65),(R (R Z5203 u84 84) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6623,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2955 113),(R Z7341 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u79 Z545 79),(R (R Z5578 u90 90) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u102 Z1967 102),(R Z6821 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z3165 127),(R (R Z7683 u46 46) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4401 u90 90)⟩,⟨⟨(R u15 Z735 15),Z6067,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7027 u44 44) u46 46),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397,(R (R Z4798 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5056,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1291,Z6448,Z1291,Z1291⟩,⟨(R u49 Z2713 49),(R Z7190 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3764⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z5245 u84 84),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R Z1787 u36 36),(R Z6688 u44 44),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7432 u92 92),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4068 u90 90)⟩,⟨⟨Z595,(R Z5706 u120 120),Z595,Z595⟩,⟨(R Z2133 u106 106),Z6886,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u94 Z3222 94),Z7768,(R u94 Z3222 94),(R u94 Z3222 94)⟩,(R (R Z4636 u103 103) u112 112)⟩,⟨⟨(R u15 Z767 15),Z6112,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 Z2526 113),(R Z7048 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3467,(R (R (R Z4879 u72 72) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5084 u86 86) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,Z6540,Z1381,Z1381⟩,⟨Z2757,(R Z7236 u92 92),Z2757,Z2757⟩,Z3829⟩,⟨⟨(R u65 Z447 65),(R (R Z5327 u86 86) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6729,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z3068,(R Z7575 u92 92),Z3068,Z3068⟩,Z4188⟩,⟨⟨(R u79 Z646 79),Z5963,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2219,Z6914,Z2219,Z2219⟩,⟨(R u127 Z3257 127),(R Z7851 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4738 u72 72)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6172,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u49 Z2543 49),Z7080,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3564,Z4919⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5168 u103 103) u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1410,(R Z6583 u44 44),Z1410,Z1410⟩,⟨(R Z2881 u24 24),(R Z7284 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3876⟩,⟨⟨Z496,(R (R Z5414 u86 86) u112 112),Z496,Z496⟩,⟨(R Z1896 u38 38),(R Z6759 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3122 u92 92) u128 128),(R (R Z7648 u46 46) u92 92),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩,(R Z4248 u84 84)⟩,⟨⟨Z702,Z6019,Z702,Z702⟩,⟨Z2326,Z6970,Z2326,Z2326⟩,Z3325,(R Z4767 u72 72)⟩,⟨⟨Z990,Z6228,Z990,Z990⟩,⟨(R u113 Z2575 113),(R Z7115 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3633,(R Z4947 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5032 u103 103) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1236,Z6348,Z1236,Z1236⟩,⟨Z2665,Z7170,Z2665,Z2665⟩,Z3713⟩,⟨⟨Z249,(R (R Z5207 u84 84) u86 86),Z249,Z249⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6656 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u42 Z2968 42),Z7359,(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u79 Z556 79),(R (R Z5583 u90 90) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2001 u40 40),(R Z6826 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3182,(R Z7687 u92 92),Z3182,Z3182⟩,(R Z4420 u90 90)⟩,⟨⟨(R u79 Z747 79),(R Z6083 u44 44),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7032 u46 46),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434,(R (R Z4821 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5065 u84 84) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1298,(R Z6472 u92 92),Z1298,Z1298⟩,⟨(R u113 Z2727 113),(R Z7198 u46 46),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3793⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5255 u84 84) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u100 Z1800 100),(R Z6699 u46 46),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z3024 63),(R (R Z7479 u44 44) u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4112 u120 120)⟩,⟨⟨(R Z613 u80 80),(R (R Z5833 u103 103) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u42 Z2145 42),Z6895,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3233 63),(R Z7835 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4696 u112 112)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6131,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 Z2530 113),Z7052,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495,(R (R Z4900 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5103 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z6552 u44 44),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u102 Z2787 102),(R Z7253 u46 46),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3854⟩,⟨⟨Z459,(R (R Z5335 u86 86) u90 90),Z459,Z459⟩,⟨(R u100 Z1859 100),(R Z6736 u92 92),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z3092 u44 44),Z7594,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z4192 u84 84) u86 86)⟩,⟨⟨(R u79 Z657 79),(R Z5983 u92 92),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2238,Z6929,Z2238,Z2238⟩,(R u63 Z3266 63),(R (R Z4747 u72 72) u112 112)⟩,⟨⟨Z941,Z6195,Z941,Z941⟩,⟨(R u49 Z2547 49),Z7098,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572,(R Z4924 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5179 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1471 u30 30),Z6591,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7288 u46 46),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3880⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z5517 u90 90) u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6763,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z3126 63),(R (R Z7655 u44 44) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4259 u86 86) u90 90)⟩,⟨⟨(R u94 Z714 94),Z6028,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2340,(R Z6979 u92 92),Z2340,Z2340⟩,Z3331,(R (R (R Z4776 u72 72) u84 84) u103 103)⟩,⟨⟨Z1048,(R Z6248 u92 92),Z1048,Z1048⟩,⟨Z2594,(R Z7133 u46 46),Z2594,Z2594⟩,Z3642,(R Z4951 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4975 u90 90) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z6280 u46 46),Z1082,Z1082⟩,⟨(R u113 Z2621 113),(R Z7158 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3661⟩,⟨⟨(R u65 Z221 65),(R Z5191 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1482 94),Z6607,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2932 49),Z7305,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3974 u72 72)⟩,⟨⟨(R u15 Z517 15),(R Z5530 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u102 Z1960 102),(R Z6781 u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3151 127),(R (R Z7674 u46 46) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4296 u86 86)⟩,⟨⟨(R u15 Z726 15),Z6040,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2347,(R Z6997 u46 46),Z2347,Z2347⟩,Z3359,(R (R (R Z4785 u72 72) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5047 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1260,Z6428,Z1260,Z1260⟩,⟨(R u100 Z2681 100),Z7178,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3756⟩,⟨⟨(R u102 Z282 102),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6672,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u42 Z2981 42),(R Z7392 u46 46),(R u42 Z2981 42),(R u42 Z2981 42)⟩,(R Z4048 u72 72)⟩,⟨⟨Z579,(R Z5648 u112 112),Z579,Z579⟩,⟨(R u42 Z2089 42),Z6873,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z7760 u44 44),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩,Z4468⟩,⟨⟨(R u79 Z755 79),Z6092,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2479 u40 40) u44 44),Z7037,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3454,(R (R Z4835 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5072 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1311 u30 30),(R Z6487 u92 92),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2739 113),(R Z7223 u46 46),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3813⟩,⟨⟨(R u1 Z415 1),(R (R Z5303 u84 84) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u100 Z1848 100),Z6711,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z3050 127),Z7486,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4136 u90 90)⟩,⟨⟨(R u15 Z620 15),(R (R Z5870 u112 112) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u46 46),Z6901,(R (R (R u42 Z2162 42) u44 44) u46 46),(R (R (R u42 Z2162 42) u44 44) u46 46)⟩,⟨(R u63 Z3239 63),Z7841,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4720 u112 112)⟩,⟨⟨Z864,(R Z6156 u46 46),Z864,Z864⟩,⟨(R u113 Z2535 113),(R Z7064 u46 46),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3515,(R Z4905 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5112 u90 90) u120 120),Z141,Z141⟩,⟨Z1397,Z6563,Z1397,Z1397⟩,⟨(R u63 Z2811 63),Z7264,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3863⟩,⟨⟨Z470,(R Z5350 u86 86),Z470,Z470⟩,⟨(R u100 Z1864 100),Z6746,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z3097 u44 44),(R Z7626 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R (R Z4224 u84 84) u103 103)⟩,⟨⟨Z671,Z5999,Z671,Z671⟩,⟨Z2278,(R Z6941 u44 44),Z2278,Z2278⟩,Z3317,(R (R Z4752 u72 72) u86 86)⟩,⟨⟨Z974,Z6211,Z974,Z974⟩,⟨(R u113 Z2568 113),Z7106,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3591,(R (R Z4933 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4987 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z6304 u92 92),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u113 Z2632 113),(R (R Z7163 u44 44) u46 46),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3680⟩,⟨⟨(R u65 Z232 65),(R (R Z5196 u84 84) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z6615 u46 46),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2947 113),(R (R Z7338 u44 44) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z3984 u72 72) u84 84)⟩,⟨⟨(R u79 Z539 79),(R (R Z5565 u90 90) u103 103),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6817,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z3162 127),(R (R Z7680 u44 44) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4308 u86 86)⟩,⟨⟨(R u15 Z731 15),(R Z6056 u92 92),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7022 u44 44),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3380,(R (R (R Z4795 u72 72) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5053 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1285 u90 90),Z6444,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2705 49),Z7186,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3761⟩,⟨⟨(R u15 Z305 15),(R Z5241 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6680 u44 44),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z3012 u106 106),(R Z7424 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4058 u86 86)⟩,⟨⟨(R Z590 u44 44),(R (R Z5702 u112 112) u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z2128,(R Z6880 u46 46),Z2128,Z2128⟩,⟨(R u94 Z3212 94),(R Z7765 u46 46),(R u94 Z3212 94),(R u94 Z3212 94)⟩,(R Z4504 u120 120)⟩,⟨⟨(R u15 Z762 15),Z6100,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 Z2521 49),Z7043,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3460,(R (R Z4846 u72 72) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5080 u86 86) u103 103),Z88,Z88⟩,⟨Z1350,Z6535,Z1350,Z1350⟩,⟨Z2750,(R (R Z7233 u44 44) u92 92),Z2750,Z2750⟩,Z3826⟩,⟨⟨(R u65 Z440 65),(R (R Z5310 u84 84) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u100 Z1852 100),Z6716,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u127 Z3061 127),(R Z7569 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4176 u112 112)⟩,⟨⟨(R u15 Z631 15),Z5955,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z2212 u44 44),Z6908,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3247 63),(R Z7847 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4734 u72 72) u84 84)⟩,⟨⟨Z889,Z6165,Z889,Z889⟩,⟨(R u113 Z2540 113),(R Z7070 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3553,Z4915⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5125,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1404,Z6571,Z1404,Z1404⟩,⟨Z2860,(R Z7279 u46 46),Z2860,Z2860⟩,Z3873⟩,⟨⟨(R u42 Z478 42),(R Z5410 u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R Z1892 u38 38),Z6751,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3111,Z7632,Z3111,Z3111⟩,(R (R Z4240 u84 84) u112 112)⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z6012 u44 44),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R Z2317 u46 46),(R Z6959 u92 92),(R Z2317 u46 46),(R Z2317 u46 46)⟩,Z3322,(R (R Z4764 u72 72) u112 112)⟩,⟨⟨Z984,(R Z6219 u46 46),Z984,Z984⟩,⟨(R u113 Z2572 113),(R Z7112 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3613,(R (R Z4938 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4994 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1161 87) 88),(R Z6336 u46 46),(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨Z2647,(R Z7167 u46 46),Z2647,Z2647⟩,Z3699⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1659,Z6624,Z1659,Z1659⟩,⟨(R u113 Z2956 113),(R Z7342 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u79 Z550 79),(R Z5580 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1968 102),(R Z6823 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z3166 127),(R (R Z7684 u46 46) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4406 u90 90) u112 112)⟩,⟨⟨(R u15 Z737 15),Z6068,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7028 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3399,(R (R Z4813 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5057 u84 84) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1292,(R Z6455 u92 92),Z1292,Z1292⟩,⟨(R u49 Z2717 49),Z7192,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3765⟩,⟨⟨(R Z374 u24 24),(R Z5246 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1788 u36 36),(R Z6691 u46 46),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7433 u92 92),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4076⟩,⟨⟨Z600,(R (R Z5824 u103 103) u112 112),Z600,Z600⟩,⟨(R Z2134 u106 106),Z6888,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u94 Z3223 94),(R Z7793 u46 46),(R u94 Z3223 94),(R u94 Z3223 94)⟩,(R (R Z4640 u103 103) u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6120,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 Z2527 113),(R Z7049 u46 46),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3488,(R Z4893 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5085 u86 86) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,Z6547,Z1382,Z1382⟩,⟨Z2768,(R Z7237 u92 92),Z2768,Z2768⟩,Z3830⟩,⟨⟨(R u65 Z449 65),(R (R Z5328 u86 86) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6731,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z3071,(R Z7576 u92 92),Z3071,Z3071⟩,(R (R Z4189 u84 84) u86 86)⟩,⟨⟨(R u79 Z647 79),Z5964,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2225,Z6916,Z2225,Z2225⟩,⟨(R u127 Z3258 127),Z7852,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4739 u72 72)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6184,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z7081,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3566,Z4920⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5169 u103 103) u120 120),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1414,(R Z6584 u44 44),Z1414,Z1414⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7285 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3877⟩,⟨⟨(R Z506 u90 90),(R (R Z5415 u86 86) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u102 Z1905 102),(R Z6760 u46 46),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7649 u92 92),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R Z4250 u84 84)⟩,⟨⟨(R u94 Z703 94),Z6023,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2328,(R Z6972 u92 92),Z2328,Z2328⟩,Z3326,(R (R (R Z4768 u72 72) u84 84) u86 86)⟩,⟨⟨(R Z992 u24 24),Z6231,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u113 Z2576 113),(R Z7116 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3635,(R (R Z4948 u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5035 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1238,(R Z6404 u92 92),Z1238,Z1238⟩,⟨(R Z2670 u36 36),Z7171,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3719⟩,⟨⟨Z258,(R (R Z5222 u84 84) u90 90),Z258,Z258⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6660 u46 46),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2972,Z7361,Z2972,Z2972⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨(R u79 Z557 79),(R (R Z5584 u90 90) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2002 u40 40),(R Z6827 u92 92),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3198 u46 46),(R Z7754 u44 44),(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4424⟩,⟨⟨(R u79 Z748 79),(R Z6084 u44 44),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z7033 u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3436,(R (R (R Z4822 u72 72) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5067 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1302,(R (R Z6476 u44 44) u92 92),Z1302,Z1302⟩,⟨(R u113 Z2731 113),Z7199,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3794⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5288 u84 84) u103 103) u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1817 u103 103),(R Z6700 u46 46),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z3025 63),(R Z7481 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4120⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5834 u103 103) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u42 Z2146 42),(R Z6896 u44 44),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3234 63),(R Z7836 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4700 u120 120)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6132,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 Z2531 113),Z7055,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496,(R (R Z4901 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5107 u90 90) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z6555 u46 46),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u102 Z2796 102),Z7254,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3859⟩,⟨⟨Z460,(R (R (R Z5336 u86 86) u90 90) u112 112),Z460,Z460⟩,⟨(R u100 Z1860 100),Z6738,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z3093,Z7596,Z3093,Z3093⟩,(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u79 Z658 79),(R Z5984 u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2240,Z6930,Z2240,Z2240⟩,(R u63 Z3267 63),(R (R Z4748 u72 72) u120 120)⟩,⟨⟨(R u87 Z960 87),Z6196,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u49 Z2548 49),(R Z7102 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3575,(R Z4925 u84 84)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5187 u112 112) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u94 Z1478 94),Z6595,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2912,(R Z7289 u46 46),Z2912,Z2912⟩,Z3881⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5518 u90 90) u120 120),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6767 u92 92),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3127 63),(R Z7659 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4260 u86 86) u90 90)⟩,⟨⟨Z715,Z6031,Z715,Z715⟩,⟨Z2342,(R Z6980 u92 92),Z2342,Z2342⟩,Z3351,(R (R (R Z4780 u72 72) u84 84) u112 112)⟩,⟨⟨(R u87 Z1063 87),Z6256,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u49 Z2596 49),Z7134,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3644,(R Z4966 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4976 u90 90) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,Z6288,Z1083,Z1083⟩,⟨(R u113 Z2622 113),(R Z7159 u46 46),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3663⟩,⟨⟨(R u65 Z225 65),Z5192,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1499 u95 95),Z6608,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2940 113),Z7329,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u15 Z518 15),(R Z5531 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6788 u44 44),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3152 127),(R Z7677 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R (R Z4298 u86 86) u112 112)⟩,⟨⟨(R u15 Z727 15),Z6044,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z2382 102),Z6999,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3372,(R (R Z4786 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5048 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1261,(R Z6432 u44 44),Z1261,Z1261⟩,⟨(R u100 Z2687 100),(R Z7183 u44 44),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3758⟩,⟨⟨(R u102 Z291 102),(R (R (R Z5232 u84 84) u90 90) u120 120),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1712,(R (R Z6675 u44 44) u46 46),Z1712,Z1712⟩,⟨(R u42 Z2984 42),Z7395,(R u42 Z2984 42),(R u42 Z2984 42)⟩,Z4052⟩,⟨⟨(R Z587 u44 44),(R Z5650 u120 120),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u42 Z2090 42),(R Z6875 u44 44),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨Z3208,(R Z7761 u44 44),Z3208,Z3208⟩,(R Z4484 u103 103)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z6095,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u49 Z2509 49),Z7038,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3455,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5074 u86 86) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1313 u30 30),(R Z6488 u92 92),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u113 Z2743 113),Z7225,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3816⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5307 u84 84) u112 112) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6712,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u127 Z3051 127),Z7487,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4140⟩,⟨⟨(R u15 Z621 15),(R Z5871 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2189,Z6904,Z2189,Z2189⟩,⟨(R u63 Z3241 63),(R (R Z7844 u44 44) u46 46),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4728 u120 120)⟩,⟨⟨Z875,Z6159,Z875,Z875⟩,⟨(R u113 Z2536 113),Z7065,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3517,(R Z4907 u90 90)⟩⟩,⟨⟨⟨Z147,(R Z5113 u90 90),Z147,Z147⟩,⟨Z1398,Z6564,Z1398,Z1398⟩,⟨(R u63 Z2814 63),(R Z7267 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3864⟩,⟨⟨Z471,(R Z5351 u86 86),Z471,Z471⟩,⟨(R u100 Z1868 100),Z6747,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z3099,(R Z7629 u46 46),Z3099,Z3099⟩,(R Z4232 u84 84)⟩,⟨⟨(R Z692 u30 30),Z6000,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u100 Z2288 100),(R Z6942 u46 46),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3318,(R (R Z4754 u72 72) u90 90)⟩,⟨⟨Z978,Z6212,Z978,Z978⟩,⟨(R u113 Z2569 113),(R Z7108 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3593,(R (R Z4934 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4988 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),Z6312,(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R u113 Z2633 113),(R Z7164 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3682⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5200 u84 84) u86 86) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z6616 u46 46),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2952 113),(R (R Z7339 u46 46) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z3988 u72 72) u86 86)⟩,⟨⟨(R u79 Z543 79),(R Z5572 u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6819 u92 92),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3163 127),(R (R Z7681 u44 44) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4312 u86 86)⟩,⟨⟨(R u15 Z732 15),Z6063,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2401,(R Z7023 u46 46),Z2401,Z2401⟩,Z3393,(R (R (R Z4796 u72 72) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5054 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1286 u90 90),Z6445,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2706 49),Z7187,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3762⟩,⟨⟨(R u15 Z309 15),(R (R Z5243 u84 84) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1765,(R Z6683 u44 44),Z1765,Z1765⟩,⟨(R Z3013 u90 90),(R (R Z7429 u44 44) u92 92),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4059 u86 86)⟩,⟨⟨(R Z591 u44 44),(R Z5703 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z2130 u106 106),Z6881,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u94 Z3213 94),Z7766,(R u94 Z3213 94),(R u94 Z3213 94)⟩,Z4512⟩,⟨⟨(R u15 Z763 15),Z6104,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 Z2524 49),Z7044,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464,(R Z4847 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5082 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1364,Z6536,Z1364,Z1364⟩,⟨Z2753,(R (R Z7234 u46 46) u92 92),Z2753,Z2753⟩,Z3827⟩,⟨⟨(R u65 Z441 65),(R (R Z5311 u84 84) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u100 Z1853 100),(R Z6719 u92 92),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z3062 127),(R (R Z7573 u44 44) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4180 u120 120)⟩,⟨⟨(R u15 Z634 15),Z5956,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2217,(R Z6912 u44 44),Z2217,Z2217⟩,⟨(R u127 Z3253 127),(R Z7848 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R Z4735 u72 72) u86 86)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z6167,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2541,(R Z7077 u44 44),Z2541,Z2541⟩,Z3559,(R Z4917 u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5130 u103 103),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1408,Z6572,Z1408,Z1408⟩,⟨Z2870,Z7282,Z2870,Z2870⟩,Z3874⟩,⟨⟨Z480,(R (R (R Z5412 u86 86) u112 112) u120 120),Z480,Z480⟩,⟨(R Z1893 u38 38),(R Z6752 u92 92),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7646 u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R (R Z4242 u84 84) u120 120)⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z6015 u46 46),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R Z2318 u46 46),(R Z6967 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3323,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨Z985,(R Z6220 u46 46),Z985,Z985⟩,⟨(R u113 Z2573 113),(R (R Z7113 u44 44) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3620,(R Z4939 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4998 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1162 87) 88),Z6344,(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨Z2654,(R Z7168 u46 46),Z2654,Z2654⟩,Z3708⟩,⟨⟨Z244,(R (R (R Z5205 u84 84) u86 86) u120 120),Z244,Z244⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6627,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2958 113),Z7356,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5581 u90 90) u112 112) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1975 102),(R (R Z6824 u44 44) u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3175,(R Z7685 u92 92),Z3175,Z3175⟩,(R (R Z4408 u90 90) u112 112)⟩,⟨⟨(R u15 Z739 15),Z6071,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7029 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3417,(R (R Z4814 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5059 u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1296,(R Z6456 u92 92),Z1296,Z1296⟩,⟨(R u49 Z2718 49),Z7193,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3771⟩,⟨⟨(R Z375 u40 40),(R Z5253 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1789 u36 36),(R Z6692 u46 46),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7451,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4092 u103 103)⟩,⟨⟨Z606,(R (R Z5828 u103 103) u112 112),Z606,Z606⟩,⟨Z2135,(R Z6889 u92 92),Z2135,Z2135⟩,⟨(R Z3224 u128 128),(R Z7811 u44 44),(R Z3224 u128 128),(R Z3224 u128 128)⟩,(R Z4648 u103 103)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6121 u92 92),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 Z2528 113),Z7050,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3489,(R (R (R Z4898 u72 72) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5086 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1383,Z6548,Z1383,Z1383⟩,⟨(R Z2776 u38 38),Z7251,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3831⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5332 u86 86) u90 90) u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6732,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z3080,(R Z7577 u92 92),Z3080,Z3080⟩,(R (R Z4190 u84 84) u86 86)⟩,⟨⟨(R u79 Z648 79),Z5968,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2236,Z6917,Z2236,Z2236⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z4745 u72 72)⟩,⟨⟨Z917,(R Z6187 u92 92),Z917,Z917⟩,⟨(R u49 Z2545 49),(R Z7095 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3569,(R (R Z4921 u84 84) u86 86)⟩⟩,⟨⟨⟨Z194,(R Z5170 u103 103),Z194,Z194⟩,⟨Z1447,(R Z6587 u46 46),Z1447,Z1447⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7286 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3878⟩,⟨⟨(R Z507 u106 106),(R (R Z5416 u86 86) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u102 Z1906 102),Z6761,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3124,(R Z7650 u92 92),Z3124,Z3124⟩,(R Z4252 u84 84)⟩,⟨⟨(R u94 Z705 94),Z6024,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2338,(R (R Z6977 u44 44) u92 92),Z2338,Z2338⟩,Z3327,(R (R (R Z4770 u72 72) u84 84) u90 90)⟩,⟨⟨Z1023,Z6232,Z1023,Z1023⟩,⟨(R u113 Z2577 113),(R Z7117 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3639,(R (R Z4949 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5043 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1239,Z6412,Z1239,Z1239⟩,⟨(R Z2671 u36 36),Z7172,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3722⟩,⟨⟨Z261,(R (R Z5223 u84 84) u90 90),Z261,Z261⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6664,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u42 Z2977 42),Z7385,(R u42 Z2977 42),(R u42 Z2977 42)⟩,(R (R Z4036 u72 72) u112 112)⟩,⟨⟨Z562,(R (R Z5585 u90 90) u120 120),Z562,Z562⟩,⟨Z2083,(R Z6828 u92 92),Z2083,Z2083⟩,⟨(R Z3199 u30 30),(R Z7755 u46 46),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4440 u103 103)⟩,⟨⟨(R u79 Z750 79),(R Z6087 u46 46),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z7034,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,Z3437,(R (R (R Z4823 u72 72) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5069 u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1303,(R (R Z6479 u46 46) u92 92),Z1303,Z1303⟩,⟨(R u113 Z2732 113),Z7201,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3799⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5299 u84 84) u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6703,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z3037 63),(R Z7482 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4122 u84 84)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5857 u112 112) u120 120),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u42 Z2156 42),(R Z6897 u46 46),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u63 Z3235 63),(R Z7837 u46 46),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4710 u112 112) u120 120)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6136,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 Z2532 113),(R Z7056 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498,(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5109 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z6556 u46 46),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7255,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3860⟩,⟨⟨(R u42 Z463 42),(R (R (R Z5337 u86 86) u90 90) u120 120),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6742,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z3094 u44 44),Z7604,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4200 u84 84) u90 90)⟩,⟨⟨(R u79 Z659 79),Z5991,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2241,(R Z6934 u92 92),Z2241,Z2241⟩,(R u63 Z3269 63),(R Z4749 u72 72)⟩,⟨⟨(R Z967 u84 84),Z6200,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u49 Z2549 49),(R Z7103 u46 46),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3578,(R (R Z4929 u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5188 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u94 Z1479 94),Z6596,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2920 49),Z7290,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3882⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z5520 u90 90),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6774 u44 44),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z3128 63),(R (R Z7662 u44 44) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4264 u86 86)⟩,⟨⟨(R u94 Z716 94),Z6032,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2343,(R Z6981 u92 92),Z2343,Z2343⟩,Z3352,(R (R (R Z4781 u72 72) u84 84) u120 120)⟩,⟨⟨(R u87 Z1064 87),Z6260,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u49 Z2597 49),Z7136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3645,(R (R Z4971 u90 90) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21644 ok21644)
