import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214463729680) (lf 57349) (lf 57349)) (node (lf 1315079681447624708) (lf 783712100156768284) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 8929206034056095482002) (lf 1004423674591936554) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 882803388063350834) (lf 8121147447) (lf 8121147447))) (node (node (lf 79791760605864921497911300) (lf 95668450738220) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11289920813158069854226) (lf 837768490630152232) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1810525) (lf 8559919828922833928200) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 1062960575887786052) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 1117010368419266646) (lf 1204243) (lf 1204243)) (node (lf 1532061) (lf 1135017065582231596) (lf 1532061) (lf 1532061)) (node (lf 6912794663) (lf 990868890009927692) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 10268885128) (lf 810731499300388888) (lf 10268885128) (lf 10268885128)) (node (lf 128106595147913) (lf 1135026961187029068) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449731119) (lf 7748542319452104507412) (lf 7449731119) (lf 7449731119)) (lf 3408215))) (node (node (node (lf 1335435) (lf 878297595049787416) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 85767007600668) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 134155184144532) (lf 122609640030264) (lf 134155184144532) (lf 134155184144532)) (node (lf 66528306077785) (lf 7453376416366379712562) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2885804043) (lf 810743601377476654) (lf 2885804043) (lf 2885804043)) (node (lf 7852204085) (lf 963872580610506792) (lf 7852204085) (lf 7852204085)) (node (lf 1827023) (lf 7305712368694143107080) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 1062964974337015882) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182836931263069331474) (lf 1116976278524854288) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1614019) (lf 1135043453861691436) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 9002902897670079692812) (lf 66528037642281) (lf 66528037642281)) (lf 3309875)) (node (node (lf 8043618171440365453450) (lf 83567984345112) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314800843) (lf 1004411577682149384) (lf 129207314800843) (lf 129207314800843)) (node (lf 202318730371176) (lf 9002812839971183280166) (lf 202318730371176) (lf 202318730371176)) (lf 3490145))) (node (node (node (lf 9463472261) (lf 107212853018652) (lf 9463472261) (lf 9463472261)) (node (lf 58827831877675) (lf 900805692481929244) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798001593970114710) (lf 122608834773062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 107758045659192) (lf 8389615675) (lf 8389615675))) (node (node (lf 24740957921293) (lf 963869287243235380) (lf 24740957921293) (lf 24740957921293)) (node (lf 135801968320663) (lf 981902372551442472) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 990866690986934280) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 1099008067020685416) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 98959536521232) (lf 1237015) (lf 1237015)) (node (lf 56630687899719) (lf 9298059832039456702516) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080992019110461640) (lf 1099008060846669836) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567)) (node (node (lf 14832345237) (lf 8855247886883911794712) (lf 14832345237) (lf 14832345237)) (node (lf 1495245658989821964) (lf 129757338501132) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16846332147) (lf 990883183661350950) (lf 16846332147) (lf 16846332147)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 4496654376) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 98959536521256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626206978075) (lf 122610311200856) (lf 67626206978075) (lf 67626206978075)) (node (lf 14020102025499227619420) (lf 127550328864824) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5301723147) (lf 109964249628744) (lf 5301723147) (lf 5301723147)) (node (lf 11511025036863824265240) (lf 963869282075574316) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7047258181) (lf 1062940780920094732) (lf 7047258181) (lf 7047258181)) (lf 3424537)) (node (node (lf 48929945346069) (lf 136347495530512) (lf 48929945346069) (lf 48929945346069)) (node (lf 57729259987013) (lf 1116992771199696950) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 9002812830075578630164) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 122056126677134) (lf 981868287690899480) (lf 122056126677134) (lf 122056126677134)) (node (lf 1966286) (lf 1004400584578973734) (lf 1966286) (lf 1966286)) (node (lf 139104933028083) (lf 1044928579018096682) (lf 139104933028083) (lf 139104933028083)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 113260637044752) (lf 155659) (lf 155659)) (node (lf 1315106070263595012) (lf 85767007567900) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 16443400389) (lf 1004410480989077554) (lf 16443400389) (lf 16443400389)) (node (lf 16712130775) (lf 97862440910898) (lf 16712130775) (lf 16712130775))) (node (node (lf 110511187370119) (lf 100066497314860) (lf 110511187370119) (lf 110511187370119)) (node (lf 6863008549520194945170) (lf 963869282075574312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725718605853) (lf 7231790284410349322248) (lf 68725718605853) (lf 68725718605853)) (node (lf 909375) (lf 990899676335767620) (lf 909375) (lf 909375))) (node (node (lf 5570453523) (lf 1135026965952036954) (lf 5570453523) (lf 5570453523)) (node (lf 2072757) (lf 131948912148524) (lf 2072757) (lf 2072757)) (node (lf 15638257831) (lf 7305793435686459179020) (lf 15638257831) (lf 15638257831)) (lf 3326247)) (node (node (lf 6107144219) (lf 83567984312344) (lf 6107144219) (lf 6107144219)) (node (lf 15638012041) (lf 9298140915524447191126) (lf 15638012041) (lf 15638012041)) (node (lf 16175194287) (lf 129752304910356) (lf 16175194287) (lf 16175194287)) (lf 3277145))) (node (node (node (lf 7158066364012550996100) (lf 878304192119652376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 1080949679992438812) (lf 7046766631) (lf 7046766631)) (node (lf 65426915254343) (lf 15839518776) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 1062964972726403122) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403029131) (lf 95668450983982) (lf 10403029131) (lf 10403029131)) (node (lf 12148170901) (lf 963880277192015912) (lf 12148170901) (lf 12148170901)) (node (lf 193520221224992) (lf 882780298319167496) (lf 193520221224992) (lf 193520221224992)) (node (lf 3187075) (lf 1062970471895236682) (lf 3187075) (lf 3187075))) (node (node (lf 86321931657363) (lf 810733698323546128) (lf 86321931657363) (lf 86321931657363)) (node (lf 1613893) (lf 9150548926545760272430) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 8117513225325939146764) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473719)) (node (node (lf 85837127537679366701088780) (lf 1080947480969183256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 981897982089117834) (lf 1004423672310235144) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974511) (lf 945847186716295206) (lf 1974511) (lf 1974511)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 878297595318222876) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380318601226) (lf 981870486714155036) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 66526426882121) (lf 1099000917913403462) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599019) (lf 909835981346619448) (lf 16980599019) (lf 16980599019))) (node (node (lf 81000833945388945089052676) (lf 107214598144054) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135252212498582) (lf 1080983764853276712) (lf 135252212498582) (lf 135252212498582)) (node (lf 1925351) (lf 1062977064535916552) (lf 1925351) (lf 1925351)) (lf 3408145)) (node (node (lf 5838921751) (lf 131948911886352) (lf 5838921751) (lf 5838921751)) (node (lf 98531217821732469624815622) (lf 1116991671688069172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 6567806583544469602324) (lf 1925227) (lf 1925227)) (lf 3260741)) (node (node (lf 270359) (lf 7896026202248525037592) (lf 270359) (lf 270359)) (node (lf 1504262753983479878) (lf 1004400583371014164) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16577880243) (lf 1062977066549182502) (lf 16577880243) (lf 16577880243)) (lf 3195253))) (node (node (node (lf 13355901063) (lf 107214463729704) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 5100634152) (lf 11745419407) (lf 11745419407)) (node (lf 12765696388745191374874) (lf 1044957723861254236) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245789) (lf 129757136781368) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13892706443) (lf 113262784528460) (lf 13892706443) (lf 13892706443)) (node (lf 11584834533905444192282) (lf 1135006070465789996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 827461) (lf 7231925394598193938444) (lf 827461) (lf 827461)) (lf 3440925)) (node (node (lf 48932092846101) (lf 702645107706527768) (lf 48932092846101) (lf 48932092846101)) (node (lf 57729259986953) (lf 963880277192048712) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091621) (lf 1044916484390191124) (lf 139104396091621) (lf 139104396091621)) (lf 3391821)) (node (node (lf 2214797329) (lf 7896134288639582126104) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 1004418176765280294) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028069) (lf 7748515309948968140842) (lf 139104933028069) (lf 139104933028069)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 138549404860432) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 1080949679992406044) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832672917) (lf 1004423675128807474) (lf 14832672917) (lf 14832672917)) (node (lf 16577781975) (lf 1098976173398360114) (lf 16577781975) (lf 16577781975))) (node (node (lf 109960357789828) (lf 117658683621420) (lf 109960357789828) (lf 109960357789828)) (node (lf 8929061901273685835922) (lf 900819985864507432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718491165) (lf 747672310840082440) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 1062977068562448452) (lf 2056415) (lf 2056415))) (node (node (lf 14161191059) (lf 83565568262160) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 1117005965339246636) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 8117450174931155845132) (lf 16577781927) (lf 16577781927)) (lf 3326251)) (node (node (lf 10537361555) (lf 1080947480969150488) (lf 10537361555) (lf 10537361555)) (node (lf 58829174317131) (lf 122605479125012) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911023) (lf 1099008061383540756) (lf 16040911023) (lf 16040911023)) (lf 3473755))) (node (node (node (lf 73733) (lf 927848735823216664) (lf 73733) (lf 73733)) (node (lf 3825541129) (lf 810733699934355484) (lf 3825541129) (lf 3825541129)) (node (lf 12618104419557713690646) (lf 1004418178778546244) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905775554793) (lf 1098976173398622258) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624270987) (lf 1116988376039227438) (lf 13624270987) (lf 13624270987)) (node (lf 134152566751380) (lf 1135017065582231592) (lf 134152566751380) (lf 134152566751380)) (node (lf 843877) (lf 990866690986672136) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1044956066809086040) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657349) (lf 98959536488464) (lf 86321931657349) (lf 86321931657349)) (node (lf 97926681079912863791333380) (lf 8855256909476329340980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205353373736) (lf 1044912086343942156) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326265)) (node (node (lf 10478164982626875768844) (lf 783709903146827800) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 51132458688581) (lf 1004393985764278284) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974505) (lf 129753512607782) (lf 1974505) (lf 1974505)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 837759151358033948) (lf 4764803079) (lf 4764803079)) (node (lf 837765199679471754) (lf 9150512887853136592924) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5973286937) (lf 1044957722653294666) (lf 5973286937) (lf 5973286937)) (node (lf 16846315707) (lf 945866977925742648) (lf 16846315707) (lf 16846315707))) (node (node (lf 9463480452) (lf 102265520750650) (lf 9463480452) (lf 9463480452)) (node (lf 66524279136309) (lf 1135039055815114792) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 7231790286609372577804) (lf 1990891) (lf 1990891)) (lf 3522833)) (node (node (lf 14429659287) (lf 900818886352863248) (lf 14429659287) (lf 14429659287)) (node (lf 118210990497927) (lf 8043744285419708792884) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 1062942980480253972) (lf 7181262891) (lf 7181262891)) (lf 3211591)) (node (node (lf 188431) (lf 837753098675372056) (lf 188431) (lf 188431)) (node (lf 13893197967) (lf 1004413777510744084) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 7748434245155675324458) (lf 2007157) (lf 2007157)) (lf 3252619))) (node (node (node (lf 22541129293831) (lf 109964249595944) (lf 22541129293831) (lf 22541129293831)) (node (lf 1974447) (lf 131948911886376) (lf 1974447) (lf 1974447)) (node (lf 121510733373595) (lf 1099005867393450088) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 134156257230904) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 927837190347636870) (lf 136352529055820) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824107) (lf 900822184887795756) (lf 12550824107) (lf 12550824107)) (node (lf 16443613413) (lf 8117369110137863028748) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 84628054144109948558278664) (lf 702645109854011416) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 57730333745161) (lf 9150548940839411433544) (lf 57730333745161) (lf 57730333745161)) (node (lf 138554573168874) (lf 7748515297854340235284) (lf 138554573168874) (lf 138554573168874)) (lf 3457359)) (node (node (lf 1400995) (lf 9150548914451132366872) (lf 1400995) (lf 1400995)) (node (lf 12470404365078690807826) (lf 1099000915765919782) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905641205941) (lf 9002902914162754109482) (lf 136905641205941) (lf 136905641205941)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 107212584583192) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 810733698323677212) (lf 127005338427527) (lf 127005338427527)) (node (lf 120960373522580) (lf 1099000916571226162) (lf 120960373522580) (lf 120960373522580)) (node (lf 2039929) (lf 882803389405626418) (lf 2039929) (lf 2039929))) (node (node (lf 1138699) (lf 136350381572140) (lf 1138699) (lf 1138699)) (node (lf 3557187605) (lf 1080963973643681832) (lf 3557187605) (lf 3557187605)) (node (lf 16980353181) (lf 765686709349597192) (lf 16980353181) (lf 16980353181)) (node (lf 137455464202462) (lf 1044943972181147718) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 14161436819) (lf 900803493189845008) (lf 14161436819) (lf 14161436819)) (node (lf 565315) (lf 1117012562409111596) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 891789697939456012) (lf 66528037642343) (lf 66528037642343)) (lf 3457327)) (node (node (lf 14698111123) (lf 810731499300421656) (lf 14698111123) (lf 14698111123)) (node (lf 99739700883462732043010058) (lf 1004393985495842824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723048) (lf 801731996895559718) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375457))) (node (node (node (lf 4630618117) (lf 1116982327987077144) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 9150395794262824747036) (lf 1400875) (lf 1400875)) (node (lf 1108007568553951430) (lf 129757338959940) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712122600) (lf 1099008063396806706) (lf 16712122600) (lf 16712122600))) (node (node (lf 7453250302387237781643) (lf 837768497676632116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 131948912148520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 882780299661443080) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1099005860212703320) (lf 3350935) (lf 3350935))) (node (node (lf 12147957909) (lf 117653515862032) (lf 12147957909) (lf 12147957909)) (node (lf 13490495621) (lf 9297996781644673400884) (lf 13490495621) (lf 13490495621)) (node (lf 136904835899593) (lf 1062970467734487052) (lf 136904835899593) (lf 136904835899593)) (lf 3473723)) (node (node (lf 10537361549) (lf 810731500911099928) (lf 10537361549) (lf 10537361549)) (node (lf 1495245658989871172) (lf 1004418175020449804) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 8255332435) (lf 891803991590617126) (lf 8255332435) (lf 8255332435)) (lf 3375473))) (node (node (node (lf 4765048839) (lf 981874339434151964) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 9150566931048665137180) (lf 3020251149) (lf 3020251149)) (node (lf 1794139) (lf 1004423677276291154) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 115454627168312) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1140973579) (lf 981886984287633466) (lf 1140973579) (lf 1140973579)) (node (lf 31339638497305) (lf 1116988373152940076) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990819) (lf 1062930885315297292) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 14429642887) (lf 1080962874132037648) (lf 14429642887) (lf 14429642887)) (node (lf 8486466154191170060422) (lf 9150666023434607001652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 7748434233061047418900) (lf 15906726059) (lf 15906726059)) (lf 3342663)) (node (node (lf 1826971) (lf 9150485864056349065240) (lf 1826971) (lf 1826971)) (node (lf 16174932169) (lf 1044957719029415956) (lf 16174932169) (lf 16174932169)) (node (lf 13724936103172250681396) (lf 909820588183715882) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 117660831105064) (lf 40133852274697) (lf 40133852274697)) (node (lf 30240126951443) (lf 95662612267048) (lf 30240126951443) (lf 30240126951443)) (node (lf 8191345281055680184474) (lf 630578718380752904) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054703836) (lf 8560181070686570725444) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1224988445433233416) (lf 1135020366734786638) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16845856939) (lf 109956263641132) (lf 16845856939) (lf 16845856939)) (node (lf 1892455) (lf 891789696731381772) (lf 1892455) (lf 1892455)) (lf 3178789)) (node (node (lf 84122774184073) (lf 9150287705672744402968) (lf 84122774184073) (lf 84122774184073)) (node (lf 128106595147973) (lf 1135020364117164108) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211051) (lf 9002893894868871446548) (lf 7584211051) (lf 7584211051)) (lf 3277139)) (node (node (lf 6778363945) (lf 9298140881439586730008) (lf 6778363945) (lf 6778363945)) (node (lf 16309215443) (lf 1004411579963850794) (lf 16309215443) (lf 16309215443)) (node (lf 9298276040563618513076) (lf 1098971775352111146) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 89620666875920))))) (node (node (node (node (node (lf 155653) (lf 100066497314832) (lf 155653) (lf 155653)) (node (lf 1315106070263595048) (lf 810733698323644444) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 14832787653) (lf 1044957720505810986) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 891810587452309554) (lf 7986667575) (lf 7986667575))) (node (node (lf 79791760605869319544422404) (lf 98966985670700) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11289920815357093109778) (lf 900818886352863272) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 6241869901) (lf 1062926487000285192) (lf 6241869901) (lf 6241869901)) (node (lf 1007727) (lf 8560235113882099269700) (lf 1007727) (lf 1007727))) (node (node (lf 3422724115) (lf 1135024766928781398) (lf 3422724115) (lf 3422724115)) (node (lf 2072763) (lf 113254932774956) (lf 2072763) (lf 2072763)) (node (lf 16040927463) (lf 1044912086343680012) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 10268868744) (lf 819738698689347608) (lf 10268868744) (lf 10268868744)) (node (lf 15638012101) (lf 9150548944137946316878) (lf 15638012101) (lf 15638012101)) (node (lf 16175194347) (lf 909808494495481876) (lf 16175194347) (lf 16175194347)) (lf 3424599))) (node (node (node (lf 1597579) (lf 810737553325326360) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 927827290380140572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1761367) (lf 5906096184) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 7748524321546269409330) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033287691) (lf 878300895061114926) (lf 5033287691) (lf 5033287691)) (node (lf 64325255864341) (lf 1080966172666970152) (lf 64325255864341) (lf 64325255864341)) (node (lf 8657805401) (lf 801715506368626696) (lf 8657805401) (lf 8657805401)) (node (lf 1056889) (lf 9002956974950468698186) (lf 1056889) (lf 1056889))) (node (node (lf 10182836929063844724740) (lf 1134990677302771728) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1630403) (lf 810743595539005486) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 909804096448970764) (lf 62129453998121) (lf 62129453998121)) (lf 3424565)) (node (node (lf 1286173) (lf 927825091356885016) (lf 1286173) (lf 1286173)) (node (lf 120410416439435) (lf 1004413776705437704) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194349) (lf 882796790993584166) (lf 16175194349) (lf 16175194349)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 89620667007004) (lf 10000343173) (lf 10000343173)) (node (lf 10994520702001000833034) (lf 9150485866255372320796) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5973401673) (lf 1004423676470984774) (lf 5973401673) (lf 5973401673)) (node (lf 8255332443) (lf 990899676335603768) (lf 8255332443) (lf 8255332443))) (node (node (lf 42333143965709) (lf 963877534721294388) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617260679318) (lf 1080981565829988392) (lf 100617260679318) (lf 100617260679318)) (node (lf 1990885) (lf 1044909887320686600) (lf 1990885) (lf 1990885)) (lf 3244301)) (node (node (lf 3691192343) (lf 109955994976272) (lf 3691192343) (lf 3691192343)) (node (lf 47833655336967) (lf 963869282075770932) (lf 47833655336967) (lf 47833655336967)) (node (lf 1117020816129425608) (lf 6567788569145960087572) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3178821)) (node (node (lf 14832345229) (lf 9297969744653746339864) (lf 14832345229) (lf 14832345229)) (node (lf 1695823) (lf 1099000914021089292) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 1044926379995103270) (lf 16443662547) (lf 16443662547)) (lf 3506545))) (node (node (node (lf 11208351879) (lf 95668450738216) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 100059182366760) (lf 11745452199) (lf 11745452199)) (node (lf 67626072694859) (lf 127558314950744) (lf 67626072694859) (lf 67626072694859)) (node (lf 1711438235534573660) (lf 15838412856) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 5301723143) (lf 1117002669690388552) (lf 5301723143) (lf 5301723143)) (node (lf 11511308765289750364200) (lf 981883680853491756) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 860261) (lf 9002758782482003574796) (lf 860261) (lf 860261)) (lf 3490073)) (node (node (lf 48929945346057) (lf 981902372551442448) (lf 48929945346057) (lf 48929945346057)) (node (lf 40136939708425) (lf 9150548930943806783542) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 882786895388934164) (lf 15772246187) (lf 15772246187)) (lf 3260747)) (node (node (lf 2214830105) (lf 1080947480969445400) (lf 2214830105) (lf 2214830105)) (node (lf 16107815112) (lf 122606687027238) (lf 16107815112) (lf 16107815112)) (node (lf 16712114419) (lf 129753781043242) (lf 16712114419) (lf 16712114419)) (lf 3416479)))) (node (node (node (node (lf 9518817189505810874372) (lf 117658683621392) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1368103) (lf 927827290380107804) (lf 1368103) (lf 1368103)) (node (lf 14161584277) (lf 1004411580500721714) (lf 14161584277) (lf 14161584277)) (node (lf 16712130743) (lf 990889780730855474) (lf 16712130743) (lf 16712130743))) (node (node (lf 110511187370117) (lf 102265520603180) (lf 110511187370117) (lf 110511187370117)) (node (lf 8929061901273753084066) (lf 981883680853491752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8389369933) (lf 666607517547266056) (lf 8389369933) (lf 8389369933)) (node (lf 14093889000144529899582) (lf 1044942872669519940) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10134659219) (lf 1135039060579942512) (lf 10134659219) (lf 10134659219)) (node (lf 2072733) (lf 136347495530540) (lf 2072733) (lf 2072733)) (node (lf 16040911047) (lf 7453367388276404027404) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 3959644179) (lf 927825091356852248) (lf 3959644179) (lf 3959644179)) (node (lf 1044945627757707400) (lf 9150666042126304673878) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943823) (lf 1098959680724205588) (lf 16040943823) (lf 16040943823)) (lf 3359067))) (node (node (node (lf 1089541) (lf 900809545872900120) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 1116978477548273692) (lf 31338833174537) (lf 31338833174537)) (node (lf 48934106488855) (lf 134155384815672) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943320) (lf 9002956961756329164850) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11476770955) (lf 107214061273134) (lf 11476770955) (lf 11476770955)) (node (lf 16443154611) (lf 981894675969933352) (lf 16443154611) (lf 16443154611)) (node (lf 1585337443753328672) (lf 891787497708126216) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3219847) (lf 1062977068965101642) (lf 3219847) (lf 3219847))) (node (node (lf 99516071190675) (lf 85767007469584) (lf 99516071190675) (lf 99516071190675)) (node (lf 42336097181701) (lf 7379517383576880857140) (lf 42336097181701) (lf 42336097181701)) (node (lf 108807456308923179341512744) (lf 1062964970176266252) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506487)) (node (node (lf 10478164982626875818004) (lf 1116976278525018136) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053955576127045770) (lf 1044957718224109576) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177961) (lf 91265371144230) (lf 16175177961) (lf 16175177961)) (lf 3228003))) (node (node (node (lf 13221666949) (lf 810737553593761820) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649227) (lf 1080949679992700956) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106505241) (lf 1004418179181199434) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599003) (lf 108857557303352) (lf 16980599003) (lf 16980599003))) (node (node (lf 81000834017453136196747268) (lf 963877534855512118) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1107986125593821334) (lf 1117012562409111592) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990887) (lf 1099008060578234376) (lf 1990887) (lf 1990887)) (lf 3440913)) (node (node (lf 10268893331) (lf 136347495268368) (lf 10268893331) (lf 10268893331)) (node (lf 118211393167559) (lf 1135006070465986612) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449960491) (lf 765693304271880212) (lf 7449960491) (lf 7449960491)) (lf 3293509)) (node (node (lf 270351) (lf 8855256894083166552088) (lf 270351) (lf 270351)) (node (lf 1504262753983479822) (lf 122605479067668) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846315731) (lf 9003056034351061729318) (lf 16846315731) (lf 16846315731)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 102265520603176) (lf 13356032135) (lf 13356032135)) (node (lf 16040452263) (lf 113254932512808) (lf 16040452263) (lf 16040452263)) (node (lf 12765696388745191309338) (lf 129757339156572) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599029) (lf 1098999263142838328) (lf 16980599029) (lf 16980599029))) (node (node (lf 11745222791) (lf 117660831105100) (lf 11745222791) (lf 11745222791)) (node (lf 11585104751532957909034) (lf 100060658843692) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15906709733) (lf 7305712370893166362636) (lf 15906709733) (lf 15906709733)) (lf 3473693)) (node (node (lf 48932092911641) (lf 6420169582758764707864) (lf 48932092911641) (lf 48932092911641)) (node (lf 57730333745221) (lf 1117002666804346952) (lf 57730333745221) (lf 57730333745221)) (node (lf 1135039063399416036) (lf 129752304648212) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457357)) (node (node (lf 270361) (lf 9150512885654113337368) (lf 270361) (lf 270361)) (node (lf 50033618214931) (lf 122606687289382) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980582645) (lf 8560172049193664806954) (lf 16980582645) (lf 16980582645)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 138551552344080) (lf 1335429) (lf 1335429)) (node (lf 10847144907794660253702) (lf 1116978477548240924) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16443482261) (lf 1044957721042681906) (lf 16443482261) (lf 16443482261)) (node (lf 16577781943) (lf 7305793456577180106802) (lf 16577781943) (lf 16577781943))) (node (node (lf 900803497552822404) (lf 117660831105068) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1482805) (lf 100060658843688) (lf 1482805) (lf 1482805)) (node (lf 16980353243) (lf 8560036922513145774088) (lf 16980353243) (lf 16980353243)) (node (lf 2023663) (lf 1099008064604766276) (lf 2023663) (lf 2023663))) (node (node (lf 12013723795) (lf 83565836697616) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 1080981565829988396) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 8560172032700990390284) (lf 15503777959) (lf 15503777959)) (lf 3457325)) (node (node (lf 10537361547) (lf 1116976278524985368) (lf 10537361547) (lf 10537361547)) (node (lf 58829979623499) (lf 122608700391487) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040714415) (lf 765703199876530214) (lf 16040714415) (lf 16040714415)) (lf 3490139))) (node (node (node (lf 4630585349) (lf 963859940656201752) (lf 4630585349) (lf 4630585349)) (node (lf 7046897705) (lf 7896017197248293535772) (lf 7046897705) (lf 7046897705)) (node (lf 12618104419007622332438) (lf 122608700555332) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905708437736) (lf 9003001997752602951730) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11476885643) (lf 1116999921649516590) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 113254932774952) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 1044909887320424456) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 129757136781400) (lf 3293443) (lf 3293443))) (node (node (lf 10537345173) (lf 100059182333968) (lf 10537345173) (lf 10537345173)) (node (lf 11953940559313576148996) (lf 837768491838160948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 129751768039436) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 86322065875085) (lf 9150368770466037219352) (lf 86322065875085) (lf 86322065875085)) (node (lf 42336231399437) (lf 122604942196748) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 1098969576328593446) (lf 1990771) (lf 1990771)) (lf 3260777))) (node (node (node (lf 2617368583) (lf 89620667269148) (lf 2617368583) (lf 2617368583)) (node (lf 1053944579064422562) (lf 8043744272225569259548) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8120901657) (lf 129757339009098) (lf 8120901657) (lf 8120901657)) (node (lf 16846250203) (lf 111056580591672) (lf 16846250203) (lf 16846250203))) (node (node (lf 10470137994) (lf 107214866579514) (lf 10470137994) (lf 10470137994)) (node (lf 31339772715033) (lf 1135043453861691432) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925315) (lf 7305577262904345001996) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 12282159251) (lf 98961147199504) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489772093634) (lf 8855401024664405458996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 801722101290909716) (lf 16040960235) (lf 16040960235)) (lf 3227975)) (node (node (lf 10551816850932691550222) (lf 8855274908481676066840) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 16040714439) (lf 1004418175557320724) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867109) (lf 9002812842170206535722) (lf 68727597867109) (lf 68727597867109)) (lf 3375481))) (node (node (node (lf 13745036271621) (lf 13086851112) (lf 13745036271621) (lf 13745036271621)) (node (lf 1966254) (lf 136347495268392) (lf 1966254) (lf 1966254)) (node (lf 120410684874907) (lf 134156258107508) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980549869) (lf 7453376426261984362564) (lf 16980549869) (lf 16980549869))) (node (node (lf 9346855575561) (lf 138549404860492) (lf 9346855575561) (lf 9346855575561)) (node (lf 12550824091) (lf 102259682132012) (lf 12550824091) (lf 12550824091)) (node (lf 15906676933) (lf 1062947377989959692) (lf 15906676933) (lf 15906676933)) (lf 3473695)) (node (node (lf 84628054252200188107210772) (lf 7895909108658213191704) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12101460469257547055112) (lf 9150566955237920948296) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 138554371817700) (lf 882786896731209748) (lf 138554371817700) (lf 138554371817700)) (lf 3490127)) (node (node (lf 1466531) (lf 9298122867041077215256) (lf 1466531) (lf 1466531)) (node (lf 12470512451469747699730) (lf 1004400584847409194) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712114357) (lf 1062964972189532202) (lf 16712114357) (lf 16712114357)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 89620398571544) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 819740897712635932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 134155184259220) (lf 122608700391480) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528440295513) (lf 8560172053591711318066) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1812045835) (lf 136352529055788) (lf 1812045835) (lf 1812045835)) (node (lf 7852171315) (lf 1116992771199516712) (lf 7852171315) (lf 7852171315)) (node (lf 138553297944732) (lf 1062942979674947592) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 129755660353606) (lf 8658067577) (lf 8658067577))) (node (node (lf 1220629) (lf 83567984181264) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 1135026961187029036) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 8117459182130410602508) (lf 66528037642341) (lf 66528037642341)) (lf 3506479)) (node (node (lf 12550627467) (lf 819738698689380376) (lf 12550627467) (lf 12550627467)) (node (lf 99740291179273090748661770) (lf 1004400582565707784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713640) (lf 7748434242956652068902) (lf 202317723713640) (lf 202317723713640)) (lf 3408225))) (node (node (node (lf 172037) (lf 1116999920173121560) (lf 172037) (lf 172037)) (node (lf 32438747504683) (lf 9297969746852769595420) (lf 32438747504683) (lf 32438747504683)) (node (lf 999917328870719638) (lf 1099000917779185732) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712106216) (lf 891820483057057848) (lf 16712106216) (lf 16712106216))) (node (node (lf 1155085) (lf 900827139937992756) (lf 1155085) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 136347495530536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942147) (lf 1062957273326321672) (lf 942147) (lf 942147)) (node (lf 3211529) (lf 134156257230936) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 131948911853584) (lf 10537312389) (lf 10537312389)) (node (lf 1026930679425286276) (lf 7896107282434980642868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803273) (lf 9003001976861882023948) (lf 136905372803273) (lf 136905372803273)) (lf 3506491)) (node (node (lf 14832345243) (lf 7600869289869380583448) (lf 14832345243) (lf 14832345243)) (node (lf 12249052438445024641036) (lf 122604942458892) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 8255332403) (lf 8560181054193896308774) (lf 8255332403) (lf 8255332403)) (lf 3408241))) (node (node (node (lf 9597689991) (lf 1116999920441557020) (lf 9597689991) (lf 9597689991)) (node (lf 164929764409356) (lf 9298140883638609985564) (lf 164929764409356) (lf 164929764409356)) (node (lf 51133398278219) (lf 1044957723190165586) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 1044950569250865208) (lf 2072701) (lf 2072701))) (node (node (lf 1140973575) (lf 1116999922454822970) (lf 1140973575) (lf 1140973575)) (node (lf 66524279119913) (lf 819754091852234796) (lf 66524279119913) (lf 66524279119913)) (node (lf 8929278100447367282850) (lf 747674507715854348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326229)) (node (node (lf 14429905047) (lf 1116991671687872528) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489704943750) (lf 9298239976024551850036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 801722103438393364) (lf 16040943819) (lf 16040943819)) (lf 3424585)) (node (node (lf 1237135) (lf 9298059816646293913624) (lf 1237135) (lf 1237135)) (node (lf 16107815112) (lf 129757338566676) (lf 16107815112) (lf 16107815112)) (node (lf 13724918087124272316468) (lf 945849385739550762) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 131954482479144) (lf 40134926016521) (lf 40134926016521)) (node (lf 63225610018867) (lf 1116988373152940072) (lf 63225610018867) (lf 63225610018867)) (node (lf 9224371956933029675162) (lf 7231754255613330292744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 1062958376864497732) (lf 1056891) (lf 1056891))) (node (node (lf 1224996691971784716) (lf 1135020368882270286) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16845856923) (lf 963880277192015916) (lf 16845856923) (lf 16845856923)) (node (lf 7047274567) (lf 909804095509299212) (lf 7047274567) (lf 7047274567)) (lf 3195173)) (node (node (lf 84122707067016) (lf 9297861658262689251352) (lf 84122707067016) (lf 84122707067016)) (node (lf 110514274869385) (lf 981902372551442508) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211047) (lf 7453376399873705295892) (lf 7584211047) (lf 7584211047)) (lf 3293523)) (node (node (lf 3557105669) (lf 9298239960631389061144) (lf 3557105669) (lf 3557105669)) (node (lf 14430134419) (lf 1004413778987139114) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 1062970469747753002) (lf 2023543) (lf 2023543)) (lf 10939105296))))) (node (node (node (node (node (lf 90119) (lf 102265520603152) (lf 90119) (lf 90119)) (node (lf 1315106069726691332) (lf 819740897712603164) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 16443482323) (lf 129757338746922) (lf 16443482323) (lf 16443482323)) (node (lf 16712130803) (lf 909824986230226994) (lf 16712130803) (lf 16712130803))) (node (node (lf 79791760605869320014209030) (lf 98960543219756) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 102816619602099) (lf 98961147199528) (lf 102816619602099) (lf 102816619602099)) (node (lf 8389369947) (lf 6124985639985762959368) (lf 8389369947) (lf 8389369947)) (node (lf 1007679) (lf 1062964973934362692) (lf 1007679) (lf 1007679))) (node (node (lf 5570207763) (lf 1117012567442522202) (lf 5570207763) (lf 5570207763)) (node (lf 16980074653) (lf 117653516156972) (lf 16980074653) (lf 16980074653)) (node (lf 16577798375) (lf 129751767777292) (lf 16577798375) (lf 16577798375)) (lf 3211559)) (node (node (lf 1269787) (lf 837753097467265048) (lf 1269787) (lf 1269787)) (node (lf 13490495625) (lf 8855419057754612645974) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 1062960572666560532) (lf 16175194343) (lf 16175194343)) (lf 3473751))) (node (node (node (lf 1335443) (lf 878300893584719896) (lf 1335443) (lf 1335443)) (node (lf 3825541159) (lf 963856087935975452) (lf 3825541159) (lf 3825541159)) (node (lf 48934106587207) (lf 14965997624) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 9002902918560800620594) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5033517067) (lf 819750800632234030) (lf 5033517067) (lf 5033517067)) (node (lf 7852171285) (lf 1116994970222805032) (lf 7852171285) (lf 7852171285)) (node (lf 6241853473) (lf 1062947377721524232) (lf 6241853473) (lf 6241853473)) (node (lf 1056881) (lf 990902974870650954) (lf 1056881) (lf 1056881))) (node (node (lf 10182836931262867980292) (lf 85764591550480) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1663171) (lf 9150395804158429397038) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 8117477196528920117260) (lf 66527500509225) (lf 66527500509225)) (lf 3359031)) (node (node (lf 51129237020685) (lf 963853888912719896) (lf 51129237020685) (lf 51129237020685)) (node (lf 129207314768011) (lf 1004418174752014344) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194349) (lf 891803990382542886) (lf 16175194349) (lf 16175194349)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 107212853051420) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783114616842) (lf 927827290380402716) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8120901719) (lf 1044957722384859206) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 1044942872669356088) (lf 8255135803) (lf 8255135803))) (node (node (lf 42334217707533) (lf 981891933230809140) (lf 42334217707533) (lf 42334217707533)) (node (lf 135252212596902) (lf 1117010363385823272) (lf 135252212596902) (lf 135252212596902)) (node (lf 1876163) (lf 129751499603976) (lf 1876163) (lf 1876163)) (lf 3326221)) (node (node (lf 5838675991) (lf 5100634128) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768226848834) (lf 981883680853688372) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621465800) (lf 747678905762365460) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3195205)) (node (node (lf 990878240020267148) (lf 7379517368183718068248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 61028197556295) (lf 1004393986301149204) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 129753512869926) (lf 16443662515) (lf 16443662515)) (lf 3539313))) (node (node (node (lf 13355835527) (lf 98966985670696) (lf 13355835527) (lf 13355835527)) (node (lf 11745452175) (lf 102258474057768) (lf 11745452175) (lf 11745452175)) (node (lf 50033349713947) (lf 15839518808) (lf 50033349713947) (lf 50033349713947)) (node (lf 1711438235534524508) (lf 134148203937848) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 5301985295) (lf 1135017070347386952) (lf 5301985295) (lf 5301985295)) (node (lf 11511308765289750364184) (lf 1080962874132037676) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7852564549) (lf 765688906225369100) (lf 7852564549) (lf 7852564549)) (lf 3375389)) (node (node (lf 31337759285257) (lf 1117010363385823248) (lf 31337759285257) (lf 31337759285257)) (node (lf 57730333745223) (lf 9150566945342316298294) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 909808493555810324) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342667)) (node (node (lf 2214830097) (lf 1116976278525280280) (lf 2214830097) (lf 2214830097)) (node (lf 1966280) (lf 1004410480183771174) (lf 1966280) (lf 1966280)) (node (lf 136905641320629) (lf 1098971775351849002) (lf 136905641320629) (lf 136905641320629)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 117660831105040) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 963856087935942684) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443400341) (lf 1004413779524010034) (lf 16443400341) (lf 16443400341)) (node (lf 16577880279) (lf 1044932977064607794) (lf 16577880279) (lf 16577880279))) (node (node (lf 83572078723204) (lf 10939367468) (lf 83572078723204) (lf 83572078723204)) (node (lf 8929043885775664726162) (lf 1080962874132037672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241755165) (lf 1062930885046861832) (lf 6241755165) (lf 6241755165)) (node (lf 2056439) (lf 129755526135876) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 1135043458626453624) (lf 10403094675) (lf 10403094675)) (node (lf 16980025501) (lf 138546787221548) (lf 16980025501) (lf 16980025501)) (node (lf 16040911015) (lf 7748515293456293724172) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 6107127819) (lf 963853888912687128) (lf 6107127819) (lf 6107127819)) (node (lf 1663051) (lf 9298276023513268551766) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1062977065341222932) (lf 16040943791) (lf 16040943791)) (lf 3391835))) (node (node (node (lf 872488965) (lf 89620398833688) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 1134992876326191132) (lf 57728185999399) (lf 57728185999399)) (node (lf 47834326425623) (lf 1004411581708681284) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950812216) (lf 990889780731117618) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624254603) (lf 963865988708352046) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 1080973869248479272) (lf 134702322573461) (lf 134702322573461)) (node (lf 193522637176864) (lf 909801896486043656) (lf 193522637176864) (lf 193522637176864)) (node (lf 3252619) (lf 1099008065007419466) (lf 3252619) (lf 3252619))) (node (node (lf 10268876947) (lf 1116978477548142608) (lf 10268876947) (lf 10268876947)) (node (lf 11953940561512800755778) (lf 819754093328646196) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 108807751456828358694338600) (lf 9002956940865608237068) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178809)) (node (node (lf 10478164982626875817996) (lf 1134990677302935576) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1053962173196812426) (lf 129757338468360) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175177961) (lf 990883183661088806) (lf 16175177961) (lf 16175177961)) (lf 3309923))) (node (node (node (lf 1105927) (lf 878300893853155356) (lf 1105927) (lf 1105927)) (node (lf 129204361715851) (lf 1116978477548535836) (lf 129204361715851) (lf 129204361715851)) (node (lf 66526426882073) (lf 122609103208522) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 1044943972181000248) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771370446980) (lf 1116999922186387510) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772813353) (lf 1135026961187029032) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892547) (lf 6567707499954620760076) (lf 1892547) (lf 1892547)) (lf 3457297)) (node (node (lf 10268893319) (lf 819754091852234768) (lf 10268893319) (lf 10268893319)) (node (lf 127007486189767) (lf 7896134304032744914996) (lf 127007486189767) (lf 127007486189767)) (node (lf 8255266891) (lf 7305676346494193844244) (lf 8255266891) (lf 8255266891)) (lf 3342661)) (node (node (lf 221207) (lf 9150404799263056248856) (lf 221207) (lf 221207)) (node (lf 1504262753983447054) (lf 1004410478975811604) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846315699) (lf 1099008062591500326) (lf 16846315699) (lf 16846315699)) (lf 3309941))) (node (node (node (lf 1122313) (lf 109962102112296) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 117653515894824) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 1099000919389798492) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599021) (lf 129757942186040) (lf 16980599021) (lf 16980599021))) (node (node (lf 13892706439) (lf 119859854393420) (lf 13892706439) (lf 13892706439)) (node (lf 11585104751532957909018) (lf 1080963973643681836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443580645) (lf 7453286323483111211020) (lf 16443580645) (lf 16443580645)) (lf 3490077)) (node (node (lf 48932092846089) (lf 6641530511643681980440) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933166948361) (lf 9150512912042392404040) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135039063399416036) (lf 1098959680723943444) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359055)) (node (node (lf 270353) (lf 9298086838244058185752) (lf 270353) (lf 270353)) (node (lf 63228026183699) (lf 1004423674323501094) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028021) (lf 1062957275608023082) (lf 139104933028021) (lf 139104933028021)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 878287699444989976) (lf 1597573) (lf 1597573)) (node (lf 10847144912192706764806) (lf 1134992876326158364) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16443285653) (lf 129757338812466) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 7453367409167124955186) (lf 16577650871) (lf 16577650871))) (node (node (lf 109961364447366) (lf 119857706909740) (lf 109961364447366) (lf 109961364447366)) (node (lf 3825639475) (lf 927841584031383592) (lf 3825639475) (lf 3825639475)) (node (lf 14832853149) (lf 1062940780651659272) (lf 14832853149) (lf 14832853149)) (node (lf 2023647) (lf 1062960576022003782) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 810731499300257808) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 1117010363385823276) (lf 516143) (lf 516143)) (node (lf 9076870068535266164902) (lf 1062957273594757132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359023)) (node (node (lf 14698127515) (lf 1134990677302902808) (lf 14698127515) (lf 14698127515)) (node (lf 50032947060747) (lf 127558314950719) (lf 50032947060747) (lf 50032947060747)) (node (lf 8855513644349823500462) (lf 8560054953404329705510) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539291))) (node (node (node (lf 1409392645) (lf 963877532842246168) (lf 1409392645) (lf 1409392645)) (node (lf 7046766601) (lf 8043591149838238384156) (lf 7046766601) (lf 7046766601)) (node (lf 135804116164807) (lf 1004423676336767044) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708437736) (lf 1062977067354488882) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 13624369291) (lf 1135002774548742190) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 117653516156968) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 129751499341832) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 1098999263142838360) (lf 3318163) (lf 3318163))) (node (node (lf 99516071190661) (lf 109955994943504) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953940561512599404548) (lf 8855274923874838855732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835915977) (lf 1098955282677694476) (lf 136904835915977) (lf 136904835915977)) (lf 3391803)) (node (node (lf 10537361557) (lf 6715425574329711493144) (lf 10537361557) (lf 10537361557)) (node (lf 51132458688525) (lf 1004410478438940684) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 7305793449980110340134) (lf 7852679251) (lf 7852679251)) (lf 3309929))) (node (node (node (lf 4764852231) (lf 107212853313564) (lf 4764852231) (lf 4764852231)) (node (lf 1053937981793255562) (lf 9150548916650155622428) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526426767385) (lf 1099000918181838922) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846250171) (lf 990902974870536248) (lf 16846250171) (lf 16846250171))) (node (node (lf 85771370446980) (lf 927843788759089210) (lf 85771370446980) (lf 85771370446980)) (node (lf 66524279136297) (lf 810743593928343596) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925283) (lf 7748299120674179547148) (lf 1925283) (lf 1925283)) (lf 3195157)) (node (node (lf 14429642899) (lf 963869282075574288) (lf 14429642899) (lf 14429642899)) (node (lf 7896134315035445444742) (lf 9298122882434240004148) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 7231925398996240449556) (lf 16846266603) (lf 16846266603)) (lf 3260743)) (node (node (lf 1269911) (lf 7896107267041817853976) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 122605479329812) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867061) (lf 882798990016839722) (lf 68727597867061) (lf 68727597867061)) (lf 3424633))) (node (node (node (lf 40133315338245) (lf 113260637044776) (lf 40133315338245) (lf 40133315338245)) (node (lf 1466419) (lf 138546786959400) (lf 1466419) (lf 1466419)) (node (lf 138003407790235) (lf 5460866824533992112136) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980549853) (lf 7748524331441874059332) (lf 16980549853) (lf 16980549853))) (node (node (lf 18143082815497) (lf 138551552344140) (lf 18143082815497) (lf 18143082815497)) (node (lf 16845856947) (lf 1080966172666970156) (lf 16845856947) (lf 16845856947)) (node (lf 16443547845) (lf 9002812825677532119052) (lf 16443547845) (lf 16443547845)) (lf 3490079)) (node (node (lf 84628054252200188107210760) (lf 8043483061248158040088) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12101532535098123534344) (lf 963883575726948428) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 138554573168868) (lf 8560172037099036901396) (lf 138554573168868) (lf 138554573168868)) (lf 3539279)) (node (node (lf 3557138473) (lf 8855419023669752184856) (lf 3557138473) (lf 3557138473)) (node (lf 12470512453668770955282) (lf 122606955462698) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980549861) (lf 9002956957358282653738) (lf 16980549861) (lf 16980549861)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 107212584615960) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 837755296490553372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 134154513055892) (lf 122608834625592) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528440295481) (lf 1062957276144894002) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2885787659) (lf 138549404860460) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 1135007169977434152) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827035) (lf 801715504221143048) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 1062977068696666182) (lf 8658067569) (lf 8658067569))) (node (node (lf 29139004497941) (lf 981868287690473488) (lf 29139004497941) (lf 29139004497941)) (node (lf 614467) (lf 1117024657037197356) (lf 614467) (lf 614467)) (node (lf 62129454227497) (lf 8560181039900245147660) (lf 62129454227497) (lf 62129454227497)) (lf 3522863)) (node (node (lf 14698111115) (lf 837753097467297816) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 122604673761288) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 202318730371182) (lf 8560090982201348735014) (lf 202318730371182) (lf 202318730371182)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 1135014318682636312) (lf 4630683653) (lf 4630683653)) (node (lf 25841543503883) (lf 819740899189112860) (lf 25841543503883) (lf 25841543503883)) (node (lf 1108007568553951382) (lf 1004413780866187334) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 909834881834975288) (lf 2056315) (lf 2056315))) (node (node (lf 42332338626571) (lf 107214463926324) (lf 42332338626571) (lf 42332338626571)) (node (lf 100617327796375) (lf 138546787221544) (lf 100617327796375) (lf 100617327796375)) (node (lf 13060808272824844976194) (lf 891787498916200456) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3260681) (lf 1062977070173061212) (lf 3260681) (lf 3260681))) (node (node (lf 12147990677) (lf 136347495235600) (lf 12147990677) (lf 12147990677)) (node (lf 1630279) (lf 8043681235024925491252) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 1062977064804352012) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522875)) (node (node (lf 10537312397) (lf 7896017195049270280216) (lf 10537312397) (lf 10537312397)) (node (lf 1495237412451287052) (lf 1004423672578670604) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7718199347) (lf 1062958374851231782) (lf 7718199347) (lf 7718199347)) (lf 3441009))) (node (node (node (lf 10134560903) (lf 1134996726765027356) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 9150666010240467468316) (lf 1433647) (lf 1433647)) (node (lf 67626206978123) (lf 129757339074642) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227619420) (lf 129756465610808) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3154255887) (lf 1135009371618508858) (lf 3154255887) (lf 3154255887)) (node (lf 66524279119897) (lf 900818886352863276) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876069) (lf 747674509863337996) (lf 1876069) (lf 1876069)) (lf 3375385)) (node (node (lf 7896026202252887867526) (lf 1135006070465789968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1646665) (lf 9298276004821570879540) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 8560090972305744085012) (lf 16040943787) (lf 16040943787)) (lf 3162443)) (node (node (lf 1826967) (lf 927825091357147160) (lf 1826967) (lf 1826967)) (node (lf 1687752) (lf 1099000914557960212) (lf 1687752) (lf 1687752)) (node (lf 13724936101522781798452) (lf 93464394399786) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 136352529055784) (lf 40134926082057) (lf 40134926082057)) (node (lf 32439284424723) (lf 1135002771930857512) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 630578720528236552) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 9002902928456405270596) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971784712) (lf 981902379597906006) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1126002723126591642) (lf 1080973869248479276) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047274535) (lf 945832893065134092) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 84122707067016) (lf 83565836828696) (lf 84122707067016) (lf 84122707067016)) (node (lf 15638012103) (lf 1117010363385823308) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 891794095985967124) (lf 7584211023) (lf 7584211023)) (lf 3342675)) (node (node (lf 3557138437) (lf 9298275989428408090648) (lf 3557138437) (lf 3557138437)) (node (lf 16309248211) (lf 1004418177033715754) (lf 16309248211) (lf 16309248211)) (node (lf 8121147507) (lf 1062977066817617962) (lf 8121147507) (lf 8121147507)) (lf 95668450738192))))) (node (node (node (node (node (lf 155655) (lf 13086851088) (lf 155655) (lf 155655)) (node (lf 1315106070263562244) (lf 900805692213231644) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 14832787605) (lf 122607492333618) (lf 14832787605) (lf 14832787605)) (node (lf 16712130791) (lf 945853783786061874) (lf 16712130791) (lf 16712130791))) (node (node (lf 79791760605869320014209028) (lf 107214463729708) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 133603213598867) (lf 927840484519739432) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241869853) (lf 666607515399782408) (lf 6241869853) (lf 6241869853)) (node (lf 974959) (lf 9002956971651933814852) (lf 974959) (lf 974959))) (node (node (lf 5570256915) (lf 1135026963804553306) (lf 5570256915) (lf 5570256915)) (node (lf 1482909) (lf 119852807847980) (lf 1482909) (lf 1482909)) (node (lf 15638257863) (lf 1098955282677432332) (lf 15638257863) (lf 15638257863)) (lf 3309863)) (node (node (lf 3959660571) (lf 900803493189976088) (lf 3959660571) (lf 3959660571)) (node (lf 128106595131529) (lf 9150566962934502342742) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194319) (lf 1044916484390453268) (lf 16175194319) (lf 16175194319)) (lf 3490135))) (node (node (node (lf 1597587) (lf 878301993096364056) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 981870486713892892) (lf 2751782921) (lf 2751782921)) (node (lf 48934106587159) (lf 127558314950712) (lf 48934106587159) (lf 48934106587159)) (node (lf 70926621024345) (lf 9002920932959310135346) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9597722763) (lf 837765199141748782) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530132) (lf 109956263641128) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 193522637176920) (lf 9002812823478508863496) (lf 193522637176920) (lf 193522637176920)) (node (lf 3162371) (lf 129755928789066) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931263069331460) (lf 85764859985936) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1728707) (lf 9150512897748741242926) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820872) (lf 1062960572129689612) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3424567)) (node (node (lf 10477894764999764770828) (lf 981868287690637336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053962173398212802) (lf 122604674023432) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194345) (lf 909818389160460326) (lf 16175194345) (lf 16175194345)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 783715955829489692) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380184383498) (lf 963856087936237596) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5973401625) (lf 129757338976326) (lf 5973401625) (lf 5973401625)) (node (lf 16980599027) (lf 129755525972024) (lf 16980599027) (lf 16980599027))) (node (node (lf 42334217805837) (lf 1135014320561684532) (lf 42334217805837) (lf 42334217805837)) (node (lf 135252212596886) (lf 1135024762163740712) (lf 135252212596886) (lf 135252212596886)) (node (lf 1876131) (lf 1098953083654438920) (lf 1876131) (lf 1876131)) (lf 3375377)) (node (node (lf 5838659591) (lf 117653515894800) (lf 5838659591) (lf 5838659591)) (node (lf 98531217785703672605851654) (lf 1080962874132234292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449416) (lf 8560036929110215540756) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3227973)) (node (node (lf 270363) (lf 819738700165857304) (lf 270363) (lf 270363)) (node (lf 43435743043599) (lf 1004396185324437524) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 8560280133385698639910) (lf 16577880275) (lf 16577880275)) (lf 3178869))) (node (node (node (lf 11208417415) (lf 98960543219752) (lf 11208417415) (lf 11208417415)) (node (lf 16040452267) (lf 109955994976296) (lf 16040452267) (lf 16040452267)) (node (lf 12765561280206010400794) (lf 134155384815704) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 139105067245805) (lf 1044956066809086008) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11745222795) (lf 113260637044812) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 1116991671687872556) (lf 1531963) (lf 1531963)) (node (lf 958565) (lf 801717703244398604) (lf 958565) (lf 958565)) (lf 3391773)) (node (node (lf 48929945329673) (lf 702645107438092312) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166964745) (lf 9150548933142830039098) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091627) (lf 81369766494228) (lf 139104396091627) (lf 139104396091627)) (lf 3375437)) (node (node (lf 270365) (lf 1134990677303197720) (lf 270365) (lf 270365)) (node (lf 1728595) (lf 1004413778718703654) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 7305793452179133595690) (lf 16980549875) (lf 16980549875)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 119857706909712) (lf 1138821) (lf 1138821)) (node (lf 30239321546759) (lf 981870486713860124) (lf 30239321546759) (lf 30239321546759)) (node (lf 16443482309) (lf 122607492595762) (lf 16443482309) (lf 16443482309)) (node (lf 16577880247) (lf 129754317914162) (lf 16577880247) (lf 16577880247))) (node (node (lf 900803497552822404) (lf 13086851116) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061900174174208146) (lf 1135006070465789992) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8389369885) (lf 747672308692598792) (lf 8389369885) (lf 8389369885)) (node (lf 2056431) (lf 1062970471492583492) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 702645106632753168) (lf 12013707411) (lf 12013707411)) (node (lf 138550948823196) (lf 1080977167783411756) (lf 138550948823196) (lf 138550948823196)) (node (lf 16577781959) (lf 882782498684698636) (lf 16577781959) (lf 16577781959)) (lf 3309867)) (node (node (lf 6107389979) (lf 981868287690604568) (lf 6107389979) (lf 6107389979)) (node (lf 50033081294923) (lf 9298276037806919712880) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 9003056024455457079316) (lf 16040911055) (lf 16040911055)) (lf 3440987))) (node (node (node (lf 1409359877) (lf 107212584878104) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 783712102170083356) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104419557713788950) (lf 1004413780731969604) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445145505848) (lf 129754318176306) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476787339) (lf 963877534318641198) (lf 11476787339) (lf 11476787339)) (node (lf 16443154581) (lf 1117002666804314152) (lf 16443154581) (lf 16443154581)) (node (lf 193522637144096) (lf 74772696727560) (lf 193522637144096) (lf 193522637144096)) (node (lf 3260675) (lf 129756465659986) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 2953117712) (lf 10537312403) (lf 10537312403)) (node (lf 11953832472922519257092) (lf 7896026217641687826484) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751488355205487591464) (lf 990868890010189836) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3211577)) (node (node (lf 10478164980977407000588) (lf 6641611576436974796824) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8634058124478159274122) (lf 1099000913752653832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 1044926379994841126) (lf 1974509) (lf 1974509)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 878301993364799516) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 1134992876326453276) (lf 129205167022219) (lf 129205167022219)) (node (lf 8120901705) (lf 1004423676739420234) (lf 8120901705) (lf 8120901705)) (node (lf 16846315739) (lf 129755660206136) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771370446980) (lf 1135014320695902262) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772813337) (lf 1117024657037197352) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892515) (lf 666609714423037964) (lf 1892515) (lf 1892515)) (lf 3490065)) (node (node (lf 12282175639) (lf 837768490630152208) (lf 12282175639) (lf 12282175639)) (node (lf 127008023060679) (lf 9150512901047276126260) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266859) (lf 7748398204264028389396) (lf 8255266859) (lf 8255266859)) (lf 3162439)) (node (node (lf 221199) (lf 9297978751853001097240) (lf 221199) (lf 221199)) (node (lf 13893198023) (lf 1004411578487455764) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 801734195918815274) (lf 16309182643) (lf 16309182643)) (lf 3342709))) (node (node (node (lf 13745036271623) (lf 109955995164712) (lf 13745036271623) (lf 13745036271623)) (node (lf 1071952929991475342) (lf 119852807585832) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 138003542139083) (lf 129757943160936) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599005) (lf 1099005860212703288) (lf 16980599005) (lf 16980599005))) (node (node (lf 13892968591) (lf 131954482479180) (lf 13892968591) (lf 13892968591)) (node (lf 11585104751532957843482) (lf 1116992771199516716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241477) (lf 7748434228663000907788) (lf 15638241477) (lf 15638241477)) (lf 3522845)) (node (node (lf 84626873552489231146975240) (lf 6715317487938654404632) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 57729259970569) (lf 8043744296414825070664) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957302051044) (lf 7305793440084505690132) (lf 131957302051044) (lf 131957302051044)) (lf 3408207)) (node (node (lf 1368227) (lf 8043744270026546003992) (lf 1368227) (lf 1368227)) (node (lf 12470512453668972421186) (lf 129757338714150) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114405) (lf 1062958375119667242) (lf 16712114405) (lf 16712114405)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 89620398538776) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 783712100156801052) (lf 127005875364007) (lf 127005875364007)) (node (lf 134155184259268) (lf 1098976173398417458) (lf 134155184259268) (lf 134155184259268)) (node (lf 9150697582724241866934) (lf 7748515314347014651954) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 109961364447364) (lf 131952334995500) (lf 109961364447364) (lf 109961364447364)) (node (lf 31339638579221) (lf 963870381587218472) (lf 31339638579221) (lf 31339638579221)) (node (lf 139103053766813) (lf 765686707202113544) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 9002920943954426413126) (lf 1958111) (lf 1958111))) (node (node (lf 14161240211) (lf 819738698689216528) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 1080983764853276716) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7748524300655548481548) (lf 1908841) (lf 1908841)) (lf 3408175)) (node (node (lf 12550627475) (lf 783709901133545496) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 1004384089891045384) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1062942981688213542) (lf 1974385) (lf 1974385)) (lf 3318163))) (node (node (node (lf 106501) (lf 981891931351760920) (lf 106501) (lf 106501)) (node (lf 57728185999369) (lf 8855247889082935050268) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804116066455) (lf 1044957722250641476) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712122612) (lf 9003056040948131495986) (lf 16712122612) (lf 16712122612))) (node (node (lf 13624500363) (lf 819754099167117364) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 119852807847976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 1098953083654176776) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 129757942186072) (lf 3326211) (lf 3326211))) (node (node (lf 10268876933) (lf 5100601360) (lf 10268876933) (lf 10268876933)) (node (lf 15369576645) (lf 9150422829054728552500) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803301) (lf 8560280119092047478796) (lf 136905372803301) (lf 136905372803301)) (lf 3440955)) (node (node (lf 121506572230805) (lf 7379508360984463310872) (lf 121506572230805) (lf 121506572230805)) (node (lf 51132458639373) (lf 1004411577950584844) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 8560172046994641551398) (lf 7852679219) (lf 7852679219)) (lf 3285391))) (node (node (node (lf 4764917767) (lf 963877533110681628) (lf 4764917767) (lf 4764917767)) (node (lf 1053944578863022218) (lf 9298122869240100470812) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12691900403601495359512) (lf 122609640079442) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16846119099) (lf 129755928674360) (lf 16846119099) (lf 16846119099))) (node (node (lf 10470137988) (lf 963877535123947578) (lf 10470137988) (lf 10470137988)) (node (lf 66524279136281) (lf 95662612267052) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990851) (lf 666609716570521612) (lf 1990851) (lf 1990851)) (lf 3277077)) (node (node (lf 12282159239) (lf 981883680853491728) (lf 12282159239) (lf 12282159239)) (node (lf 8486430125394151096454) (lf 9298140896832749518900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 7305712375291212873748) (lf 15906726091) (lf 15906726091)) (lf 3293511)) (node (node (lf 1269903) (lf 8043681219631762702360) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 1004423673115541524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 891806189405798442) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 117658683621416) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284441139) (lf 810743593928343592) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956933029675210) (lf 6124949611188743929864) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980484317) (lf 891820484265033796) (lf 16980484317) (lf 16980484317))) (node (node (lf 10035172900632860393480) (lf 1117005970372755534) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12550758555) (lf 1116994970222805036) (lf 12550758555) (lf 12550758555)) (node (lf 1099008067021611204) (lf 882782497342423052) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3522847)) (node (node (lf 84628054252200188107194376) (lf 8855139800492854706200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 13490512069) (lf 981897974504865868) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 1062957274131628052) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 3020234757) (lf 9150566928849641881624) (lf 3020234757) (lf 3020234757)) (node (lf 14698602707) (lf 1004410480452206634) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 129753781305386) (lf 16980549813) (lf 16980549813)) (lf 95668450910254)))) (node (node (node (node (lf 1204363) (lf 783715955561054232) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 900805692213264412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1098999269451923604) (lf 122609103093816) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 70926621122665) (lf 9002893911361545863218) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5033271307) (lf 138551552344108) (lf 5033271307) (lf 5033271307)) (node (lf 3825639445) (lf 102259682132008) (lf 3825639445) (lf 3825639445)) (node (lf 1827031) (lf 7231925392399170682888) (lf 1827031) (lf 1827031)) (node (lf 1056893) (lf 1099008064738984006) (lf 1056893) (lf 1056893))) (node (node (lf 10182728842672787832836) (lf 1080947480969019408) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 680003) (lf 1135039055815114796) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 1062958373106401292) (lf 66528037642313) (lf 66528037642313)) (lf 3162419)) (node (node (lf 14698373275) (lf 900803493190008856) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 1004410478170505224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723048) (lf 1062947379734790182) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3473761))) (node (node (node (lf 565253) (lf 89620666974236) (lf 565253) (lf 565253)) (node (lf 32438613270539) (lf 837755297698627612) (lf 32438613270539) (lf 32438613270539)) (node (lf 1108007568553853078) (lf 1004418178912763974) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 945863679390810168) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944059559941) (lf 927848737702264884) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968418983) (lf 1117005965339246632) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892581) (lf 1062960571861254152) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 9003056064037875679324) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 138546786926608) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 47834058006599) (lf 8855337974269622157364) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117024664621465828) (lf 9003056020057410568204) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3350935)) (node (node (lf 121506572181645) (lf 8043591147639215128600) (lf 121506572181645) (lf 121506572181645)) (node (lf 1495245658989871116) (lf 1044957718492545036) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16577896691) (lf 8560235097389424853030) (lf 16577896691) (lf 16577896691)) (lf 3457393))) (node (node (node (lf 11208302727) (lf 10939105320) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 95660598984744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398212635) (lf 1099000918718709842) (lf 51133398212635) (lf 51133398212635)) (node (lf 1711438235534573684) (lf 120952453791800) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 5301739535) (lf 1135014320964337722) (lf 5301739535) (lf 5301739535)) (node (lf 66524279021593) (lf 98961147199532) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852597349) (lf 8560036924712169029644) (lf 7852597349) (lf 7852597349)) (lf 3408153)) (node (node (lf 1253401) (lf 117653516156944) (lf 1253401) (lf 1253401)) (node (lf 48933166964805) (lf 7896107283534492270646) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 1062947378526830612) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 1826959) (lf 963853888912982040) (lf 1826959) (lf 1826959)) (node (lf 16107815112) (lf 1004396186532397094) (lf 16107815112) (lf 16107815112)) (node (lf 13724936103172250566708) (lf 990885382684344362) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3375485))) (node (node (node (lf 79791760533807327459983364) (lf 138551552344104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 63225878470707) (lf 819754091852234792) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956382669815962) (lf 8117197971152999383048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056831) (lf 909834882774548548) (lf 1056831) (lf 1056831))) (node (node (lf 1224996691971768328) (lf 1117010366271782998) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1532085) (lf 1117002666804314156) (lf 1532085) (lf 1532085)) (node (lf 7986798663) (lf 76971719983116) (lf 7986798663) (lf 7986798663)) (lf 3309861)) (node (node (lf 10268885140) (lf 783709901133512728) (lf 10268885140) (lf 10268885140)) (node (lf 13490512009) (lf 1117012562409111628) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 9002902902068126203924) (lf 7584210991) (lf 7584210991)) (lf 3359063)) (node (node (lf 6778429485) (lf 85764860084252) (lf 6778429485) (lf 6778429485)) (node (lf 14698569875) (lf 122606955724842) (lf 14698569875) (lf 14698569875)) (node (lf 8121147479) (lf 1099008062859935786) (lf 8121147479) (lf 8121147479)) (lf 98966985670672))))))
set_option maxRecDepth 524288 in
private def p29693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39941968caf006212ec729831d046a15c46d584fd009e3c8c720836f0dae1aa4381821505661aac1038293054a0a6c6b38e551c111aae1b786fb0d561ec435845719e460cb4657823500623cec73284dd098e130c72085710d6a081c14982a50536359c704810f051e0a34178815b1bba3c8467f8047037a060409f46b5865a32bc720836f006212ec729831d09ba1ad22b8c32d195e39041b785171e7613dc01884bb1ca60c7426e84c5097e1b0c035835906b60f4c1ec85710d6b1bfc35a874b066515c61968caf046a00c479d8e6509ba131c26184c1184a081c14982a5053615c46b38e090cda043c14682bf0d311b0e1968caf1c820dbc01884bb1ca60c7426e86d70d521b0a36bc74306651b0e1968caf1c96014428b838b1c820dbc79d84f7006212ec729831d0e9e3ba41e185af07bd1ac627e822f009e084c7a2852a8d5b097413944bb8976131426086ad0636392c1e783aa8d5b3cfc25d832d195e0dbc35687430d521d3c26284c11e660eaa356c4dd066512ee1968caf09ba02b467f802d1e46390418c836f06660cb465780ad19fe00b405b8ddd04b213743a586b50dfe0d1611a8204865b3cfc79d8e650d8616dc70485b51cb212ec25c86b10132007c00784dd098a130c6128329068a397c36b8f25065a1d0c354875d0d5a33fc05680a9014e394c1ce8459080210840de82a91dd60432356c3451cbe1ac436b83290d5a3c9a1a2cf3b1cca1b0c2da8e590d62007c26284c31e2a394c056846d19fe100401c84231e7639942da8e5908da12ec25b84dd098a13041d383c3079e392c1b08333068a3bc43a14f158d623c5467f800f0386035a793cf3b0a2e13da78ac3291e76145c1d986ad09ed1b5e1db83b11e691b0e3618e6309e6390435886d719fe0edc72f87478b5e1c2e33b85748daf003c0568e5301ae0ec40e18e5e8d87398c2798e4106321ac404c8017001e137426284bf184a3c9479b87430d521d743d386ad19fe02b405480a70156394c6ee8551097a0e6c1e184fb1c960d6c775808c8d5b137479d8e650d6213cc7208f251e6e1d2c35a86ff0e8e1ab43618f47003e005c26384c31e2a394c36b8ddd1e4e081c149829b1e5e382236bc74b0d6a1bfc3a186a90e1613cc7208099002e131c25f8f2104b2154411482450dae36aa78ac099003e003c61280b7016a02c46ee825901963c5410481a31ace0a4c78d813e9e6f0c641964f11898a12fc1bf83568daf097410f46b19e76399479e86d70d623cfa36bc4c7098a0a9414d8d671c12010c08780288d633cdc79d8e65098a13047a586f90d521ddc3588041008633fc6b383b3076e394c72f8f1107591ac67a586ff0d6a1d2c37e86b10dae00fc18c8f3d09ba131c262802902023d0c6b3833302460d740af808e9e87040437f86b50e961be4354877706323cec73284dd021e04447048e590b6e0fcc19984231e853d2e01f8f3d09ba081c1048f271bba096467f8f498082034279bc03f06323cf479d8e6509ba3cdc020804319fe359c1528f190e961ad437f8f15040e09647938ddc9e6f00fc79e8f3b1cca137426384c500520cd43a4874b0d621ad436b86ff1e6e37747938207054a3d2279bc03f1e96040412c8cff1e6e359c06682a5034604927a5c2091e2a3d2614d8d67021e382219ac31906693d0e26284bf06ba0d841ac8e4a9e7b3cf401b8f4319fd3d1e279803f1c813d0606681b303c13cf679e8f409e8b09742cb82729e87017402d800d184a03340dc81e09e83017c6d5805d00b6006479d8e6509ba131c2618c250452081c149829b1c120a3c17981e09e7b01847258f3d1e7f3c8c7204f3d8dfe1ad43a5831b09ba0d841994f3b89e2398a794cf290e153ce60238f37837a0332793c4c7097e08a47934f2586ba3c9279ace53015a33fa799c3c3079e392c27d8051068d3cc630a815b058d3cbe178828e9e4b3c94796ce6109d6398a792c017001e0dbc7924f1d81523c72795c75d1e531f6c3a14f279b56098c10f4f25812232ba791c4f31cc53c8601c82591e3f13a41024f1d802e003c053808f1e3705e40f04f1989ca00f419a4f17820a049278ac4e7054a0822789c61502b610f2788c45908da3964787c31f0b6a04141fa4f0d8dfa3c2e3db86d69e1318c434c4f0780920cea782c1450bfe05d43178f038dc61e8c3ec4f018c9611ea04bc0ab0199025604b800d01293bfe1928563016e0eaa086c13f0217043408581e09dfb10dc30b4eef9dde1c0a77dc4a10b260f5a721c1f3055a390a77cc5b705011c260a7817a8d731ae43844ef78e0e1d5e3cb87569deb1fbc3dc4ef38fb61d72778c6a90e9d3bbe3ed87ae8ed71f043b54eed8fb61c2a775c15103c11cc635c87308ef31ac43bc4ee989f60d1a773c6ab0f613b9629684b70bad3b8e2778ee28ea31aac3a847058fba1c12771c32107060cea770c5b10a813b7e350862c9dbb1f6c381470d8fa21c3276dc1eb00ee3b662568ed781fe3b563cf86cd8f821b32769c15502b200a22bac575098215c2768c15702a600a2767c14d029600a2766c64b032a11ea765c0dd01f93b2603582209cab043c146426d83de09b41284e43821e17141464e3d9c7a390c1d98e549c7b0ed41db8e3c9d8f27942238b7c9d8b395c1d98e46997b0d841b7836b19790cbe18c832e98eb00c401d803718e93b0e69983b71d65) (ReplayFast.packedGroup 6 0x1e6a7f1cfdd1fc33b5407e4ed983da031476c4fdf80b601740f04fd38d661bd27c6c4eb0a7d3e1657380c11e4b3c940d64ed79dae3f727bac1d30f551f1607d859d0da31b443e24f67808203347b0c01701193d6e2728fc09eab0d2c21f4f4d81be03f27a5c69f1e83123c2554f3f8f7e1672782c2ef1dcb1cf43d247f58232173c14747f3808e3d023f8c4df1dc91fbe0f78fd28fdb07bc7c641a983ce06a23f1c3251e991f862268f048fbb1a747aa47db80663dd23ebc3151f091f460a78f668f8307bc7ad47a386323cfa3cbc03d1ec11e4e2a88f4a8d7700f435d425f862a097a1cfc31d073d0d2618d834885730c4c15c4261862a09821cdc31d07350aee18982ba85d70c44175433186320cc23a0c03d065d0fce18f83f2868f0c6c1a343ef863e0fba1f8c31f07e11bc63a086f08e7b1d0439e471d8e821c72368c7410da1074e3d181d28ddb1e8c37647738f461dca39fc7a30f251b3e3d186ce8dc71e8c371400b8e7e002a380c73f0e011b1639f86c48d831cfc36046b38f2e1aca3bdc7970ef51efe3e087be8ee31f043b847198f821c62389c7c10e251c8e3eb87228f071f5c3c1475b8fae1d6a3e5c7e30fc11e363f1878c8ed31f8c3b447358fc61cd23d4c7ef0f511ade3f786b68f171fbc3c5477f8fde1dfa3b6c7ef0ed91cce3f787328e4b1fbc39247b78f6e1f2a3c4c7b70f111d863e887608e5f1f7439746f78fb61bda353c7db0d4d1dde3ed87768d171fc434547ad8fea1a2a3d5c7f30d151ea63f6868a897b1eac25e47a78f5212f237bc7a709791bd63d684bc83a71bd40e946f38de6074a378c6f703a51ade37881d280171adc00546b38d66002a357c6af00151a9e353800a8dcf079c256879b0fc61b9c0c381ab0fc2190433087990fde1ccc14e82ec85d30c4417442ed86220bb2177c31105dd0e6618e8398873b0c741ce43f5863e0fd27ddc1f11f753ede24e8fb69e0312747804f8983de3e227b7c49f1edd3e460f88f909fbb07b47a94f6b8aa23daa79dc3251e753cf61928f3c9e87173c7a14f1986323c62788c0611e211d76188875c8d630c6c35846d786421b5a783c3211e0d395624e8e549d9b125c76643d789420f5a128c1f104a109560f8825484a707c4129433b86420cea23bc49d08ed0ebe19283ae87530c941d443a7864a0e9a110c1ef044108760f7821c844707bc111425783e2095a136c0af04d90a260f98288851b07cc1464401864e100210dc1ef04350d6619183588883127c220443f893e10fa21ec49f08790a460f98290851707cc145428f83e60a3a1adc32306b50d5e191835686a70c8c1a9435586460d521d5c32507550eb619283ac8873127c21c443b893e10ea23fc49d08fd11ee24e847a88f3127423c447d893a11f27d9c3231f653e0e0f88f829e27127c78946c383e61b0a7edc0491dc53f660218f8b027d3f5e27685f89fab1e74370c7d70dc13f4e76482210a120e2a7e8c13302f93f3e01e83329f9b3d7c1994fcb820a3e5a7e4c4ed0a7e3f1e26585f88f0f1e8c3c347278fae1c9a7e2c06303c13f0e3e685da9f83176c7dfc3330f9b1d2c3e64fbd82063e5a7ddc265015e09527dcc6d90f993ede0ce8f009f6b017c035838a9f6701ac289835a81d703ac073802886670c641994fb1899a007410f4faf8c163eb60a782c69f2705447c94fab830e06aa7d4c1e70f4a06ac377c7410ddd3e9e28485429f4b16142c184da9f47053c1614fa18f3a1f563eb87d49f3f142429f4f9d80be3e6e021808c9f331a3433c4f97863200f40918f5f06653e56193832108393e4e24f8611069e10fa7c8c3250ac6136a388c73f0e213e3e00a801d01193e367c38f889f1700640464f8980be08827c3c5110a1a1a6235fc7970d7d3bd60f7850904393ba606e83130afe1a94774859f0e2b3bd438a4f8581ba09827c1c563016e095a7c0c69b0baa19827bfc4e10a59090e04e82429efb16442c684da9ef7109422b4f79813a091a745c38b07a60d6a73bcf791d160da473b4f7986de0d8c74c4f779eee05b40b38cce9eef33fc0b28cd69a4f34e469383b11a293dd61b784e106653dce34686389ee31a743304f6f82a210f2747c3b507663a3a7b6c1d502f93dae05282468e971e5c3a54f6983aa060236cc7970db13d9e0f9814d02260884265828c9ecb0b7c2ed4f6389e219cc2fc4f6186320edc0d28f190d763d7e3a686db8e7e1b6a7aec4c909961962764c5131d913d6e27585090c8d3d66242898e9eaf1f843f187ba9eab15fc2ce4f538d4a12b27a8c6470d313d3e19184a1093e0d6a7a6c26f016203bc1d54f4b814a091238fc7db0e3d3d1e11882271b453d162738e929e87046420042b786260ada79fc03306613cf605683a89e7706540c983a89e6b1fbc38a41a9895a06a4799c79b1e5f1f8c3734f2d82a20602324c6a50afa0f342cf8ef50ed9191e324864709b5035e2438b0681a7034c00780d6843f07bc10f4ec983de3b22793c4ed0bd614fa792c1cf01f53c8e0c4846a9e2b15fc2cf4ee98afe08341304e558c9e0ff423d47a18f461e823d8c14f03011d76322818f05d91d3e32a85830d311c0e24e86570d311b5e025833a8d87173c08c828c8d770a7408181248d6b138c10346b18a0201641a446ab81021aa637d85718fba1aea196c32d1e5912ee02080ce865b137426384c31e76)) (q (ReplayFast.packedGroup 6 0xec14f81652275457e29d8632a2bb132400b8222a2b7005c067515982da020a8abc5b107b545561e78efea2a701841ac5151814a15441ce514f8b5a15d28a6c4f5229701141c2833aa29318842ed51478e561b8c0b951458232173c1485143808a0cea8a0c71d0f593d967dc81228e4316dc081914105021c8438f86d90f8e3d94091514185a60b540918fb90bb544fe2e2828aa27b0db4199513b82463c3435a513986d213ec0288348a26f048c7868206a26b0d8427d8f7ea26700fc87b51318b7a04241f9512f82d2048a896c2092257176c894c7b70df93b8e0228ee2a24f16dc2ed5125827205fa891c05f043543ee22690fa86230c4432087a8a24300fc79b9061a08208122e6c5cd20c1447e3208662a23b13d4783511b8bce17d47be51198bfe1124315506381ca418a84ec15102f9426684c865c8e7f1e8439f84ad038e11aa827c4850c7e1a7c0f3909d209d445e06f87850efe1dc43cc83cd0cfa440288ac36b1efd444e018823109ce0a84888c0830d52081a887c1450d4644360f5910b82e61b843ce84aea213067c32b847aa20f17ac31b509f8d3e427a882c1870c820bb2881c69f090a12b2839c1ed20e544060f684aea1ff180c0a482b8a1fb123c0d650fb828a17fc21750f98e4e1cda87bc4e9066543d67f28664a1e7114c2238b8ca1e315f42ce46eb8f7e1baa877ccb502ce35aa80dd01b09553cfe0f38f3ea1af0b5c86b50ed85ae050c30082b8a1d7101423f50dfa1be39b43128ec0a1bf18843148e70a1b7436c86f50e9a1ce2c6c2438a2ca1cf12142478a26a1b7114486d50e588862632220c15b0881410e0f5904292f712144bd50e38c7e40a2870c1eb02e9437e86e8b7108a6275286ec445088e276286dc44f088627c286cc5ff0c59435e0a190c89d53349c7478ea8a1ab114c76350d3888a25ca868cea71a660ecc74643758a460dd252dc48b091a120c52d50cf87ee10e2866d0cd0916123c4b850cd93ce12344bd4ec39d863a22865c3890a89432635181eb08a6410a84ac1492129431e2ac8254a18b063c39982ee9e7f061c322848705de423c0d647b989221a740f3904f1e7e40a22a3c7a90f7115162a284bf0a8d3c960f286cf0dda3c92860c0c32181430e06f90c183ca42fe82790bd9daa03ea3e2c6a503da1f1285dc12d026e00a2379c6f301f505860f680fd0d8e1b3435b879f02c212ba85cc3f708793fd67fa81a6a16f013c10a50b58ac2095a859c1e7209d42c631f8662a15f423c0d550ad8086023a855c7710f3d0646161860f051d04be0c8812f038942a613b875ca14f09dc1764f719fca3dc2852c10f0511428e0ad843ea143054421f509f895642767f28660964f037c06e8b26a13707a43e250298d3e40a284ccfe5095911e6193832508f1425e0e880fca12b180c15b5093803204fa848d00b034d1dd63788774a11f1bb439d4f3f8f3e1a0c79f46e7891e1b9a846c1511ea9422e36c870ea1130fdc78946b38d661c3a843cee70e8942160218fdf0051420e7ef808ca1033f94255507f8a1e0d6283ec3e7083941ee0a7817ea0f31e0c3ce50779daa41423c6c78d0f3541d60f4807701f941ce06f80faa0e3410419947c58afa037c3e2506f8efe1e6425741938322064c01442bd83c20af413746f38d9a1bca3b7c78d0edd1ee63dc859ca0db04cc0bf4177895e3f540bb506b9e560cca834c57f1e7e1e7a833c60d0d3141961c790638b020f2a830c5c90d31417e2c0825ea0bb14b482dcee70df541663d084aea0af0fdc23d868d0879415606e857f0f89414e0f28ae7209d414606e80faa09f123c826c69f09593c563cf87bf0d9a1e6479a80dd0afe3c543eb822f01f9412e0c3864105dd3bae2ac82528263127c7754129826204a4014504984760bba823c7730f5541160998182a01340242ce5043895e3f540ba4fe78d4a3f9c7ee50418e021d3281fc07908a203fc81eced5095d40ee79a86c6a07319141c7846aa06f3b44164503581ca0f3280ec48f16b9406632b847e96bb079c0608fdd203a2d663cf81cf16931b3407d4b3788860cfc592c603029210c2573c641091e1a7c7f34a398f96198a3f5c57d20310a1e3288197050e0bf2377c6ef0fd5256e5ae830b16922d745ac8a3903ce1234181827115ce2cdc4ad8b25018e061c06e9033835a3fcc07d50318bce19e2817c1db02f940b60a782c89f0b017c10f4b5d96ba256c0f68f8514720c0459b8641169240ae34f848b20533f9c2564f8583da1a7c24784ad0f361e7c79786cd1f09409e284821ea04b065423e50238c7e11aa810c673084140760f3901ca03f04cc0e250078d3a407c7ee47dd8c821f742bf823b0f723cd4399900704bd16860cf865708f9166e2d0867d0b35404e0f384ac96b32d245ac86a520422d74809830b1471404e0f3848d095a1e6c7979012a0431a94245901f1fba256a80fc79b0f3e1f2c3df86630d06167280ecfdd20373ccc0d6501981be0f2a80bc0df1fc1405636680fca0270c0c5738b37018e40460c381aca01f06b479984aca01b192c23e500b9e5e1b7a804d001095d401e0e782eea00b3f7c0485003895a40063d087c29fff1db43634ffd8b0209827fdc5091f113fe6368859e9fef06b47fac0ff1fe71b343754ff18ef21d227f7c63f08d13fb63c1842e9fd7076c0c04fe989563f9e3318fe58f96) (ReplayFast.packedGroup 6 0x107c61b84f31e0e1c841c2817c8e4331bc20f8c3709e6047c5df8f0718c6295c2058c5b084a0ddc622441f890247ac628897b093a0ca41d8841f027204cc3908b4f9462121c5a2472198e20a6c6099203082d107e61b8c71093e12745ec841f007a3c641938f430e9a304c36d8103053a048a08fc721240e30dc01c91eb18a22d3c63483b5013e0c7452b849f093a484c62d83271e8610346098bd918c6040c0d2811f0da63c2c3538749065e27b41a18c44a4272d3c9038c37007247ac6288c69076a295c0ee849f0d2a128422d921318c610946228fb313da0cbc90dc7430eee469c60982c91c85484e1f38418a40f25ec52b81dd093e1284204841518b6318c0be8425188a472e030837b06a92d3e209897b03ba05fa390cc6f0e422d3c63451af87660cd25a7d1af18e247ac628809f12f6295c34a849d027210442038c3718b6318c31983b30072139419a8743169e0fac8e54b4f8942295c2128c450eee16d48f58c51063a0fd4353804d1e9e13e437b8c27072e18941508b4ea35f31c424f849d17b200d4909921b064e3d0c2019207182630dc08191af1e31486e6388bd9242600d462d8105243230dc78c874d0db60a94091521992f6295c0ee84f318c605f42129143242f0dec6225213a3d631444bd81dd076630dc279914b02f91c86390803500722f649098c368e4331c44bd849f0d2a12743909213242e316c1938f43182604e463186330536256c3128c26a42f120490ac3e7082d484e8f58c51076a295c2058c5b08b61a546318633093a472e2228b7e8e4347ac628849f093a2f640d29213186e0c8427382a52396049c62d8f0b1e861bf460982070e42309a909c1a523d631441da87971e32304c3a692030db6316c082811ea423127c24e84a107520e9c00f84d1080146be8d7874c875f127425080b70ac60eba907c5c5051d482e32d849aa40f127c24e8f43080e304c14e8bd893db127c250835d06da0d540308baa92f727b432d897b14ae127424d81a32416318c9038443081e104c2028c3717b2316c01e8741020a47ba905cc63093a25ec4f6865b093631bc8ee8c512416103c61b83b303862efa8fec49d241a0e3c8fe520d89424832905ca570d2a128490549ed93da31ba904c67d095927b624e84a123ba314490489f913da0e3c4f35209a3ba31444bd867114ae1a54250920918c6482e319920b071e483622289eaa417127452b869518c618cc8fe520994ae481e34a8c630c6645a2902c5af0ad9480e24f849d23bd480600f8019021e3d3c60984c9234e0ebc22d8c50a0c300fc8308334a3ff0edc19a51fd888a27da8fdd1fd12e93ee67dc85dc92f747ec184897aa3fb120c4b8497b92f631c46138c69054247f28fdcc6923f6121424189e6a3f731a424e89f9091627824bdcc69093a47ec8ff92010bee25ec243848f13f148068fd830723ff31a48fec49d137e120c4dc51fb984e295c0ee849f0d2a128414f829517b2304c7218c63081a0b247d98c5b084a311252bc4a1093e295c4f4849d13de277c1c7906da3d6314252bc1dd20da295c8fcc49d093619dc63751f7894247d62cb83e0a3e70774208817ea0bf039482f4a5783ba295c0bf51f189420f7252bcc69184e127c24e81330272295c8f882a118e217ac8f98487170e0b6c56051f394aa0b6c50651f1893e12745a884871465295e8f8849f093a2e242438a56a3e3127c24e8485091e294a8f7cf5f023d3f4e08285b51fa547b60df80d2a3d7477463751e98d4a3f748f3d0010b3d47961b78369186631041aa8353001a12fc19d4bb78e9a1b045db917ca3c7044420051e18a4e165c2b651df864e3d0a84dc2a5040d2ede3a28ee70e9a1b043a18ef109f646d4028852b213602025d8cbb71f662ec28eec49d0942476e2ab83a6a3b301841aa51d78d3e19922ddc5bb0c820a0a4bdc97b12e947561b584e10c5208b429651d389be45223bdc6d90ef6048c22683f2a3a309647bc51cf8b5e15d28e6c263043d465604f83b52329326e12c8c9aa397027c08281a5076a116c09286d31de61ddc1ce84b907e947262838356a38f001c1a451c58c9611da8e1c5590ae547062ac856ea18f098c86351bf8b5e15ba8dec557075546ee3108526a3730954264821ea36f158c1d64107a0b6081204dc31f020e026c35351b589f60da40288346a3670da474d50b789fa42da8d8c4fb06d214b28d7c6db0245110630a8440a35b130425f83cf06ae005c1d551ab807e08228d4c037006231ea382cff10669084638286fa841f083c1088fd2a34f04242de83f48143059c04140538142014c00546b3814a1acc3c951a58022007c06851a3802e03428d0c1a301a5467e33b8572a33b188c2ed519b8022006404751998022465e00f80cea32b116c1ce519389f614aa8c8c1050245410610390410661463e3ab86f4a31b1d0c199518b9dda091a8c4c4c90ae54576129915d04a1461e264856aa30b12fc264856ea307051486c91819e0605ca8bfc5af07c145f60288082a2f700ec0b28231222145e626885f8a2ef416c2945175807e45ce8388206a2e341c4102516fa0b614aa86ad16921aa277a8b6c00d067545ae2a8839aa2d3108c2228ec6a2cf13241d55059a0b21caa8b0c4df053a45823aac34907e61de43aa505d89c6417435a51658d5208128b1c0e503a545862db9148a277))) (q (q (ReplayFast.packedGroup 6 0x1bdc5bf8a51893e12841cb8b83090e111c528813324192efe24f849d23c52e5624f849d097216cc8ca91e318bd27b601c84e123fe1d243db89ed082d2c6e087828e93db138424f849d064e3d0c08884010b66134426185d70bb6196c14d8c15181e0dac8f04755823e014c24f849d189e31b426f875513da30d458d8c59064e3d0c6088c610b6e0dac310829b1f812c6e627811f00a631b43aa921513db014c63684df0d2a102c62c863318c218844f6837106ca2ea420f8c4293db1c4424f84a10ef210946218fb3083e2fb45d4804f045e14b43da86bf088e020a3bcc49f093a12845c38b83071e2df23aac7110002000c01c802d186a2ea4205841f18b2318462185b5084a0d943aa4711893e128427e84fb17da3ecc62143ef8ab215b208fc0bb00a6076408f8bd717a207145ed87110ef227b42048bcd09c200e48ff83ef0e8527b65eb80bb03b207145e9845b093a439c3398b1a8ef30ed414987790eee138c01b87630dfe1d2c19a8bcd08120aac5e983f117911de614986f90ec7138c01b82088e23047c5ed84f10ce609648e18bc687e3116c8d343ef8ce61ddc77983b5061e0fbc5e9845b232a469c2a88bc905e22f1a1f7c67309e21a4424f81d9093a0c9c7a184090b860bf45e68bd51ec607c42ac84e100720cd41b5861909b615b43a284f90b2e0ab67738526823f1054206811f00a6105420683f107de02741568c6118b2313c61a831f0aa2138401c83b3066a1d0c3a68eed0eee27b439e8c11021216f41f9800b0dee109402684f91e9e310a156c053082a10341f883ef013a1a543888c4b189a30bc2708039076e0cd43a1874d0eee1d8c25c8779181a1714156897b8c723d8a3bcc40d18960c7c626849f094204241f9800b084a013461e83551f662f9c027837f17451d8e3bb8eed063e02744f6873d181a04242de83f300161bdc212804d09f23d3c61e47118aa225ec618845b232a1d943b187110ef2469c604873d13db0b9c8e8497b8aa20ed42708039066a1d0c3a68ef30e024654790823318411cf62e2810f055a0a3a1f7c49f09422fdc5fd8bfd17fe3004270803908b60dac8d787430e8a3bcc3bb8ee7232a469c25a84b917e630141f785c5055a10945fc8f631f6618645ef82291efd0fc6206841507e2047e24f8695093a314c6358c6518ba30e41d9845b16f6111431c8b7e80a7014c39e8bbf023e09646018c6f07e3156427886732409047e5ca8c370e7a2efc01c8053023e13a41f88bd9082631a46318c7123fe27b4890874d0e0246ac16c8c2687e30fc45ca8c3709d21cf45df8039023e047483686ff18c61d2c4f6833287e32e5461b84e923122f644bd8c13172a30dc39e8bbf0072014c08f840518b6318c08289ed06661d0c3bb83f092f7304c24f849d0e7a46240ec81c514a625ec08f518998262e5461b873d177e00e4029811f081a104c62d8c6918c631c44f6832f0e861d343bb86c5019600241f8c44707e141b627491aa9827014c6098c6918c6047c20992129f1700447c54c13972a30dc39e8bbf0072462483683b3065e1d3436d8053093e127422d8c5b064e3d0c2068c1317b2040c0d282990249472e157813ea3132e548c48c368e7b1cf46314c45893a128479e473d8e7a31a40e1873d23f231a25d5c67109351cf6029811f02be12742508c7123961d0c3bb873d242e2eac206804718b610948f58c45240204fa90bc11f037a484e5ec8169184d1cf663891cb0e861ddc08f815f1756011c39e91eb240f06f409f51eb855e014a39ec053081a316c080810f0e79472e5ca8c3713da3ee601f832e98e32e5461b83b120d92eae24e8481172a106424f80530b86100400c811f17b2059c5d5804118a3057c0464b9580a6318c08f841517b2059c8a68baa94af016428083468e7b304c2de83f2850716d47dc8f1680a71cf461b828323d631441d98bbf076231a48f6873d186e12841ee8a5706ba31c4272811f172a127c24e8bd9083a3e5401e83e71e860ccc60987430e9a1d2438f87b700a51cf639e8c6e8f1f0e141ee473d89420a0c24e91cb177e3cf462884f322962eac3c7873d18d1472e8f58c51076a31bc63484f322961cf45d5479588a62e0a357c7790d5d1e3e08f8c6314ae059c22d8bd90816316a39ec11f0822318c0b38bd88b773e8431742838b760a0a35dc0550d4d16ee08f845318c50a0e08f815f093e1a5463186331d8d014e2db86db09ca0c6414e86bb020617742ed81e3031216ec1418281091211a40a1878f0f2a1c9c39e86f121da014c8254a57823e127c34a849d18c618cc2298447170d25ee2238c628e4301847a7441f893e12848e5411f92f6295c0ee8c6f023e2efc20f84f10e4230dc7838409082a316c631817d084a485a390c721231327b4631472198c60ca420f8c6f23d631444bd8a5703ba127c24e872117b205f401e9189064e3d0c2028c1318d2040c1d887410e9a1b6c14c8122a31313c462d8419084a19c4622806123123d3a390c41f23d6314452b81dd093e1a542508413081a31a462d83b108b6109401f8c45065e3ecc90d441f823e2efc637849d083e31a439081bf1e3319dc24d472198e2107c6348721186e139424f849d17b20a9478c83271e86304c63181031f2e27b64f6835f18893c6620f8c69083a1c8663784110806486462d441f823e2efc637897b03ba) (ReplayFast.packedGroup 6 0x27c60ee811b02fe13ec27e8bdf179205a434a85170c7218a424f89f1088612744fb84b1096e12847cb84a322d247f424187a70e223cf42078bb1172a00d47b2914897b3127c2508be91f6630fa5ebc233040d2f4625884b723392e6624f84a117423ecc5cc4bc9893e128460e8fb317c52ec624f84a117612f1e2cb8574977f08a411a8b989757156417882529727043c02392069723177401f8fbe96f316bc139497b8d2a25ea5bacef1238d2dce360875896db013c8884b65893e29462228453137927b65ed895f894245fa3d1c4f31e0d1d8e05580d08eab0d941b08c328deb07b476b4643851a0bf230fc1c109350f168438f7e875f16d42ed405580aa014c1e2861f17b60fb41d7921118b90fb624f84a109fa13ec2a643af8dea0ebc1f684e3093a12843218549074d1bd61d783ed006e138c37c8205046630a2321c31f1dda1bdc7bc85bd0b6a0b9c60a873d18e5189e1198c1a8c3f01541e283af18090fb612c8c04878b477402a42ad821e04fa08fd0870665015e156874480ab047c02a83ed078a015a30dc425183917f61b787a288c7068c905439989fa013c117821280af00dc0298057175a0e643a68701068b138c1a2405798a6015c3a18398883f138c102439980a6104461c84e10731015e231809f063a101c62e85fd00ae017c3538109182a077434a82c91c86107a2fec04d00af014c6148043080e31747cd815f18ca18a4048835d070a0dfc61c8c4709c2015c3a487891ef515366238fb317dd118e1578c290526101c62e805318e6137c2da862322561d8a1e2c3ed023e015401b84130822014c61c84e304b20e643a68701078a107e61480530d2a31cc31a86230542256a1f6c055023e12740e08f18878b077434a82930d6a08cc114823517ea2f8c5ce82a900be098c163821a87331284199835586ba0f7213cc36b1f81015e1d9836b0661015608f8bd104f22f541aa8bcd0072014c27083b306c20cc43a18ef113da2e4424f849d09420e64310861b0c4e2f742028bd3084a2dec1a48b7508ca118c02a8057078a1eac0e981ed12bd0e665e6803900a6138419887451dce27b425091f50a4d0d560298695081e2f745ea86330c42100c3bc842517a509e65e78279179a2f6c2798377093e12848b68354872f1a9c1f686f684f3014c5e7854d17a20ecc01c84e1023e128424f8fb3178a27b419a87451dce09e45ed867107322f74296862117a909e65e883b30072014c27083350e8a3b9c3a18ef30e962f3c2a6811f04f2128424f8fb3178a027c18e89ed17220e5c37a839b0c860e64296852b0d4215f420f454d893e12841ae836f06aa01845cb441f8e8a3b9c3a18edd0a5a17f43d58773079a038c0728212873308b45e54397876600e402984e1066a1d343628279013e12742a683970936120425081a30192107c5bc4279979e027c2408053093a09e40d18399179a138401c83b309320cd45c087430e9a3bcc362839d0192153420fc1ed20510e6620f805303ba127c34a849d081e2f743198bd502fa0e6213ccbcf00a6077424f8695093a2f5413c8bcd083e05f42078bdd0c660e663108b87088e27da13cc49d17b609e45d58bdc84f30ecc0298bd506d6128424f8bcf1f662f144f68b910d2a12742e882790c4218cc5cb837f16e509e626f804f045e00b404f836f06621d0c3a28edd1de63b9c10a8213073a0e64296852b0c0203942bf854d0c3e411c1e6411f8176076408f827917ae2f440e2875493db127c25084fd09f62f147d98bce8eab0ed45ee80530d2a2f54319862116e22db213cc11f0eaa09e44f68a51076a102c34a863316ca127c5b68ec702662dc62438a4c96db12745bf4b65876a127462b845b16fd294608f805314872f1c5e48c6693db014c62a8a4313da18846264a438d2a18ca4f6c053189a102c62589ed14860dc41b28ba3083e30f2521c49f093a2dcc5b890dd090e04cc52149ed893e12741bb8c3d084a2e1c2418b7c8f4f127c25084fd09f62f9c7d98c3c8eeb1dd41e544a581be07b481e80fc8947127c25084fd09f611765f28fb3185909e63aa811f00a6127c34a84a10c6627b46178c3b1866188413c845d17ca129422d84a318620d741b28bbf185a132c1a944a597ca077424f8695093a241420b8f4318120b2c5b282b51835128e27e862109be0c7422d8c31177e29442d987a71dce117e114852c88bb30ec619862109be0c7424f849d09423ecc61684fb08ba116c61883271e862efc6048a510b661bdc3e3829b0bb511760ee849f0d2a127448284171e862efc26582c71f1109e60298c3b1866188404f831d17261a54319849f093a12845cf802d06e209e45f28fb3185a0e2c5b68b7316e20f1c1e284a50946117c22e842b08523dd213ccc3306e230ec31084df093e127427e822f009e14b43d787b31dba1a9c3db90b7082e0c9c7a18bbf181216cc13c85da93db1a5408f86330eaa014c5ec89ed178f188c3108c2493db00e427091ff0e8a3b9c5e389ec97bf127c2508beb1f6631025ecc05317b213f427d8b9497b3014c633803909c247fc3a28ee70d2a18cc4f68bc98c5230aa5e3c4e1096e13f427d8b95082e00e424f849d09420c9c7a191ff0e921edc2ed8bc71f660a6c6054bc785362f825cac49f09422fc47d98c4893db0edc01c84e1063212744f68c5518ce47fc3a18ef3172a)) (q (ReplayFast.packedGroup 6 0x304a8fec6930c653ea67d484aca3f71a8c56751f99e6627c28fac447158947ae1818309051d47866b98d7d06c2361a8eac0c7091a47528eec143186947560f390109cef1a8c73b5091823a42428e8c5ff086139de0f58e76a39b1a9425750ed8d4a129a848c1e3212205ca73bd0ed08a6416265cce771971471e08e81aea38700fc19a459586961652762cec51a091aae018834506d201443554f0382ea3c0c31651af82b60b228d5c03f040d46a63ea862a9d373a341b08e9aa34f3b5407b519d88a6439a8cbc72505713aae7558d3d07663a42894c115225146268c48e7b06ce3a328c4c36306da3a6a8c1d12b08f906c617882b0835f06bc0e381b0a2f700ec102517387120f8a8b6c4051e253f960e681aa98db123c8598fe518d91b9e34f86e6a10f421c79b516980ce0882871c0a921c5458e3fa82caa2b701140475149930e0474503513b83d631ba89bc6a31f9d44be0cf82fc9ddf01ac10f4cbd89fa0e64777852a9973330c65e8cb8a257067c0ca830ea2530bcc147511583d6114c30081430d4612bc3ce91118dc21c9c3ea8c3502e60a74316510b8d4607ac22984aea1fb00348ad50fb888a269287ac2dd14c1439e4d584471629438e0dc80cca073011c81c475788a2410a383c7070eae1ac286ec3d300d60d5a85bc7431de20d2212bc2f704ad428e16b82df14c541be227899ea0cb04748855047821e0a320e1c1c301a540fe24c80d2a07b188c75d5039837a465c09f4fcf889e16ee2dd84ae9f8b25f42238a6c9f8318043174f79870201848e44f75871202527b2cfa1095d16663df85989d5b3a4c75683b31a813d0e0a290429e3301841ab4ef982063be276bc01704a93b36226918282ef07ac0bb4ec783d240fa605c451181531c601e91ae98df12148714c6d8d3a1992634c1e721f9300e2818c02906b079c41a4ba9890e2ea2388c4e30e211de6222877897cb00ec5f247cf89e21f3a631c039235d0406270810098c313f48ea4c5b807247fa62cc31522c531460729064989f063c81c434580620d12626c03f23511f6e18c87da9887127476645fd89c217f25ebc4e1007e2f5a61fc615214530f628185050d3130de28491cc984f12546134c358c020ada617c4ad21560f32613c3f71821304e87a90b29823065423d4c0b80fa0b4c8704c0583aa0712601c55309d6136a600c50b06ad019603281e097ff3e1c110814d1f892ff62e6828e97f707bc19185130c8d20d624384aa906720cc41a84da93bf11144ef48ff888e23fa153c277054d2fe62c584da97ef1a742ce4bf381be15f41e64bf18156095a5f7c68f0cf12ef62418fdc976317cc31d4ba9831227c25d1c1e703552dce0f6910293e3079c0d649df8d4643621c8cef10dee0e448da47798d4607ac83790fa82030d847e7407f83b2127428b810108121de403f8bbb18ae015408d840f038a31840d289df189a477463249df88b60ed4524407f820210244f8807f081e316203fc54d084a09e42a681010ef20d944f884f503ba127c0ec840f082a27b40e289df00fe452c0be8ba902ce25ca4efc9ed03ba127c8a5817d1752059c4ef407f977a00d4061807f22962ea203fc05102ce0d245b9807e93e315343bc810103b212045d18425082a0714529849f093a27c2529c49f093a291c2418a52974712043bc8101081213d40ec85171772015408d81c5023606940ee849d229605f45d88ba496f712144f34779820215342048bef0ef2257c62e477989ea1024207841517e227b46228425229610540ee849f093a05f43bc8ba302ce277c24189ee8ef3127c24e845b16f627bc2458453171217ac3bc4bf193da31140ee849f093a128462c8c4f084a452c0be8ba902ce277c4f7838f13d12fbe4af8c6497db1ddc1f94bb5884a44c2080c95f18521534080875512be319431484e104f200fc119811f22291a1623486850d6d27c6246848716f5275e2e184008c4f12841f0420982d2059c5ce41018a9a1d5419e81dd093e127428b8c3317da046c0808b9f071605f40b389d513ae109486e8c310bd610144ed8485186904065f6849f093a189c61885c30802007c080801117a2138c01d89f117de048c78586fd04122fc40688bb497e3007c12c8c39218e2fda5f7cbd100be3142313cbed186627c431381691835189e27181050076189c89b4bed986615344f6840d18621094619849f0d2a145c31c8c1b0c5208cc5624beb8b8a17e25f4c29f14c12f9e27885590f9d2f9614f820697c313c47b1867309a215b25efc04100be02325ecc2f1061d2f464af8bee9763059c8fd49f1854a0a7c615829f229a306a2a6c49f0942257c2a6445d893e128422e497b846a138c14f913b000e45ea3e7c6730ad91e9e082912e87db0104048427989fa13ec3e7851709fa13ec13c829317921e9c5ca85c512f60fb23e7c7cf17920a5413c47cf893e12845f047a7854209e2388c235040d15c68948206894715c436a427989fa13ec13c8bd91792145c4f8823313da01545d88bdf096212dc5f284a3188a1e9c20a8b9517a21f1c3e787770e02081c00183f508b610443884be5807e0dac8b9427993e227b427e84fb17922f7c31484b1096e10342058b95094600fc13c49f189fa13ec5e48bdf0c521a5428b863903ba127c24e84a1023605a40bf883b13e204140818bd91e862f866058fb317c1) (ReplayFast.packedGroup 6 0x15542ab8476a5df02b47a447b38f121eca948c0ad1e712f967f88f368b7b08cc5f24111822200a2140c5bd050141e68e69079086103960729290a5db182c34c51b7816e46da289c06b0a254bae29b853309b5456e009802101a134666878d1906c234c263fcd371a360da41b08c7f22b63442678c29b19e1144e2898356a5d301f403d8914a5cf184421f50b585f242d2972c4c90982150a896c5cd051542be273912ca097061c857904aa5c7172c2e38698a5c3142411045bf8b8216fc34c41ad83ca03040d64ffd81ca3ff2612cc2503c11f5e2c0820d0fad4b7e303860509b54b763048632a5b714ec31c51d1828a11348e846478a6a191a96cc6a52201191e29c8646a5af18240a890a11e5a05fc02192d586fe4b1a969c6a122021e743cf87d50f7e18ac343859e810f182421f4085810e000404252d18a1e1a6238ac0e50e294b3e61e853ca59b147c54652cb83de09ba964cf8304dd275e21089d708311c562bf859d0e2a0982948c58120c64a441305141862a16048a08260a30f12fc8c352c780c20242962c55f074d4b0e2aa856ca5031a84940516382b630fc7898eef22c54b0629b85330c8d4afe82f906325231dcc38d412780fe014a090c12700060482943c1050206385a93ac5230b3544f6017913ca0e3168c83843f98c1a0fe28eec2d723b947e630691f8a06b160481a471180621c42912c64f2449125e32584969edf18347b751af8c2a46ba777c5131ddd2ede1b48bb6872f0c7c1cb477b820a1dea887c445221d3a2e93a8e8aa4974a1c8e6519da4964a42600ce61045236aa1e9c3d3180143ee11982251b85439e873919d21f53a9635184aa9d133a2469783b31d493f560f58fd496ff08a46d94b7196e22dfa47fcdad0452399a41cd2bf11fe20e295fc453088a20ca95ec4db243a111c4484dfd9bfa34f295dc0130036024a950c34b187d410602f92a088e702d423981a0819313a401f904080130694092800901913efe272803d1f7e177a947d28d251d4ae64be92b788a629ca95ac50d0439400e35290030b3947d68fa8993088a26328fac45323e94ace35291e709594ac609c8182a55f4abc118822519294abe65a82271b614ab668282591bc54aae6618229192137de6fb82591a6505d603e8174a2d702948b552a99f6e46f2953c22719bd4a9611882271b6541c6279922698ef31dc1148c80a0db41b4274803f20e14a7655a8447131121de40b844710ed324e6d7929d04660894649529da53a32ca6d7c231046a089c6d752a389c613a474852a18a1a087a94fc50d04d6087a94ec229191d4a6e2da8f5a8bbb16dc2ee52998b6a177294bc1e7189d4a562758540a52732bc1138daaa5232abc2228aa8a497113c925528f955e114c4c3528d889e11444c94dfd84b237f264dcc9b19054a2e7678180a51300f47ad52878d4a479a8c0c2d723014a16585845313414a0e39c871920bd4a068e6851f23cd49fe0c48487174549f61d9912189d24482876d0ed200340042cd50098d4a402293dc5ed0c6949e62f68636a4ef26ac2288afea0df114c837527586460c841c54ee5a1663b948254723a172126a2cac50b0b290a9e39182a6a4e7122c25649df8d4611147b289dea01f07540ed80b91d9d30d661a81cd05d93aa624986789d1f065480f4e8183da403a693cd271d523a3c1db8e80a01f030c246900ea4e3016410a4f418d36114c7a0526f889a046c0b9526d9cd2104c6b551a7a34e12b22ddc6a30bfe11142dd526b82360ac2934c69f185d499e0f69136a2cb459404152658026008406750318d1e40c2931d05b0405498613b922891c7238c22888389aef0ecc6bb525f8b8a0a3292ec29b1abd496e1fd843ca4b30b749164b3d9682121459e5257987e436a5afc14502862d7a6dcc4fd1b713a2e745850b07152fbe2fa8beea4ab156c1d540a98152029c0f0525384960c3a928c11505e60a22927c55d04a9493613b9094a497110c562524981660782847c2a11d750ba684782e8a48f0c9c1908416a48b0dbc63e52438c463ad2377c63f091206243775241891612145a246818baa1a8c340523f864e4424484523d8aba094a0d4c48d0351489624a9224a223050c3009110a477083487f52398d26457a86ec50b21b93e0628185408ddf06ac3778f80a303050c3009180a46f0c9c1918441112548d616382c502ae087a1fcc3f9087948b634d922ca4670754780522d83ce48b2918c485213d48be0f781f305893f960f184ab0f3a1e6c3708f2f1fca05ca916c48f0baa1a0634084aaa4570c4432087df0cc148a68828187215d489e2a9856e97f3163c5fc4fd59faa05c26bec015004603521b1cd731afa0d8c645522587fa3042832c14303d60b3c83252238272256a855d0ab0791488619383230871487e0f983270b9e136a90ec81b103a136a90dc8991136136a90cc44f08862c527b7c3f91edd47e61fc8438894f1a7c24584a68d031e743cd87d50f9618b43408f80989f47e4254476f989e1dbc6284c0b8286302a90bc63f0312198437781aaa42b190417551c7818e471a909c727056d483634f9042a017122c0f59080892f125c812416fa01605ba8c0d1810c59199635185d509161992905c6a3095d481e00f801901e10b2e0ad82caa3af078c34d848f08a6420684091d6a4031a8c2ea8c12a3ff05242174c13891e)))) (q (q (q (ReplayFast.packedGroup 6 0x16f48d88e1a9a8737446388023007e0d7c7148d53199a41b48ba8259044a35246af90c71a8538a62128023020a0d7c274906d06663e5c3a181691de2339c35882591b32383c8638dce98e30c8419183251c42384c6ab8ceb1c0600fc2748c711ebe1e9a6e8c02306420c8c1938e171c4633bc6ac8e0706be4d3c6cdd06d044a09646cd8dd1218e38a27c7c6750bf10fc601f84e907e11c167c7887087e30ec438283f0a40b070409f51ab89d246aa8cfd3791f61418630582c49cff04e420e46bb89d2318a051c0a30d750b8618982e09afb13a483048bf90e2007400a809081ab21c40118f4901a9223e06f9383117e2cdc45140d586420c9444790d101aa1314269920506420c9424c8d2281ab223c190832501aa35f486883270642105c26284d3233d03564478023064200541938e7f0832035426284d306420c9486886718ce215ca744c325064e126c80c830e9cff0c8419284131afa348e7448d231cfe0ed4687539b9c120a6c732538381ba2002691c3b1076e348a438d383098a0c84266832310e23b8465c4871a70621c49cd8caf273a08cc661539da70613142668ee0a7374e0c9cd8871098a133411a8ee11cc14e6e1188870a733107433a8418a72f15fc2be88ab91562cdc47453958d1a18da9c1c32306420e2c2d89383111e1314269856f00460c8400a832501a243429c9d37904e54e4622d9150a4e314049385383a71e0c8c190838b0b624e0c6fb802309a64de412a538f80460054068538d89061dba9c5c4931a354e260f680faa70f07b485ed0bd09594c4e2d79312a70b0b6416e887ca7071314269856ea7033f84256537f83da400a9bec145088e410a953c235254d3fce7f98ba8a6eb04cc20c50c389ae1314190832708324dd420b4d29804e0c8400a83270832105c2f9813e9a4b03048614cf199e234ea68dc325064e4712627c0c303ca0c8c1928327091a3a046928d291a36313c351869f071e1094486890912064dee30490cea6f32cdc904c27107c11dae57390b28ecf1d9c3b5876d0f3e48241e553778f3e1b348395375827a17e2940c44f25014dce191832726e3054421d536f8c12488288bc5eb248d2cde2c9936e867f0cfc59b8443222d4dbe191832501de0f5a9b6c19508f14dae839903b20bd3bee0778efaa53f483c3fa81151e0120d630582c7058a07740ab929f0d310a5e0c381e70d46111441a879d0f321e6c3ea87331e5e1d740d58297053a43629b4c15102fd4d9e4c0845115054d964cc845115b94d8e2278453136d4d86287861522a5072630081c8a037061c24680c720354d7e78d81c4a6bb079c9adc4871f5140a624781e72051342e01b803f1a154d66287860922a54d5e2a985550d3145c62749170a6ab182c8835353a69626429a8c5f109ed45e6260917882330464789534f853e45d292dc60924b54d3634986388bd317842f484daa2e300fc8b8503da07a3ada9a5cacf05ba2a329a4c45313514d1e509845312cd4d164c4845315754d0e287860906b54d062298990a2eb13a48ba443d82a2182421e478d83121e3299fc1e7090e12b299ec48d20054cee196853f1cc1482e3c581cf08d10dd68e6879d0eb60dd287cc1ed24153f367e681208bfb17f487c892f00fa244a87cc07b00f225f22feca67128601dc4cf42cb8c2a0b2a1e2c36f078a17f284ac277215243e484a533982da45f2115c04f045545667c4814f011908ae1159158a66f46d477b839888df157c23783ac8a6f14dc96f5335816e158c12a533384de09ca962c46f258946b62d8854486af46b41e7833b001a003c8b38356a663005c0078090a65f16c41f2478d83ce121c7a9878d08d11aae11a86aaa65b17ac33c532b8996130c2a15067893e419a148c5cd052115ae261856a839709a410f4111886e0d6a07fc043022103e607c81cb01fd4ca6241838f264f12b43c6846a8c93037c32453258d3a447a91ac25104a6007c91a4ed7843a086c2648ed6a64740047ee524984a202bc92453218c1618e298fc451095d479e2bf86a523ce4b62834c6a520d24b6291ac4c909a20a3c91a482f905e256c16f8a84905f0b6416e8aba905b20bc416802885030424140531d8d264104164531b89aa131c2b9531989d615ac98bc4c9098214fa98ac4cf098e14fa989c4d3098a15aa965c4bf06b1465e0f892ca9f9f30fc77791ae9bdb182c81647d39bda096468a41c9889e1a8c29282d5041a3f047e787d30392465a988c09d0d4d4c3e24f84a106f20d4a1aac4a106a94c362d883e0a61702ac7a44c6b8942455a3e6cc630f9a4a622b8c4e70ae24a624afc95f18d546c627585ad0ad9420634f9080a0b7138c11a834520b646c2984c991142204745464c3585a209dc320869b0baa30d43ef865e986b1c943998c34854f0a9c39b53079dde03bc28946f3891e079c84f467f8d4a2ae433f869f157919fe33f8141126e0c0c185827103da2a7c5348a0914f2061c06080dd0de54c163048438a60716c431c53018bde178c26d501b83ce406a97fc2ab1e610d4e2838352833306740cc52fd89e215aa97dc64f09b60e8423e45c38b82170c60852f98a0e454a7aac6091ea906660cc8028874b0fdc8fc90cf08761a3430881d51da6136c1d2847ea5ef075c23f5019833e4062825c23b2095193e327865309b54bd62728c5aa5e7141430684daa5e3) (ReplayFast.packedGroup 6 0x79c0c4838f267e342c3cc878b0d6e119c07080e302121abc8984223864648843498325064e10ec0ed83d703aa1a3423f8039062617ec9b9936f0902088c40a883b106e20c43518499071e20f431f873f0f5616049bc88208447114c19192210d260c94193843b03b60f5c0ea868d08fe4dbc42d890511ee088c1c787990eda0fae83193791165091e00184d7098a134c266880107d624042298833048e215c0e08f95060e17e2123c9030d360c9419382472032235c47581871d022032123c481048d0fae00188011206120426b84c509a61334413883303d621541f588c31f2a17443738857092a31bc47e46e783d61a7c2408325064e047490b88fd20321b9c46b4855a6f222bc190832705fe0c1c2f988d710ae1074449811b2095209e4008321064e209c22088c2904f09d47d788cb12061a7c192832704ee235c80c830111fa215c0c4904f053a4d72400c6750cee0c24461829b052a39c2123c24711f91a1642a849911e911261918325064e3a842128e94888317cc73f42479206079c35181a306420c9c123841d023604e43778448848f240c31f85d10cc21fa43d0933e844707ac24c9103121900e6191832726e64dbc220882708a62332001c321064e000c149803926de4dcc1f582230cea1072111c4d7098a0c8419385f9083900e6001829309ae131401c861904463e3c7ca42238006104c01c801d099a4de4123822309ae0a4c013828d06420c8c19283270d0a18946cc8e0119ce38147018e0700b214041af86bb084a42da342c4d70526009c1468e1110020b444654247852600540e08027027e104c26b8685051e47ac12382f1246e240c2ea888f05b621e2447cde504b2341a342d3791f623e8a049c447106d00e6001829309ae009c26284d3099a024c01c828d048e2404419860b20f6104c31b424789ae0a4c013828f05e20b9c19186850826091c44788a311761f3467c829f19a522ee19183251af60a7c72448a39bae0a7c6a6488f86420c8c71d829f1add091e212824706420c94193829f19aa35c46c087cd1a9d1a1626b8293004e0a3c17882e706420c941938685111e10947518d2d1bea1f34743488f86420c8c1928e971a4239f46f887cd813e0ecc01b84e904b215443e683348d0b0c8419183250d0a139c1508e4919f2375c71d809f18c609642a887cda3161d0a342c4250542091e1908325064e394467e8ddb1c7e027c1d982590aa2091c1af8f291f7100e60018323064e00e4342841310020a843e6480186460c9c71584251c4900e6400800306420c944478413007219dc4758ec50542389c67a83b31c3d00e600188011202223c209863b09a646c401c88a30542339a451c85711260304406488f9f2a0a4c33a8e889003024c00182930902135c26284d3099a070424a84991f2a17444008685120620cc47e869f20f618fc46586610fbe1ccc854830111ad200626b802706020a3a342c323064e1a1414f87cd9c061094703409380060a4c26b84c502be0fac7ca85d10cea17e422380928d0b0c8c1938d59084a355a1f5c027002a4812049c0030526120426b8027064a0c9c049828d051e4d5480c890311fa0c0442b811d03c606ae34f92168127000c0498857092a23f40f5849918de240a049c15f0526009c00a81a3023a04fc6a982d910f100e67078e39053e104c6af400389020c8419283eb117607040d58449055200e40018e2719ea024c70f400387d622ec0e084810356112401c84d3099a04e426284d71066114c480863b05520c840018e1d0cee46c2001c32300061a141af8ceb01270ecc475400389ca35242da85db1eb61f1c0018bec807322ec1f581c1090206ac22481390552046c1908323064a0c9c220936f012600e442d8815109e0b5c7008ce71c0a0ecc42a4039a6de0c8c193844109a60c944478d49100238446738e0509ca16d401c87cd1eb6196c3108e0f23623832400c01d099a0bfc1849379044620043128da1044a45d2447d36f0642380470f862505fe0c24400c83b121a236c0f19228812704e400e8321002a0d74049835f06ce023c64f409386ba0c8c09c801d06420054709836d01263282342c32106460c9470a835f1c4111260138015027e4dcc46141ab89ae009c192832718e20aa4426828d051e406446281ab0892256c213c60b0c6d06ae451818902360c8419183271002079444781ab0dca1a1435b84271a1a39d2451c31526f2228a686c323064e350c68b46858f161094215868498e3343463883231a9210947018e25007e189494d4d4980460c9c6778e071b3645d26a1c0c120d934366388323064a0c9c224835f1c42388c6758e2509d216d47e18c6298e30c8419183271c2e109470948bb9f2a0fae26b8027098a19d42098d430bf231c4146828f05e20c9c1929019118a0b9c9b788c31a1a10941f58d4926de230c2128323117633e466981691ba122ee305936f11860c8c83d8825089622ec83692db04b215d46f74d4986420c8c1928e3b1a12379c7398d6f02d200dc12c812321163daa686c327064235246f48d0d04b2221a6a4c60b1be622ec96d84c509a60c9c6a4856d1a5537ce9b788c30896374683d88249a9313142698327117641b496d82590ada37ca6a1c2ab18e3134c19083271ba231c42128d4319d235547008037250e1e9c3698f0b0eee1bf470e83f30966)) (q (ReplayFast.packedGroup 6 0x229c3fb81f3004207bc0f8801311021ff40fa88a1060e211c06680c119b633946738241047e09fc13e81f903ee083a330c6850cc20c1c42346618cc222d41848685914219c644081f510c519860d181f3003600840f780130cc219c440f9061114a220443187fd019a023416980c100ee31e2340c1f303de418415888a511420b3c13b811d1aa519c632d85d10cba068c18781f30cc519862e881f3116217544508661103e198e09c82b08cc31984248c4911151198643181e311621a6c32e88a703e607bc16f86630cc2229416588ad0562051493746618cba229c45882df03e6050c330926b02dd198e3208a390dbd05be0f1816f1f55198603b87fc8cbb0bfc45083010606220442381f303e222a4932931b018e4ab414a8cf281ff067c07f45738b1a09ba26bc60921420544796817f09a7010c96342ef88a61a0212dc18f0c8a0bbc12d87130e71133649e84451271131600185eb0d1a191c3194479a6c240b2233c5892639117e27e84e308bd0c9601e83248893181c28a4441807a0414192d1ef06650c860228090862f126c4eb4297892611f207fc1f303e2195c17e409387ee10f2013c1e7091a030c8d34023891e198a00ec00303b603a4076818101fe05fa001c0030b2e4e4a00ac1ed20a9000e00e8027099a08840018297062e0e242208092800721ec00180230642005419280d110e616bc8684027804e000c3824027804e467c6f644418006007400a8441012221c2220d393004e14ec001801d098a008c2698321099a005419292db0c76182c11080d121f621cc86886711a450fc630582c887d738f468040d583da43e40629076804f0354013938b120a000c9bc88b30616226c181885b11b6079c0c484870c8a08ec78284a8864f07b480b90f885db149416a9266852f000c45f422386ba0f9206ac0270006008c2698321002a0c9443880d500da0a5c59b825501a2088c6fb86771a450a5e001887100da008c1908015064a0344111917f21a1088e0018807044607b47f090f88073121c14b4027804e227c0138039118e07d443f40278072009c26b84c50006134c26682ed064e221c40e921b24b22112193c2ed0046134c9bc8255004e131400a803909ae17e4066931307d64ab4193938510d10fae41d882510320b6c2ea888e864f0c8c41d82db10490c8e16c82df12b50bb626b84c5007217e41908327083a070420b40278046134c9bc825505da009a18bc00310e10bb601c84d7098a17e40998f9484eb079c377409380063002013c4c509a6009a01cc307098a008c269937904aa009e2b9800301aa21c401184bb1bed000e0138321002a0c9c001803926e6105c20c91cb000600e49b7830b218500e618b82750126000c26b84c506420c9c222803910b6105c20c811b0272256c2fc8d1b120a49fc374872726f222cc26b802710fa3ec40d588cd029e47ac16141ab859a48ea01cc2750126000c26b802706420c9419381ab00722104426937910923ec46f6884f051a0b341068dad1b32369c6d483f11b4506ae18b844300060c8419382ed0646105c20c85d1023606ac47282ed00060c9c19084170ba2106408d81ab090e06245d18f2f0f360c8c0f38275004600547a9890b10260f6406788f5189e23ea0d5c48703ce06aa191c003222d0bb613a800307d60c8c176869f0bd648fc18743eb8006491a176c3230bd60bb2191c03901250bb62e883170126000c1908325064e10641f5901908f211dc191873d030a18f42478faf118e237c46782770292180c43f82ed059a484c39b43eb98262422191c11b0ba20c94193901908f211dc39e81850c7a3ebc5d186e50dda1ccc3f48661118e237c85388ce862f09d4049800306420c941938857082e10642e8811b0272230c0f383170bd6240c247869f242e23f480c88d70e7a48a47d7827711950c5e13a88570126079c19380030642106409c811b082e135c26289010bf21a8c68d88fd03124d6a13ac09300060c8419393748127000c1908327082e0c8c22382751a5217ac9b6883d0126121434f863f0ba2135c26284d3099a4de441083010cc2487418b88288647000c1938321082e174426b84c509a613344198453120234a42f5936d120623f4242869f0c7e4de445783010cc2224c46b83178fbe08ec8624275888a111c41d4003a71e000a123c1d502fd0386209863a80730c8419384408007000c01c80e1098a134c2b78039000616bc07040038072000c13a8481004e00740118321002a0c9c2228447088623c441688e11f5e232430182470cb617ac2498685083a23b40f3811b031218ec29d88ef0d4a3ea2123c48106420c8c47a869f048e23bc29d838b07b201b4474880701be07b49c0424791ea1a7c13a8faf11920c4c2409397048e23b424d863f02661ea47ca87df0ba21972123c48106420c94193901911a609dc91588bd0ba239fa111c0df01ba22aa070c323064e038422483b31a56109468f40e186420c8c1938e85084a39ea01cc24726de4dcc01c8027003a008c00a80e11059038e2be92b281c3114c47840398006091c111832324421a4c19283270876076c1eb81d50d1a11fc01c831302824dcc9b78481062e0c8435781e308a6241447b838f1a1603843c8877107d503860c48f2308ce1a0c08491310eea1df407080e300151abe18b8321064a20ec41b88310d46) (ReplayFast.packedGroup 6 0x18f432284ad095e203c240842b08ee0fdc405402d801600b40668874805b00b4065c0cd10bd00b60b7823b26d60304342400b82de0c04185800b1022227446e88f904764dac06288f280170c1c18081c70602068c00580cd10d5002e0f68641001640ac473400b8c821a7c0b7831503e607bc2c0800b0e361eac82f823b005a224416588890fae217a016c4d9098e135426785ff0c06207490d400b82de1604320869f03da037418a87a10d9e1dcc5b99101095a41cc7a69063206a122c016805106ce002c06584290f5a1c7435c40cb8d620d2427f914080170c7404f816f0eb21d4c362800b0ec2032c0c59151250641220e3c16f062a07cc0f788090ff620143ff85810d3e190411d905f0e361c5c38c87a10ee61cd43459035242a412413b81c7100612bc165827e8d731d440b79063206a417c7fe91510eca1ae406692708ea3418c81a905f1ffa1f5c1b391510eca1d7c360875122fa111c358488d86be3472443c6e702f901960348064910314e429a84da90ff1a94809487d81863c9243dc48b1ea521e641381c490e7082c7c38509024d0a9e15390a888d311a41cbc397231921c6076802890d31214555486387ee42e4249923290b70184190485783da3f8a306c439187e18341464855815a048e02480d0800300040038122868f463c1a34707820a0fd22f4c1e7267914c624590028a5f1c1c93844b18a6212c429740a1805e0282285c50b25a1000e00185e88a6f000c29b484f80064c02426c00325f5193e001864e874b000c1d2484b80064bca0ccc0030331064e00181928c8f000c323484980064b02423c00325bd211600190369083000c975483d80064a2a41dc003257920e6001900e906f000c5fc48338006300a418c003223504a60018128905b000c85d482980063df2413c003210920960018fa48f83000c3e0482180063d4240dc0031da11b9e0018ece8dbf000c7694029800600a226dc00309b51a6e87381f50cc329444ad465f80063c242b09300819b197c0fb801b03de004c33087fb019a2264410881b011a0b4c34d40cd83ee1fec37383071086008400980cd0cc2197c0f782d50dbe336a410c1f70ff61b9c0b783071086079417f888b030e0c2444e80dd0cc20c54410889102921adc3cc90b2904318249b482af0c6d205630487e18be618da373c66103ee220c166865f03e607bc6cc829904ee0a6c6a2888b1b6603fc1808303112a210c44e8413091236b2330c1f703de222432f801b00261f84330867111320b7c3fd808d0d3701dc647465f83ee1b9c32f83091139197e0b7820d03ee1a6c32f87e189b2131c26a84cf1112198490e465f904220540fb801b0026057c16f808d0cbe14ec44c469b8dce05bc10681f703e6006c0f78013060e22243fd88430596198433881e51122206c046889900ee197c34d85170fc12086373816f041a07dc0f981ef1112225c16586610ce20c1c448881b11324c5442181e305be1a842908daf0fc1207e26384cf1dc120560b7820d03ee131c267881f02de08340fb881503de4aec649481f8a8620763388888902b19844444801845235a2373c16f041a07dc0f9801b03de004c44482cb11223e8c830881b11320c8c226808d252507de01080130dce0c1c06681f7103a2002373c81502de09740f9802103de004c4108fa304e6209410686e7103e0c0406681f50ffe212c0608ce0903f07d445c46e782de083400d81ef03e2004c173823b03ea1b9c6c9881f05aa024429d895a904b07d445b482182de09745bc46e782de07bc0f8820d03ea1b9c6ca82331b25205640a816f04ba006c009808d04e616b440fc1ef255d207626a8309236107de0f881f703de07c440ccd9704b2338240ac1ef0036004c0468c9290271a3417e480d8a76201e3048638900307bc0f888010466089466f82591b2920060f781f10ffa09646c982291bc11ff666d82291a051fde34e905485db180417647e983d64c7a3bac64b1d511cfe01f8f1e8223143c08845bd89c616f21abc37706ad03ae001825d02de03aa004c03500111ce60f38fa88e6f07b48d3471385a24442382c69f20151bbe34f8c128ddb078c7a046e985ba4452373c16f117208ec44140158d4a005236fc0c311191ab6356816e8d5f0a6c2db90ae8d0b03144294681832a125480f467183e607bc830466183e607bc7d1465f83de324a32ec1f303de0b2c26c84c709aa133c7d19061107112460a88086858b17ac31d41e98d4a15f47fc907282df05bc0f4920884ff10a4405427d9b6208a4736423f83e2326a107d2a718ed07e666d822718f107de11292ac83d303bc2c9919682df220443181f7103e07a445281430cc2197445381ef05a607e40fa88a106120c1c45a88470be61a04952811b092205ba0fcc1e903f222920f4c1f7103e07cc0f782cb115a051432e88a7004a07c40099061058a22c42fd844d03d222d41858309108e04fc4508881030e047416e909104b2352a0f4c1f7103e22c422681450d3607dc40f86610ffa218c0f4807705be3c0a0fbc1f303de07dc7d188a483ef198432e88a7004207bc009820f0ce222841848307116a211c440823f220a1ff406680c110c607dc15a85f319c508fe32e88a70ce222841838847030e0c2445a88810e761bb411f87fc84831a7432f423f818231a2107c86303f322c416a81f78cba))) (q (q (ReplayFast.packedGroup 6 0x77c24f81d9101e30944028209080a1aa44ea8c2106a6186a407c1dd08522e740ef81d9101e0824612480f806209244078c1b103a1af4785885123223082428c3910806257a40ec03108822f248be823510230e0c029480f84920e444af84e91f963084202920318560a74603442983be07740ec8bcb08523092404c031044e2db2354c24900a6049c3548710885307740c0839112be101c6108b9d0062092424f849d082610444028c2b18360d742da8f5b0852294432d813d09350a76272829c900b077c0ee849f03b21a5431b88048d9f05b436747b384922e7c7ad8bae8eab127c24e8b9b23be2e92390c35d0e42014c1a98ba106da30b2390c35d06d61d52372d1790f9d1aa635484408d230e44207895e8c3f104c5cb44b98722257c2078c32888300c402782270105092622086e5049230ac24e839112be0a9430f8bca88831b941c8895f0cee30a2124c6e50e42301c149839112be092433a844109e230a2220c6950c722faa124c6e50e42301c149839112be13b4124867517d50926372849d093e1c8460391df1842202c5e581d903be0774612817f020a0a4c1c8895f0d221a54250840f220e306c01e84411ef23074212835f21ee1d0c7768ef10eee1ac41f98be3097212dc43983491f0a001412e8249241e0e248cd424985ce0bc41248bf4888313a41c8895f093a2e74104836d0882068c24d472185321b943908bca8ebb0034849472185360e444af841318561b96408880b0e420b6c16681dd093e1a5424e84a1052a203c08d86370f6620245c18b8716c62954164927f04161b9479a87331ffa1d745948b6704e20c0c58a8965171640745c64809901e1c841c8895f1012101c150822518be10945ca47b3872207044af4721903a203c428839112be101c39082930542317c5ca81c1101210942088c3b09d200fc1af83330e9a1d24360878926722ebc02182ad02be115c52187b300a5214614a82a11831207614f849f09421a540ee881d05923ecc1c8895f080a1274428841302fe2f545e98bcf084a2b1c560898d03d618fc8158ab490a30e4433a895e903b1c84093839112be10140ee849f0942202c0bf881d1f663fec14f8bd517a62f3c5cb842502da263240ec29f17891c863908811853e27b2407c29f05422f72390c80b1012202c39082a10f670e444af8c730cee453a390c69503ba082c164880b052a0e444af840702360a4c02980550c520a845e18c5f1832043c5c9828d02be06048f984cb18761c841b58c6118921ecc7bd480b8722104c4af48098542319a402d0db1849200e1548b92853b0a747de42818e3e0a023ffc5ab0a891b3e0ef81dd03b21b3a3fdc5090a811fe613c91ba8fe316b47c647ad89923e121a9c49f09420d4a3aac755093e12846198c2d06e247645cf47ab890a283a197c03d024a3d7c19746b1884a1ac22eec4e7053617723cac49f093a30348ef8c4a8ecb127c24e8c1523be31723b1c51f0a46284a3b0c4e1007a0cd2367cc25174e05945ea469784162efa342c4e51f86470a1c8c697060e0e4418586ce87230c2c1c8849d0d0a07d438b475f84e228ba38ec0412346024238bcabd090a2ada34bc71707221c7451083090d2e07d45044717893a0e442438b0703461c5c184869703ea2ada3a9c14522191d465bd89e08e6b07ac16e89de8e3b0e4424e87198e2e293c2428a488e2f121c2478b808d9f0e4424e86b9a4822d2a34bc391093a2d3a342cb07090a2c322f2c4d1098615ba1c8c627093a128434283a7072216bc629445b809e01442a64391a3e216bc2d88053076230e41c28bad046a1a141d88c3906ee311c1c28bad18ca002c2d8805304f20d742cb84810d2e1a4434a83910a2a21cc33c8c7308b618840188c5d20ba102c90185e48723014c13c835d072216cc19b84da87230c74271852b07221eba342c5af0d091ab600691a288b7127c24e845b084a122c5c4468b8b6a16dc618920318111a1634b86910d0a159434586ad18a60ec461c46ad80921d8a345cbc1076a314a342c4c10992127425092111e7a0ea4342800f002e0cec7a7868b0d0a12045e0838300aa046c20d468b8d0a12040ec8415038a31945ed8c5d1782311c21281a514a51a1661c83b71781163e349858f0b161836267863680471a7401145f18c0647fa2f2c2a524b913fe6a082591bfd13660209082899f17c42f284da885710ac4f5844513d110ae223879481db03a4076882c885313a45c843158c1a055421d42cb8c420dac79b87490e8a1edc77387f084bf097c3419048852f07b4815427f818242fa11fcd070536339a00dc2a51aa5004e304863680171ab4066885f0016006c26381f1002616c42d783d90676456c048886d0fa608fc1b681c786de3ada0d6d01f0266091a0c5c6a50b3d03fe1fb843a805b3cbc0d6400b8016071c01681ed0316214407f830310b231bc42e418b83da05bc0c5827f0182414436386c90d9a1db4797879f21660b2c46a88dd11b2418c1c68297091a234214bc64b13e2061414b42cb81fe0c0c483427f911603fc44a418b831209fc445830305fe22740c5888284ff07b40b780c11fe641420e3c02d00161fe440280ff101e062418182ff10221ffc0c5c69f209e0a949ae402d805a002c0b787f910121fec0f3818704764afc82f838d0e361c5c3d0877318b21cd481a90490cf6) (ReplayFast.packedGroup 6 0x19662d38f8085db0bb44a0447588ea19623f6c64f08f91f2632581a08f8f0a6414f8e088f83486457f844515f51ece0cd819700511e5631b8605051910de21b907e8f1f011c38fc17901521c7c06781b3836609e23b2c0b507590bb656d82ed15b91d5622390088e9f053c093437583d601f41ba4737825604d407546538742194c97b83d68e430bc43fa471f801602a40238129019d0f4e0bd800107a51c6627491c28d9f03ac137469984c64cd2041c06700c6049a017c051046e0da40b2802f01051a5e1d89390821b010c08646958166049a348c60b0c691a2e152906c80cb13ac3e092c280030004032465f8002420a26cc00109b1142e000850a8c4f000443c461f8002197a30dc00122590436000810c8bb700049af45cd80024d5a2dfc00124910a4600082908a9b00045fe44b980024b3a054c0010151128600092e2893f00042df449d8002401222ec00125d910ae0008f1a878f00045ff4391800230f21aac0010b990af60008826853b000415e427980023f7a124c0010fe508ae0008f8683c300043f641df800220820eec0011e110766000874e837f000478e410b8002042a0bdc0010d31049e00081e081c7211c31b407f800206cc08640558002157432f405394b61c62000c35500fe05ec000824903be07740ec91f106fe0e24620805304f213840718c5700aa3f2c08087430e8a3b7477381bf024e30941168f7f05ae49c202ac39112be2f5402a91ed1775038e8f8800100fe0e24029837f188205ec03682490722257c20284072406319c5ea8c0f0202038c2db874325121c7c86b8ef8837f05ec08d832920f9038e0bd839112be10149018c67053a303a03fc0e300fd05f62d890ca80ff08ac03f817b06be0e444af8053085605f420389ed02021d14773839112be40fc1e3417d885605ec115835f06520e444af80d3037e05f420e442b845601fc212839112be10ac4f68055080e2ee2215c17b04560d7c0be805302f608ac080874d0e0209245eb8c2b02f608ac08087451dce1d243db84e100fe10941af82490c423efc8b087f90cb62f1c3b2417d80a605f409343c782f600f4270827904920e444af849d0c4e126c2cb81a30a4e11347e6422b82f6038c029836b0a9a05f60bd8249045245d2071c4a1261901fe0bd835f0456038c1948001093e0f1c215817d00a611748fa8229007e43dc5e8807f0e923e7420e8c550f6e27b41f391610f291176250849d08560ea400b800f011a00020bec49f078e10ac0be90da885708ac07183c7085607740bf817b06be092424f817d02722cea215c15f00a610ac4f68055097218a422e44b9983e31145d9445d8492488a215c17b09c209e41af824902023e5c5ba8742878f05ec1af80010492127c34a86370c720e242f98b3a8457092424f869509422d343f0849f094209245a681dd224a08aa071c17b06be127c1e380e308ba43542158249093e2d0a22ec17b06be0f1c0718249093e11742158b4288bb092424f845d1685118e1c4863888bb000434a85f31eea18ca215c1dd2249038e0bd824903ba127c24e83b3071e2dbc5a8842b170e038c89289ee81c7127c24e824916a20e4434a81eb0be618cc8af851701c62e12215c49f093a000403683910d461cdc4b1417b82f60004250878e84130bfc129417b986605ec1248695041210ac227863712b510ae104835d02f6077424f86950c6e449486d420982f6127c34a8209085618dc86d445b8996130c2a0442b82f630ec2158625183510ae0bd824903ba1a5431b912512b508260008389041108ae24f84a108550826029817b1876137c310868b0492176c3e48ee723ee1fe20bdc17b0722257c0ee841302fd05ee25c86911836127c0bd90db02fa014c093822d23e905f61c4800082f717cc348839112be101461880010492127c34a84a116ca256c31c8f79185a10944de84510712186a000c39112be00040bd845b173d05ee0008ba702f60e444af832904122ebc312822b080e05f2104c03f000205ec5d3820904920e444af8405174a43dc3a686db0f4e187a22dc40f00022e9c1048463175d08ae0008baf04122e942da869684130d7400081dd093e1a540c08ba721b61c8431c40018d2a05ec115863703ba060411882490722257c24f800102da082486d917508b630ec2088bdd12f6204222dc17b08b6444a000c22b02f608c401882490722257c633875509ce45d41038c330dfe104436c86cf17aa0004889422b84560e444af8755081e05ec118824922ea30cc115c39112be10140bd823100620924104880b081e45d41248c3104562f3435e8f0b0f4d08ae115933908b91df637d8ee723251d565d3849f09420d7439091e500a51c861ae8c6a8d2f2e7c01f87b282fb17440be8463173e00fc5cb841d07ce1d542db829d08a61eca231c4e704920e444af841108062e5c5d2803b0b6a041423183f3084a2e845cc930f00a609e4310869720b9118e124839112be12743be87770db61f1c78b8463253105f61c8895f03ba127c34a835d0e422e7c208817d21b631ac319472186520d7c390480f83124d72402c4c30a7d1aa6018905c8c37092424f8429888e2cea1a9c44512b50826250835d06e2455c029417b83be077424f81d90d2a2e74214811b02f608241ae8c2521b60d9c31c8353183908260ee8429023605ec5ce839112be)) (q (ReplayFast.packedGroup 6 0x15144258b3f1cc12ffe86d928f10963f3c5e4c32305b62f225fec7f90d86043c20d4bf98b6218ea5fac22904052fbe1c3841c936727ac7fe89b297db13247c48572837706ec09342878cd60e420cbc197050d06e60dc812691b71a4c46d4be3897e3f1a5dcc95b1772256c53f82d713012f7685182d315dd2f6e867868d184d2f5e3348390976f20bc4c448a3853e228a1f5ce3d07d62edc1d88cfa97730b7c5dc4bd595060b744c345f58bea19ac41888ae9147228c66c466789e21734333856c97a7111c377896697a31bbc5064bcf922a111c4aa4b539382111c5a9489b8b9a226a5e6c55b074d10a621489b69797497c08ac1150226049a59fc95b17962a0c2908b3e979714949664bc9859a27325e3c323059e2a6a5e2ca7321ea25f2345ce451ad21a2c737489b8bd64bf22adc55b11352f0e326817a820f117c27181069783111c5444bbf88ba22d25ddc98d130a49344c14bb985aa26d2319c8df0c652ede71e8cf6974b00fc5d241b183623e0a5d9cba711dd2ebe1e791671e312eb692a846f02f5184e3098f84974f13242608540974b00dc01d8cd08c23184487348058996201252ecefb07c11d8e3b18a5d0a4a28425d1ca1315a63b945524ba1949614845264b9f8456136a2b5c4d10ad52e769a48b1c97372c2453485211615015e270805706652e6657084471331001e1b680068d5308d43544753888e1d4a051c31b014521ce2878efc86eb11441ba465383ce3d2a2c5c58b0ca5216e1bd885a8ad30e0497c4155870a21ca088c15524b501a603481108acf15a42b3800b09b52e5e288817a972b1a942ce4b9386464d2a5c8c61522c508be1178cbc971b3cc410b921e9717003c7b04b899616111458248f3801623ca5c3c0af016610aa5c2c2cf15252e0e3ba8493081a11da3b3c76707750b1e16381ef058511fe23f840308f92e061d383a90992238e00b821e908b48bc422482b91c6114c227882a96f745c472047658eca049a45bc45100fa32ba321c8b71579183629985370c19066e00f819b0c852dd65428abd15262a7c61a8aba825704ac0bf48f3904a23ca5b9cc83076632fa5b7c69f2131124624881511ef206025b6c97d14e639dc53148af915e05ea05ac0b507512dae041821e96d3192c0bd4b67935a122c4d04b65a55608d41138dc295f72bec2218451134904d609a812b00512bee4cf844715f52d8e79687c0969b1d3c8948fa2967717144124b379e8e32a2594ce61046a32ba58acad91ffa2c42583d06f24ed296e1188225192129465f78a5094ab08ac10e4a5386a62b82528d0311049076626484d10c2e0762521c495075128e64d084471609160e2c285829037075405c881a941f120c2468a0e8ecb06643b249ef8d3e3fa24f6d1770d6927a65638447132921e613c887893c33cb48ce49df93122af489d8ab693ab2a145408a8714ee4e34545497b96d211145b5495f9bc2096468148f189c2257a308c15511e10d3e8fc84db0c220d3a4b2c233044a372a45ecdd504b233da2d2c5a50ace22f24b1c2ab17d5257e8438526808f011c41e41f783ee21b2085c6e70052042c0bf490da55a242e1188c9a921308c4662490792b6114c4dc490589ea0cea0aec25102ba16fa481c987088e2aa2480ca8f132a0b7456948fd82a2185a450c0a91e710b1e45082c691f722847d648f983b605fa12bc0b304ad23de49e8079155d23d67c1847e91e7159426d48f187f610ea3d3c7a72631194632a8651110123be275856e8f4f1e9c7c64047808e060a476c6a10c5d12e6276866b097123ae05683d6835f3ccc0d744a1893e128420e48e987623a9a473c6930c6d046608c8f3091cb141c97348b182f6076445848db8d1a236a449c8930b7d238674d8eb691bf19cc27888dd8b9a15b2467c561119d236e2b288a091b3044c3fc46578cae44ba46bc04121c6136246ac4fd09f63692469c8bb08b9160e2c1884f2471234649982cf1221057600b815c919f0be412948cd83d60bba465c775075923260a19146918f34c43118d34918b030451b400180020d62461c00d21c6020a45fc083043519be337817a917b15a433688a102f522ee34682f5058d225e44b8d6a838f33140e38e8c9173182c93d48b794123b9454f48b584560882459c6c3062922c632884da915f419c30884da915b123c5184027839e009a446c88d1a120d94689488d86d622321a7c34f0a290a1e14382fd0caa136a455cd2f0c5234da454c635191a05a466248a7a1be40f2452ccff0c42340a451cd771b092286309860f09b5227e12e816f04960bdc3738126913b066423e459184ba05bc2c8858d109e47f244dc55f02f522667ea87e8912f0a647074895899e0ac20aec01f02b9224e17b8126912319b40bd443780d210da445c3611c9d222669892451a1d1b065db87da8c6b05b40b28d88864b0d5415f85cd09b502863468634800f059c89e83250e9a001c36080a09107165c8c9487982ba049a43ac10f0ff121ce279914290d70f5c1f0485d89e615ba42cc193024d0fc6087802882a7483c145815307e12146373817e90974d8c4ad47a78cda0e4229ec1050f4e10945f686d287e30fc416485050a79209e273803b21351b7e36f843a9043212c21c40e3909e038a40ec0b5016210aa408c443088e261a405c935088624e23fcc35505191fce68f82591bdd) (ReplayFast.packedGroup 6 0x17445568aa915062abc5af8a91211204647988aab17d6483c2438305140d2d7e3748986955b1cd44c346e397564a3a291cf131d9210e421d851122d1085e8d68213842e148c1098a671806304c59442138a46085c30c85a518064d347b982130b2e18e4005845d0dc60cb45948e61108e2a0c43789871522138c258854903d61ebc0b984fd04f71bdc13d8e091c86186c6b3830122911b8e31c860914aa240a109cc030a46085c30c85a5186232bc5948e61130e2ab40f5808102e736ac5418f73269a18e422e860915222aa45af90ff177e1cac00c86e324be1f1c0b940818062117c02784fd0f5e1ed476e86bf042641a40404c319806148c6188807120530c6601852303ea201c2144c038a46085c2d288e58b622ac447249df881a4c12472c4ed0a82141c2848f810c3e300c4818a8311ca46bc98288d9081a225a291c2170a46277c6098c258bfa32ba609c80715f5277e29182170b4a18c44ef8533001617f442785cd1969277e2d2863109da148c10b85410a12141c4ef929315f64c142048b3706da0d7c65549df92fa11441c8880b8cce398a291c2170b4a2cf49a68f730a4618e422e860912be202c0fa8c9325d23b2465983651955257e2d78e629017202c2f585ef13be01e487245238b4a085c59e8be712be07d4609852325d232ca609c8b713812f9e1968caf1cc20dbc7208f0719fe09647318be71bb9257e2d28217167a3dcc2f785eb13be0dc41b68e451e0e257c1f78e6c93bf32c4659836b06ca32a465583571e0e10246568c7908ee0ed44ef4b3d8c3e304c2d88ab08c3f18c4276865903ba398c2d68666842f169430f821704622cec52a8b3d133e0b6456e4a5599263dcc990827114a92cf62d2861f042e2cec118800b09da14cc0fa89b712a22cac03b88691982193c4248b3c967708c459d85fd046630862d88cc2967708c459d8c93269a3dcc115845d1d92087465c82630b5e13d47838df6967716c411842178c3e308459d821726ca0b644cf4b3ba6422cec59542179842169430f800b09da18c40fa8b2b042e10a2610c61f265e305659d93210c72182460a4b3ba64218e430489c88ff7110c22889bc8463296c1188233198613b43fd4ab189da18c47c0854102f6142433392ae8c3f16942e88c310016187c49a8a83130e07b41678a91264213b40a9853310d2212422dc45b156121a627681dd167620d222dc63d0c9e21a484f415389da145c2e88f8108b6150455681dd0a1218f48308c3302a61934558461f9862169430f8a61130224c460d85af1849306e03c8a8d0d4a3b1c12c8cc517ce326230fcc310b4a187c9a68f73181e306c31c845d0c12260c4c68c39122207b434f84af0f3a1e0c592833d197213d4783833b1312003424580c518fd2fde61e8bf6983717ac412d3210c722344304829f1835187e61885a50c3e1bce2fe8c208c3f16940058c310de624440f6863109da145c2f185eb132a1a7c257879f0d9a1efc2cd89910a662104412861f0b9a37dc13880bb20a225fa610c4ed0cb20a7c14a81dd093e322c65182f516351bce276800b0bc61bcc4128f808de716c40ee863d0bd6178c167863109da23743798c21127d1bce27685410a12145c2e886f318662a6450890610602054a622c5eb151d31063cd90090f9630f63418240987317ac4ca4c3384823d5c2cd4c318b4a4d9c0058c311206261c30482cf0c722a44276821698632f54609c451122217ac4ca8443131a18c427685b10a8226442839007219e3d6210bc5e302223f3c79891af042e20a490788b10a81300e2788ba70bd615b25eac4510886201c4c645a5982616943ff8bd517fd05667e7821b1dde08740ac92e697ff0cb45948fa725252f5660985a50ffe2c1c5d5c1f510951ffe9478caf0bfa398c2d78e6518060a949cd8d67021e200c67f82591bba2eac17882670a991696609829d17aa16941918bff12b626dc29292e90ffe330a616c545183308c46614bff83ea1c822d2c29d07f216944ad8931130201e466386230b5e1e9c66145a580160fe414e89cd11ee24444c982d121f2260c3cd87cb17fe2f142d2890097ff264c2a289910a3e0a8475c4bd598260a745ea832317fe256c48a89b70a4a01ec8d68cc297ff0c8c16d89cd13b201ec4904bd598260a746128c130e420a744e688f71222264c87c879b1e5e1f2c5e289010cf20c2c3258967131e03045d44bc58cca262247bc2dd11ed27361508cc68e432f1419189ab05b626621fccbd5155d0a7686d928f10962ffc19182cd05b6273492b8f3102b63c4c8d7930707f21c8486e91290539304e473863b1832304c731863b11ce30646098c33185a30c461c8951136e30ee03b8cb498734ba465a4c338bfa32d2618c1f5185b30ac0098902985711442218013131930a60098428984f110c00989bc983f141c2a04c138c76239c60c8c13183e2424612c93115062604610c0791989307e609908e983b261c1678a9098370b3c03c8a9d152e1a7c0a28898983316b42824c1391ce4e5460993670c6e11743048b2b182b305422189bc982b112c1698b2e9827239c9ca863708ba18244e4890321ca112c1678a9693930b6416689c508862722607c45d1812303660682d9059a266a606c97d059e298a282cba709d615b42a08505112130264cc8a61180f0b4c56d4b2b965626dc1698a829807))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a42ae8c9b2252200c15c8225190902ee11886710a6a14e40ee864f01c6015464d80bb179e111c37a8b51090a2d5215cc083204d085e28b8067272a239c31b845d0c12085c5a9829d05720c2c4b681e7137212341fcd0011ea50ae65a98517138609ee13d8bce853b0b4c2238b2e842f117416682d9139607e4185896f122e2d7424689c683f30b3422e82d91396145c4e789172646122c4e3406782a605cc0fc85eb03ea085c4e081f902a6270c14e934d1ee64c846498807177e2f3c4da820b137a018c0338fb503da407487f840912da1cac0dd8c110f42440c4df429d83ea085c0fc81530a7218c429a88dd255e0a741188212853b18c446e89c31046178c0718055255a09cc5e788c3105207b45df8c6f0c9e26fa10bc1f90bd6111c0fa829d100e085c4aa429d888e07e40fa81530a7218c429a88dd053a08c410992ae853b18c446e8cb500ee2552118c5390cba46bc7e78f3102323c4c5c6920f0b1a19440ee41f983ea054c9ca88e70c76145c29d863708ba17ec3048b53046226d44de8149053a0c2c4b6891501820c1415c820b01a607e2182c7290f7e166a14ec9c3122a09ee991848b137108c631d853b0c6e18245a993950a6a14e428b84471182038c13d8b55061608c4519427b888e2f3c03b9323203a32d424084851466155c8128b5084632f3c03b80c101a631e210bc0770aea32d2109cec922d2021a0fbc37d187d05ce29d8a5482a7054c14e815302e629844be8a6708a207dc60693210c161bcc31b41f794ce25f42288c2482e7054c0b9936513322b7445b8b3b05a64e54473845d15b505ce0a981730bfa32bc4e682d91676267a0b9c15315f61824981815315f6182410986370bde10142919305183e324a0a9c2130902054c0fb928f02e6256c54189810d4607ac255879f0d9a0c144c08a83251e151459f827b198505ce0a981f7251e05cc1098481042e273447b899312221a8c880879b0f3e1f2c3668bc512020c2c4b380c1252e073c9c4421782a607dc0b987fe83ef054c0fa884b12b62ffc1fc852503ee4ba461041f792b60fe4292884b185905ce0a98213090205cc94781f712b62a0c4c081eb042e3a94118879f0d9a0c16498827100f23b2c53b41f782a605cc947821303ee2e4c10b4231a51e226210bc32d13b24cac7eb8bd70a8507de947848107f22abc4c386a303d62aac7528aa90f3a1c4c182417382a605cc1fc81f5109608c42d88aac82e7054c1098bff21b620ac202852319261514972932b1fae13b42d38669115d054e10981f70c76145c10b815326ce05cc2d88a8c82e712048764153842e07dc31d851711ce4e540a9817304261204615829f08b6205c0bd845d0bf618244c1898d029214cc29b891103da0cfc254898b0f3a1e643cd87830e663cbc218842f067a0f9c2c5898f215249fc32cc9850c3f0c044b34533a1da264222dc1f702e6054c10b8c2b139a239c9ca807908ba234210bc1f70c76054c0b981f5042e16c452d85090a8210a62758908842f114461341f782a605cc1098481265e07dc10b9367130207ac214893100f212a4138879f14ee1b3476544299302306c498421782e6054c99781f70426120410b8429264218e44c18609131a24440f684a90f3a1e0c592833d081e32e2214c6751049085e5ea81f7982a2cea0a9c17303ee4c8430581530c6d07de5958c1d059a0b644e24153842e05cc10985d109da07dc4368a83130e0b3c0f58a9102a614cc434866908b507de2e8821702e6084c240823103ee002c4db8b2b10d207ac31e8669213e2d0210bc173042e4e54473863708ba182459589c91205085e0b98213042e07dc4818987059e0c168b68a9083ef05cc0fb8212842f2cac8b6842883ef002c2e88481059a0b644e28919156207b4434863d0cd22dbc4ed4173842e05cc0fb89d90c7507de10b817303ee32bc30f898104f701e449841f7995e07d49744173842e0cb430c81f7060a2a0c437898703fe07ac30f863b269a39840b993210c72117c27e8a91108e1ebc2a4827a8c3f0cb432c861f272a1b8e732939b08ba0a941aa828d021e359a182ccaf03ea26dc03b8950842f0c1410b8c2b042e0c1459e8bd4842f0c1410b939511ce07d43fd85a58c1205ea10bc30504262cf464981f5042e1fea182c3051206182431b8305120618244728638860b0c140fa8c28860b084c4728c9303ea10a410bc4050a45084e1098217053b2c1c3908c24842f084c2d28217060a1b8c14e8aad113209c45d58a7712b6260449880d5105d2eae2d28213042e1b8c182829d155a2e4e44c82711726264c488897f01aa26225c9c8f7053e0a546458ca30b5e40e4087920f16bf0bc46fb48998ba222644ad8981167e2a3435181eb0fd24a043ce8687235122662e8889916be174416e8b93178e18548d78c3f02323cc40f590dd241e47343cd879f0f961efc5fb8bc31201226644c8b5f9326264428f92d31221226616e8b93158a07ac3528145239a1e6c3cf87cb0f7e2fdc480830b1426047447b8898955b324c11882711dde32e427a85a90b5e3c1c24f8df70bf219ac181817b22ba0b042df46e3860a085c10985a50dc627664af8be6860b084c18283f987f20c8c4ec82db136d0c162d282130dc6397c5ff83049557261c0f58aaf0d462a0c19685d11d9a45243e3830b17d50c165418aaf065a) (ReplayFast.packedGroup 6 0x111c0338cb502ce35ac721840d082a383c72e8e4722623fc43ed40678aea39b202ac04d02a6145c29c853b0a6a019c02a80bb02e621944c08a8d03d60a74318827b03be15dc925427b8a760a744c0853b0a7218c446e88a910ca14d430c82b705660a9c171840d04f61cb41408eae856f29fc7218e2f056a37149708ef522d2098c1348017049237da14eca8d0d4a0a741858a0306062a0480d8a84853b4e54473845d130218641ae85751d76331445484e70062081c37e87b71d76139c8ba91271d1a38bc2088bfc82e702ec02a815302e617ac0a9804d00ce015405d81730ba214ec28b829d0c6214e429d88dd046248bc153829504f50a9e318922f0a7214ec46e868f106a1714440855d1bee200c454427b83ba1944454873d1c5d08c645482951c8638ba0fcce2f0e7a200c5af41738a764e54473845d02e60c0c30d8295054238c20b9c575211d02ee02a81530a6a14ec29c804d195e00c405d886502e618c4731827b11ba178441941738c32399427382070dfa1edc091865b0bbd048e2ba8e62817702ec3188e630ce62372088c267249d015609181530a6a14e4026805510ca2604223816d1512182407181110c6e13442e68231042629fc1468ca5056a325202ac12302a614ec28b804d00aa0c2c2f5939511ce18dc22e860902c605cc4c840558246019c0a9853b0a72145c02681f90ba218c446e8055053b26444ca8c330dde190432c40558a6a05b414e823100a90a764548e43052a329202ac16d10ee22a414a884f194a01544018c9a83f34e54473863708ba18244f481631322166c3e187bb0f421f2c8598967060226144c4848b2649058e1678447152d048e09185eb02a614ec02681631322048c31885350a72145c30c835d132a237465a81f9084608c41098db108821af43c4845683f317444c68c3303732f4c32083011309058e09185eb024618c40a985390a7623740338535009a058c65a81671ad60df44ef41638c62237443b884f00aa32d49568167207235aa091c1530a76145c026939511ce18dc22e8609024626044c88163132a0c2c0b9c96713121234800887e82c7166c3de87c30e4e1e845dd90b30c3d048e31b8609009a2f040a98637009a1824033853b0a2e048c185929d088e2b0c506848d0b361bac8e3412391ce4e5422e817302c6054c31b804d0c1217ec29d851713d2111c5618a970b361ef43e187270f420adc8598277141a04261808aa080cf054c0268a6112fa07ac0338c0d0c1618dc08485eb0c1618dc2e8853b14e2217c29c851714ea048c0ee88350b8a20a452f91e7125d048e42f85350a7218f4327923114dd04261188fc480cf01340a98067024618c42f5853b0a720422091ca6101774e5447386e280cf01344be81eb02a614ec5388a611f8a1824883811114ea07dc53186370ba2497c05d81dd0aee019a05dc85f0a6a14e4328864f14ca29bc13b82a702ce3272033c53114d101360a98067009a18ec9a68f731652324c60793211d920e2c52a88b5024609ca026c06702a614ec02681b914b602ec77a826b03f218c414e81dc83f3019c0a9804d0372296c05d92e11dea09ac13180631d9207bc29d8539272a18dc42381f9061643f46fb855710d507e629d851708b607e448a82b9138107e629d81f888b70b64169894d16620ae680092d8853b199c48441b98a6a14ec29c9293053a4b8477a916900c6098c6ee825919fe06e487e429d83de182c13d826b04e509ee0ef810991ba398a026c0bb04f602ec0a985350a72019c657929303de3b249708ef5042600c413582631c96013400c825d1bba0c6c14e863103ba497c24f864f109e3824200855b1cb2394c08486b2853b1fe49cd8217933201dc4a040bb82a614d429d853900ce182c91780bb0c6e085c2f082b903bd085e30585390a76237448440bb8c1614ec949842704e609ac40581dc80cf019c05d863b269a3dcc60785eb14aa15d47368235196902ee0338217017609ee6068c07133102ee10b80bb0ba2054c29d853900ce19c41188b990bc617ac16c845a842f019c0a9827b0176085c29a8213019614ec1398535109e01542b981db06fa021a10bc6310ba214d429d85390a2e178c2f5883b11ba135410b89a9133626b448981ed1dd20a744cb882903b909ee05d86310ba2054c29d853900ce19c411885e30bd609ec22dc9ad122607b414e81dd057320a4139429d8a7626a429a85390c7a193c4d384851ee2440a13dc5390a76237410bc4471876251a05dc1530a76019c9ca88e70c6e303c22e8609173205cc05d830b1472085c4d4899b134a25a40f3848d1ea61e74393924d06062672113c61b041a09dc6cc40bb8a76085c4d4899b135a2694489822703da43fc05d872a842f111c03b894682e732dc14d82a5193a21d464340bb8f4221ec4d0406782a605cc0338153017618ec7b993210c72181c6498ec9116a08741c58123802e098c2f581230aea242a05dc2170bd607d403381530a7214d410b863101760a744e0851711ba270c957821304f50a7614e82130bd6237495740bb83ea085c31881530a7219c41188b5301761a942f185eb11ba270c957820b0572077441b882913761c544d742b98ce214d429c863d0c9e26fc2428fe7179d02ee10b85eb00ce05a40b681f502a6085c1188b530ce218c429c88dd01761a3c41a85c51102)) (q (ReplayFast.packedGroup 6 0x464229804d0072439c98a8805262e1c840a9894b00ee0df413981fb0c2230fc1468c9d0d5e32dc2fa8fc88233145c5398a6103d6114c196933b1f3e141c6d58e4b0dd216ec2974039809a04644ad803903f22704290815303fe2ee40fb827b0cc2306213dd2a1187e26ec19e8649122907de0fb8a5b08523e7a0fbcbb903ee19820ffc04d0232256c01c81f9138214840ff8e611926198429183f7137e26e42418e6d0e16399a0ffc039009a05cc026811903f200e4330891503fe1e9c48a89b9018a3414120c30b01a507fe4ad89c10a424c644e192af2646148c24283f7137d07e6026811912b600e41918453065a058c5944173865a058e7cf92928247114c4ad411983ea00e2040c40b06f2208202ac34b07c100e6026805501024d4c01c81190616280c4c0895b0d460c0c0b18a80823326049a9890112b6046450181eb06022a0432089ef091620ba08cc1eb0d46123c37691d713de1e7c31186830b3100e60268081046201540a98123132607e4185817302320a7c01c41199f9e18548d78f310232483c326826b02f500e64b38993131a07fc1818675052a26146ad8039253e263a0ffc9670bce104c120829503fd090608791ea83ff38b4246898882e70c2c1188173053e0a5415083031c6209ec6c541f9920217540ff86e5053e0a540fc8d8883ff3aec2b581ff053e362a0ffc2951c622c6c40182f11a6a09646fc41238102013402a812306161a940ff41739e623c4c2e7817283ff0b745098303154a058e80d882e824724042ba908f0ba21c14417408180aa01340a9808102460c2c5018a85018e034c67f40818102264c35181630616259c1818985203626220b1c993132a17540b14081810207fc56786a304820c2c50893091fca121c5649089221e2b0a120cacf03d60cb4568922d0baa0bbc5088e65090212142fc85c3159107fe040832d03fe090430a8fcf235e30fc1358bfb02f5090618586a504820a042e88287023a1cd450642878ba207ac6b38ecd0826283472f848d15690a061858e6527360a941818d6704f72c6c3ae82ad100a0d5419c8e8a84831a945628a13028a047488641ff865a07fc732939b054a359c4018cff04b237741f78e6283ff1a94196917917d60b1c3e38141221902060408acf0dd22a62040c1ff195e0d74352828708460204185828104f60a742e881eb1c121f1c6b391810826103420a8a051cbe3964720848d17ca44c2040c1eb0482398404081630baa0a6c1528a9d11924772040c0811b56398c29186e50d864e6a143c6a503d6048c185827b0502174414387c7053b0c0c89f42879d9a460454b42819cca4e6c1528303214a359a13dc6a5153641945094241a632398a0b1ce650dca398a02ac04d02a647d4117805504624a8461f908903720cf40b1899313162444314864880ab01348fa815300aa4a8461f9089067a06e435281631316263c488857d03da037c6178485090e265411ec30b12cd058e35281eb08a62afc565893d0afa037c6178485090e2b4c084c30b1425015602a804d0372042418585e702c6259c9a2848d16ba24420b1c04d045e114c509811d268a12347b1926c8213013402a8163045e47d43728109132626544c18c35130a0c0490089668213114c5698e6d196a059c6b58413081a105473485231c8e122c6d884fd078901560b1804d045e47d40a981b900aa0c2c08484531306259c181898504ee437c02686770bca4d14145848d1c1504264c98a1303d64d142468f531e66471a02ac5750212264c65a81671ad639c402a81df053613448fc8e0f0b2a200c13392ac82c7013411791f502a6058c0fb82318462264c168898284630b745e3422f92b6114c4c04163809a058c0a941df9ce20a9414d8d6b208e383a0b1c16303be07f61438f2683bf47d40b187a706161dd49a28a0f1ce239a4152829b06fa35ac7078407062906e69a08ace82e73cc408c91ea82c7201498c8fc91ce20a6c1528e0f1ad6043c14782f110064ab2084c453132a019e2ea8e7080ab39c414d82a51c1e21d46b5404d82a60d7430c8055269a3dcc033804d181e3984657834520b61bec7258ee708be36ac05dd3211d91013603380550c76013405d8109130102ee0a9805501764b6c30580670c76174402681630bd623440f68173132a2624245908082e70b3c54e87051525058e96d860b0c0e0d749a6863b0c32165c7308caf09c612c413881fd0f5e1ed410e874b1b561f6c027822f1c82102420a8e591ace0c7c08287c70d4e186c178823d1bb902ee0338055009a02ec4c0863b021331142e88705150902ee02a863b0bd602ec03380550c7617440269321021226444ca88d125b207b462041098aea08c205dc06700aa18ec2f5812280cf015402680671302111c4038a8880cf013402a8067100e3f12033c04d02a6015431d85eb00ce20344f485d1017624444c681ed131206e481540bb809a054c02a863b0bd6019c40689e90ba207ac223929d205619040848bd080cf013402a863b0bd6019c2f7863b0bd6174499088070c7221dc0b189e9131a17ec423899113061a740a4831317a60c044c2864104ee1f742a3824112fe15f43f287df13161c9c39980ef05760bac10582390ae5019e02a863b0ba24d340269321100e27a42ba8067130626345e983010c36261413b8e0e80cf015431d85752642) (ReplayFast.packedGroup 6 0xe4149815b14b60e2c2d7822f1bee08e48aa90d1060e0bfc184864282b70d742cb8caf1b564a4c2d88e61027b138c38884fd22dd02061698b60800f0a1c13d8007007202048fa8c93047a054c103408184f6001c11e815b027a148c0b585af121a4a3c2058081268905ae1318fcf04d904f600385af04f60a1c649803902d604f40ad8415251e1044205823d000e0f640b6928f06720cdc00582390b520ddc1a786df0872093c7cc90df174505ae1438c9304f6056c9479345000e16bc040c00b07b20204488898b03da031406f8339066e0ca41bb83a5131e120c1c7876682b708f4143827b000e00e40b5815b03760aa479841bb850e09ec14e800682b700e4003827b050e08f40b582a71f9e09a42c4815b0c2a0b8c210866f03761c8a153c23d0072001c13d828702d60a761368ec907164a3c103c5af12190136184804c82d70a4c649928f07160d2c2d792a3054e04f40b5816da55a326c0b682ee82d74d1411c8eff1d8a349c626820708261bf41388ead0f6e0a74312802302d624f45098b2704fd0a9e946829305d64ab4153830705df0c2415d42eba68a4a3411c8eff1d8a0a9c138829c85c74bfc01c42bb9222259c4ca8d2513150ade1318c37002e0462153c16d02d245d4644429d922225fc4c580c526d50a1e2d8800685030e2c1ec835a84f700e42f98bf9000d013617f8307009909b61318ed682cf05ec2858616809b013400b81a1010501361108f5d1169001e003804d255e00e40038167009a08f40a9890a837b00e40de84ed0c6217b446e416782ce08f601c822f860e034a109c4ed0a7d07ee9ca88e7060e43f45df41f9910207de2ae856103b906f647383830a0906e661f821282e706f40694167809a00e400392ad255e054e13182ff119e457491e826d02f60b04449411985fe0942084c6730ae903961848574810b2fc41374081915243ba026c575061200e2011c5df09661762003c039009a4a3c8fa81b90046001c9a280e5091a17a4063887f0afa15fc3cd898b023225fa003c04d0046264c04081b9251a00e41498995268a15d424590df0ba231b44b3813d000e18a49918cc91b1a02142518120800f437c7368cb51cd235ac28d840f000e391a011c04d037247d4947803908a6059c01193450aea054c08488a882cf47d4947934502a60c345094153891a17a4063887f0afa15fc3cd8abf14f604663b4834b1df60e341df402383d6114c02681b900722b4c9a2857510f614c465a879b0d06059c3e58d6b0046042609e8a128103013401c80810612145c0dc8995268a122c99189108103145c02681b90072114c0f5808102da05a43d39345191a166c09e87c314261e842468f528103013498a931723ea4a3494780390f4e0a4c65a81671ad645d472384ef010103961868966809b00e45d88039009a204407288151319039622888151205013628b803906fa0394026899113124c8c246848b12ce0c344ca404d888e013422381192646120c246848b0212182493c90cf1599046694e860924f2433c38b932281cb039401c410993d20c3450640e59276244449b81eb088e166c49c87c30c121e8493c887b127d013640a8ac28073013401c81090e42039408c85b11651046602681090e42039465780390b2e054c1ae8a7314c225f40f581191cc20d1427186fb1dce464c0fb41198a2e0df437485bb14c630fc53640e5809a042401c815321ce4ae408c83d9250a058c0b989a31926082c29183f7134e0e3c0728271132d05ce0f6845300ee2c4406f8c9304e2082c07e903b1629058e4a584531225042601c810902e604640fc8b2902c60b6c1388915137203544d741f982e6042401c804d02a6264c351891103da0f64257898903f2262a0b1c04d021200e40a9899312420f640b14173809a00e4084815307b205cc35181fb0b62324c11781ed03ea1a6c4dc89bb0a46031483983f70d9a26fc3cf8483095908be0fa891483ff229468341fb845e24449a2898b03da1a8c06290730d921b343e5879f0cca12b44ca848d047905ce4c9892102c727944f580c520e61b1c79a85b1192609c410589b2821300e4026815302c605cc19181eb07b220bc08482dd12622a1c88581f9818a4dda084c93d157e031483986cd0f3e12a4253848d021224020b9c16312be00e20b1c453009a256c0fa804d007224f40f591f502a60f649a28abf018a037c07d86c70eda09c453d936b18a2418c11d8acb071a2a941fb9018823316c401c40679d8a4a1201cc04d00721c8408c897d135626a42908067065a058c7304067807204644d4897d009a26ac290872102a60d7487380671926148c1fb89a7250a120c7338405080e100c3454067809a00e48738119135225f44d5852113321c8448981731f3e148c27584ed07ce0fdc4d38067135a4a1424191e90d060c2c3c6896880cf019c4d54173807204644be804d02471e9c9574119809a00e4390811902462e745948a708247046402680390e42054c1ae8123195e3984594834514e6298437c8ef102e644e40fbce4b06ee2dea0b9c6a1028a443415287348247046402680390e42439c95b8c930a460fdc229895b163207ac1f3894b00ee048c590830b145604742438c87080e32c2091c4852206215c3cc81cf0f163fba08cc04d00721c840a9835d023205cc0268123009a00e40a9835d0e42))) (q (q (ReplayFast.packedGroup 6 0x66e2c983e0810b021400287b10302053497085b11fd64cca0b1c13710720e9c3818b69061d056e467817a810b16c4002818303020534139854506fa4c54042882c82a7133401c815315760b445494153818a014c678403986a62a22003c039000a3da43d880071ee60f1c64940cd8a0e0002064c6a5101d001e003932e816f13cc36b4039819a02dc00380051ed21ec40c0814d007203241368ec9117e45a4135851102a622448c3415382b62d8c4868047015a3bec1f140c9816e324a003c0050f6206040a6800702b64b840644007800a06040a6800702a64d347b98bbf1925048e29a85390245054e0038005030205343d892e10a7609cc29c8535019a06040c18123829a076c071882d0b1a0396126826e800f00140c0814d1e5a1ec40c180070272294c02a80b70072324c3f79169082a0cdc26484cb0ade077a05bc0050f6206040a692e10b62048a042c0b714b901be00281830266034a02ac2db059a2bba003c007000a060c3d88181029a00e40668f69192609b43f78ec922d222fc02584c9107a217448680ad14b900e6138821b1925001e2d8800706fa00143d38181029a1ec4970818304e62014099803900aa0f8406987751df646dc4864055819a06040a68183105a04cc0ed87b124a609bc347804d83360c3a01cc1fd1f91001e9588005807200145d8804d010a0014003805514e229cc0378a670a3e17f4661406f80de058c003808514e2013449792d90f3a1e0c4be90a30f321db40728c3f14da47443bc81450f3e1b3437081eb10c200e414981530362146c1f083c3037605c407c80fd1932080c01b810501b64c4437c41bba36a1d64380834483630ae45384163800e25f4042804d00720bfc538892f25b21e743c187990eda039413983e102b3164c77d813d81de4b22072c33d23a22fcc536834b14d501be003808514e2013449792d90f321db43ce87d512fa32bc03780051cc2146c28c8c2306ba07ac35280390526080c37c8ef10eee03941bb8e4b069246d40a290d90ef21d4c06f87eb0d6e16d4232870681cb001c0428a71009a24bc96c879d0f0625f4002838b067a47441f0834b14d90156026800502b5013600280391762001c01c90e7000a4ae4649852307ee0fec0428b0700aa01341bb8c3e80ab01541c54085807200145d8808481972b9c329408781ba3f82042c039060e09c40428005000e056c4be892f03d629cc52f89ff01ba24bc8858a690f3e030c5a44085800a00e45d88007000a4a140b192b921ce00e4138830702b2034c10780c31456114c4b44005800a00e42d680e4800b4cbc01c808502a6001429d8007019606c2042c0050a7214d429d8007019604f428b8039019225f453881eb06fa47343cf87bf031615dc2be857f14d6297c77d80ef04de06ec3028f90800b02141ae813d0a2e001c01c808702a616c47cf84dd037a29cc430897d14da29c488586a30ef207ac0a285ff0f3a1e7c83c87d50f7e18ac0c585b50afa15ec2bc857f097a0d1c386800500a2091464c41bd827a021c2d885170a12242499d41b996160b7c4d04087800e04f428b8039019225f40f585b1262e29c41be91cd0f3e1efc17f818b0aee15f42bf8a6b14be3bec7c187e2810b021429a808706fa06e2043c0390c12001c06585350a760df404381db0375021609e8517000e06f410585090b624cec1be8c3f010a2db20dec13d0a2e001c06491af14e625f453186a303d6428c7b28fc0827b001c01c813d15f62054583413d870604f20ddc2730c6e133c0fb8572827b001c01c813d0376205457d41bb827a001c01c81bb255e20547e241bb8b62001c065803902a606c62f988e7272a14d429c8bbf01c6117400c856507c20e84026413d8b62001c2a290e7257204f41be8c3f010904f600390e70b6215141ae92b900720a4c1be8611187e04f429183f7009904f68368b36810b2f744d582d51335001e0dd80391762021400381bb027a06f2003c1bb00722ec404284ef037604f40038039038e37dc2f988e703f62e9c2a08fbb0a0e0f6c36b81b107ad07ee1c18084838f3f6c04240c994b64a4a042c039027a039401c808502a6001c6fb8039010a06ec2f981fa810b001c01c8085047a2d940e380c8810b00e4003813d0376398c0428a5b1bee07c4064835d174e095c66291890a0e133c9ca83d30c120002042c007198a00e409e81bb000e398c13d835d174e462440f83e304e6163c1ea82ff010909ee6628e8d052613a46e2880902e618d2120c55910b906ee01c813d01ca06ea117d1c1244e09ba108c0c7018a2492104c2410ae906ee003823d007237dc0a981bb027a0a4c139825d1d6e33146e2871104220e62103c5d125a506ee09e8545070604f43d3813d0a8a0d740038039047a37dc15b8e6314b603266fb829305fe3e0c86880c91d1905ae2c9816a827b00e409e85b1176105b616b8a92827b001c01c813d02a608f42d78df682b72ca41198c18827b001c01c815b047a0a4c138830702da04f42d785a91bee233c17f817b0b7e10dc75b91b3198904f65b28597126a281c0608d3119ba04f463e416d84e216b497282091bed05ae077826e82b708f40b585b1000e00e4149815b14b60d7413883070b5e0f646fb8eff119e0bfc18485bf0576075423f849b00a622a420a8eb51d6233046e084fd0c461aa20b5c5b1000e) (ReplayFast.packedGroup 6 0x122acc3b71a65151601b82048a8700c48b245418022006404840f180b603c21d9ccd71b060ecc6b945018a0236e474c44bd8d4615021d8c4bd15bd0c5618a83b7076233b22a0c6a5163914fe343913686774b2c19d450189f614046e1421589fa085221ac4350a1e171c30b412b829604aa285c2c30c263eb21acc50b06b114f65b98cba8a6f4ab41198dfc8a6713a47a245039f4640b42e48b4c896712cc530447188e2122c2814471915a2d2a0e4ca1713fe287c51581c9143502d623880b48a5f34f474883b71d79146634686668a2b1b9c416817e858f3e8c3d682c689ab135447f45058c52490a276c4df09d9140e2468a3a89db18842eb44d5844a371a1edc3db16e11336132889e874f0e9c4ad44cb987e22ca25ecb0b13421ba457544b394ca29d45318c3514e50cfe5348a5f14ca29ac3b78a6e85030a0419f88ae804f009c74042759f0a09d489144b18112221a255c6b92482120c5ab44a78916123450a44a3a1a625e210ec21d256a3d745cb447f970e20b20edc1db0e6e05fa071c8470c7214d407144739cbe33fc1db8e4088cb138c931852c88b70b74466419789c62fd2073c37f175d0096012819681cb039c07244578902349a1f8c1f307e111060f29032887301748ac443783d61d52192c1f30649069e0d384ae822304440bd42cb89be0b2a09ec593027910a60618a68834f07ac0d3442381822b7a203c0c512510fee24189f887df022c044802887c70df41eb43db891a120c52c43d39cd6397c3108e66878f045414443c580ee410a1bcc379169d0e9e2228b4286f3120c2468a3486e3017c190434f869e0f921b6ca13088a28321adc48d12510d4e89481c485c7002c1bb82e307c10d3e1bb886a869306d413c4347956e2ad45498a9f212a2a1219fc5cb08710c7e36d8120862b33a41da8e14861b1a0c80142ef95a6123c50942eb8d4618b2174ce430d861062171c0e907ad0b5e02c931085771a8c34f86a5171d03a607488708573045414842b7a552476a0dbc1b7024d0a9e290859a822f045c239429d818603e2143cef724e10a063468693115d09fe0b58ec91df509ee2ab83d10ec9086e10e822b0c9a086a13ac4bf0992132c58d88fa8437087410d88bf0456005c00c87c884af06d47b6423d927a24cc1688930846318943148d3e845f07b413f42118d463d94351862a837b02bc34a4055837a01544ad82d515b5083e087854c82db2aec0b68988840722241018c8106d631ea101c36d06e2344a0fec5f70cf1071e30381c683f7084450480c1126d07de05388ea83bf076c40d41bb9c8e34141db8e68837320bc5db89b905b627920d7c5151161069e0f681e7121d02160428bc91771066e0dc8a6882cf123c3d541538cee4082067c9f3088a27f2064c0a9019d02161188bb880d316d429e404d961629a416a8aea80970b544e3400784562daa002c005030205343d88007010a060c005804b0c764d347b9867309e2127c0bd804d0ab2211a025c04b00d200141398181029a1ec4003866d116a3cb47f585e5045e12fc30b819b112101a60258575000d012e2d78007800a41140258273010a001c31d85eb000a0214003934d1fd63da43d88f73078e09bc0a98182800f012c00380050306046c0348a7314e227fc3518a69091a1ee439c8a75030e0c0c532406980d200140c0814d1e5a1ec40c1804b1fd6001c08d800b04e6059c18480d31bee4ab401c81a70eea06ec5098acf01922b2a0d3c66b106222d413741678096001c0d78069010a034c6fb92ad0c5237f2034c0050302050479687b100963fac00381831ed201a45398a6314da111430086a313fe046c139892f21f2203c3ce8a6f0f0610bc1f381530606192c47a4069800a3cb43d8804b010a3fac0038069030501be30b815a80d308e408d827304ce0f840a9830906063e0c77d806f00d2284c54d893d12b62a940f680c1030e09dc17481a680d301a40b1406f8cd6127c0b34069823601a403741af94262b3c49e901d15a5058e4538e6282a704e409b889f061d01be22281f680d3192c5c1404b800a060c099804b0b0e021400281831ed2054c034863b1ee6117472182fd055e17ac187406982a601a40378007000a060c08d89e11bee29cc49789ff14d243e4061848d035d054e025800500d2161c7f5827102b6060499a843707ad01a61ec804b8096021400286390c12181c31d81830302053403483dc8247093c1874069882a0a02025c005030604cc0378007000a1ec479681530b52012c0ef89e11bed012e003808500de00143d88f2d0302060c0058f6900d20e2c194804b10720e34091892f14d627fc53481ed01be030c24687668247002c02588391bee048c2ad816282471a340914069829a002c034835b0992058e09c816282a709c42d483dd000a0604467817b00d2060c79687b100de0214003811b1ed20e2c20a81390816104423d8f9900a6054c53a8a7313fe298413a8a6e82a73acc091c4150272102c20888d908f63e640a980531cd1021609185b1010a00147f5800b04e61ec40c0814d25c215cc13788e70a06213a0fbcac3141a032456041238b620f9400285b103020214139826303e2048c0c141df94c629b44978a67067e29aa0e3c68d0c0a23ca026c1390266013441641bd94e6298c1688a60837711141688a96810b16c404281b184e6)) (q (ReplayFast.packedGroup 6 0xbc6d084e306621d1477383cb1c2101fe03f8cf504b2374c71c85af048101fe02480d1015a029c71c85af20e20d3a032c4e3005e368439f8345032e107c2a2917b1c3e329c149802b19ea35841c2878f00fe023a017c5a7194e38e40178e371ff614242d687f100ca20d2017c02f04c6374c04d8ca71c22027412c8cf502e635840b2829f234209e204ec02f04c6374c04d8ca7046a3844271825d182e0d1437c86fb1dda3b9c3c98e2701e603d453082b1252233d404e81ee81eb026c653802f04c6374c12e83450df23bb43c98e2701e61bec7738e11046a138c60b829f1ac24a4467a809d048a12d42a7854b0a5a074c29540f386de0da470f83571c49026e02f84e3005e098c6e9826904ba3844119809b01220d74079829f1ac203d467a809d04b2151437c86fb1dda3b9c12284b50a5a18a471840f380be00bc1318dd31c2208cc04d809106ba138c134825d182e03cc15880f519ea027412c85450df21bec7768ee703df091425a854f0a9614ac23281d38d4218742a340f597be438c21540f39c22145c718863b058d026e7088041008633d46b082b104b22fa2028c3450df23bc401880510d56416c0f791b5227203d407986a10bfe11340a2809b0f8643c204dc78703a6026c217447789c608d41a283690ef9112e271877d22f507be271823506d201442a1402f805e07bc2258ca71f0a448c25f84c911f500be26283cd0896329c891802f0d221c84708444b879a38dc017844b068900be0178cf504b211dc6e982f705f2001a262c2b1098e131465381790a16448a263c4c51f3a329a262c293079a38dc388844b8df63b9c225447784b238e47758dd288970f3471b823509c63bbc712827306d2220a13cc2790e210b1e314895a805f38441e68e37058e329c0b98d610b7a1bfc35f802f1dde3892163cf8517be448c25f814f058d0f362d88272813b027c04e8e270d32374a1e5cc611c610d4e0828e33080638aa13ccf0d024101fe02d800d00fe09e2160c3cf071509ee1a991a5051d09de050867880f7250456e807b14c105d6021817e822f045c09ec5af07c9045e2d78b79239e0f840ba8efb060604f45bc85af239e0f842c984eb112213cc7da84bf04420b040ba838b1df603bc13b84c70606049c13d811700864e620bac17500090dd668082a11a750c560f280c11fe90c1687d832c852323fc11984d4851709646f0428387d60a5418a42778b5e0c2c2ba41c983da3b2a0d5c03d09ca0a0a0bac37f07c901f60e4807d12d206ac515828b143227fc13b91070bd64d5418186090c76286c0ba8a1d144a145c1668a29060a493213bc07d12d2249c0f681c9035628ac14585a7145a1a7c1878277145209c450b80dd01fa1b343cf84ad090243a488487030b420ffc30593350ff2195a145c2ff0be604e4095907b044f0a4433141ab944201f40d5896882eb27fc50d8a19059a07241388303142e086c1138a1c80fb05d4514807d04ef28b42cc8a2082eb01f4516869f02ea28ac1458a25101a287c3f4879f0d9a249c03c81eb04ed0a2e493807d145a1a7c0f58447095e1e7c36689ff00ee09de138827682eb249c4ff807d145a1a7c22981eb095e1e7c366807705be425c906407d83d627fc1e58a1f00fa249c0ba8a2b0d460b7c88587570f3e074480a41758516072442185eb02ea289430492dd109205ea0bac84303920a2c1e589ff0bd60f3450d8375143e07ac0ba86dd0e4a0c0c50e924d061228621e6c45d10921a421bac28b13fe072442182d905a6286450d88b910921172145c9ff0796287c14581eb145247343ce86e11816286c1ba935514550dd60f589ff05160f2c8e68a1f0f3a1b846058a1b06ea0cf41e68c3f14490f2e1e58a2b0d460a2c0f584af0f3e1b344ff82df124e01dc84b9042879b27fc16f86a305163d0c03b892687970a2c4ff81c91086131422e8a1b02860b4c162853b14520014352806d20850a2e0e4884308a6111c2288a2b144a287c26285a482eb0514225817484ef3b2c50b41c9839207a62d4827707bd072642181e9145207242c18a2a83d3165c0f481c984ee288c0e4892683d328ac13b8a23124e037c51486a50aee0a2c1e685170b3e07a43e1877307960ed451043cd8b2209ca145c9ff0d4a249c0f685771ea647a478a85170b22285a13bc5870b2609ca0e4c1ed04ee3d3414581c912d10a2e0d58a2084ef037c2bb86930d8e1b343b6879f079a43e4885833d088a25a48508a24839301dc4ff41ab88ee28a40d585c7145906ae23b8a290612172c2408483144e072413881aa8393172c2418a2708ee28a449381ed0d46422451284450b8612ba0d5ca171432249c0f689ff0d46186450d821b0392083413b8a25088a41640d54277943628647b783f71f2644242b38a1d051609dc6cf4477924e07b44ff85210b3228b418485cb1432120424182db144e16ec3258a2507ee4224431910908f611dc2918a1b0d26075c7c18ee904de285a2e5c6a3124e07b4256879f0f7e27fc1538a290b871e7c366892703da170a2e3c6a30916249c0f684ad0f3e1b342e1c271142e037407e85a780da00122ccc48b200e249a2cac6a523f50df61be91c8822342d4088457f8aae1f3a2b9c2d921c115966be8e408ab33b0c2ac8e8c8ac315842478487158e0fdc5664561941a28541fb81668abb3b5407c455b812a) (ReplayFast.packedGroup 6 0x113c04390f8839b099c2a6801f07ea04520bbc5cd11de18ca0b0c1ed0d4601dc22982df249643240bb868903a207340b0441f82b209ca089c5c505560c0c14781130e7a05fc2e282ab06060a3c008912907f7197c002422b870e001210fc22b043d0fd6132825087e73b5496c426784ce48f21f4c17900090f7e335817a87ab19d460243cb80ba42b2041c083044106fe735829b1c1506ce0df878f097606cc85643b987120ee21ddcba70f9d0ee628485ab25290ed6062807c821316bc08443b3808602421d7c65b09d90e562d19226858f16bc163425391d23a320dbc1d3064d04a6129815b0b7e1324268814f11f90206045808902522142025c08105be012a040c08113c90036006801709610536005800d002e05340db88508727181431b40478082011a0bac15110b205d47964381871200121bdc17b0c962f321bbc2590f25006e00d802f83be0a64017401b8536006a1b9c7fd044a08cc66f432784fa08941198dc885e724ac52683271489095e1c2800483f307c40fc420f852a0a7c6ae8d5506c2355a031c2a103bd001e1b7860b00c6083c0039107061d083e0a78faf0d1e083c83d40079bda1174115826b1f0a095c0034063829e37b47d782f31176049c1158062841f234c107436f829e44921b4d2810a3e14fa1b3c1bd02150d8e08b834086af098c46780f3000d00260d282a50db61b143808009024201dc413411f98c20dac08f4353872218e205ec0bd07b246f21a7c8011a890d16154912886870aec25643418aae46fa19dc06106f6024219ac48d1611056e91e815a865713ec1b2852c83970e1404a409b8dfa1edc37f803b054a16d43bd83ae8043008404d40f383ae03ca027c045009d018e03181ca81cb16340724287850e295a190c1cf1d010c76099936885f301dc84b90c885c7111454b8ac7186a2a82170c1fb00fa10a449742c7822e470213cc23b1e7d062e07e86d10315092e2f785390c75082609a90ac83bf001410481df07c9090672a884c8193002c02280610676013c1ea81510262064c06442098b5e3642100c05f012107be08b856e83bf077c1c28d7883bf0d740ef87b50e9644ca0efc1d31b1e35b41198d8b0c5244d41bf8d7e83a716c40d5c38907c9065e2d78208831b0a5401740d780fa123406b415782ae0b0a092c75109160fea01ec03d024a3d7c19a416582ca41ec005817f03064d3431d8f7301161b9c139863903c2181c072884e82cb002c0b2817f0306022c373853520f645a429c82730bc6026a0b2c18311f214d429c907b1ff6002c044808b021618dc302809b04e5051e1c2832080af13ec02b410189061c5a03ac075150503de7f580af01e103d6721879481e7075444940cd8b6e0a6c3108684817b155c42e40b785262f62051c2291b250276305923505f20bc441a409b89b620a40724075950a24c404e81ed016e12a4099879d0f0601d49b48133151217c483d8a7e80eb026c5428931013a07b405b84a90f361f2c09983e7017a01d44ad80a3151e1a7c85840a38bd6126420d4075813a2a1405b809b017a04140d1815f02421b4c3bb813300ea03d41f94075813a2a1449880b7013602f443380a300e902f61f381a302be04843698777126207b45458f0f0e0e310c2dc909f151d028e0a381cd03a21a8c08281a302be048436981ed09521e7c36687990f161e743ea80a306561a9c05e839501ee408c1b781ab2231028e216814109521e743ad837300da3f4203ac5ff0d46026c08283e70346057c0908f0b0e921b5439786d3150a24c404e81ed016e12a43cf86cd0f361da43ce87d50f061e944338431068603cc6218a8b019a29840628ed9077603ec03a80a281e7068c0af809b02421b4c3bb81011e1e03ca080ca8f150a24c404e81ed016e12a43ce87830bfe10c41a083430d46026c08281a302be048478587490daa1cbc369879b0ed21f543d2886707d2033407985d30dee0e4c1dc40cd86560404353862f01b2063417086f081370334194809a819b04cc04e80cd013a0d74542816523c20f942d68d8882cb4cc496380e700820eca066cd7306ba42746458f6d06c60dbc0668d8681372a14498809d03da02dc254879b0ed2026c1e040f587d24da454440f38346057c09086d3020a2a1404e8931016e07b454780f30b72427a079c77707ea18fc84f40b789160c2c547409d813a113c4ad409d86ba1144221898109ae2a2204dc931018a298203fcf73269a2efa032c01f001e092c367405183be236c164404f80c20dec047404987024b1a017c02f1b4201241128e10809338e403286f9013600bc6d08155194e013c01885af09e647046e98ef3009233d402883df016e0f0c6b0807f1c4a0d5c713831d22d64c441da835280ff00bc6d08ef114ae0d9c718405180fe305c1bb83831c4a38dc0288476809316bc02487a310aa469483882e2813716bc04d820919e9026e70f80650dfe1d2c27485af0e16316c719406580ca38dc2d88e3909d602740798e11013633d471c80371e42096470f8201016e0a7c6b040f380ca38dc04d8cf51c7213ac2d883832382387c7908dd2813b47046e9409b80ca38dc71c80d30616453a032c06500fe387c8d5809b19ea001402082931c2216f48718d6120723ce4053842a8137019403f8e1f01360dac718409b80ca01fc70f8e390b5e1c2c71983b7007e)))) (q (q (q (ReplayFast.packedGroup 6 0x196c6e7856b23be00f6154818d099646bc035837c804b16cc1d7856a801300240a192ac8013044495685af076a029445e802509d209646ef83b718b61d3401e888f0f2e00246e78c970292017c139814104d2045c8c3856d064a2fb201ec11104b2377c0d285af0a3213c43e786730aa6028c6e7810305320edc01e832f09c20d741dd828a81470aac4b181dd26420ba2012d2ad06c60ed421083b5014a38f445e92ad0b5e1f3c2648025052617cc05182130515028e01b81110ec21d34380825901461ad2012c6730a32460c20c80250d8646bc8ef40258f9e13445f084c90ce613c446e860908020094097830e876b1d1c95640a5a55a16bc38592ad19ca050c67b81091a02045c1a08cfb07d602942a88421076a1d0c3a487b71de60e741cd83b90d2e11641e18cfd0b9e477c154818d099646bc2268512877333dc68384e50632339c2db86f709f208fc67b8d0709ca449c30c87f103fd0ed638c8cf685d73e841754383a29a18ea1bbd34d08910dbe2d7832686d31a4c21a83d6869f024402dc06100b5011e007804686771f0409c9368865b0d7c5da8ff122650cae40e882c862741ec47c8bca85eb022404587b285e7030c1da42d5a2a6001213ec013080e01f212fc05f028d065e2d38caf04be017c0a38e6304be0cb44af8e4106820d5c0cb82731ca6377467f825d06ee1c3c3a586ba84c32be42928b0a84bf398c2d38caf02aa0b1c2d781970e8e37741398cff08e609640b591731802159211ac15120ad08862778383043b450c002420d99b209646a8410182022adc2458acc82f705ec17a854c84170f5c1ee41f987860f720d5c2bb095d06361549046831715bc1f085571df5050e0aa8004827b0a840c641218c7606ac00240c9917e065410e409b83da062a034c0dd01fa3ffc831404fa1be434201ac0351dc60e14088804f081e01a4201914b065a04f441384dd0136070c67e404f870a013c064911d083503260278111006a0e141b88ee306e6340467e8431229a04f2027c111007600d41c283711dc6102409e84e7054a0e1420481551a0a39b413e8f070d6a1bec1968ee721be0cac72780c91e2100d608883850286102409e840306e23b8c0aa82a5006a39b413e8e691cc61ad425a81a50dfe0d9436c8e4f0242057c0274143870a0dc4771815502223974736914d027a137c8a5827d104e026c196413d8b4e32dc0aa8e7080d30dc403441119ad600140a181f9069e05546b18111027907e62d683891765050e1ab8d4b032e333c12c8149077235a402f81550b5e050c8c285750aaa155c110845d0cee38f45cd414984d641020a1c5af03dd050633688b5043e0afc135889082230d7408b82c7032e0d046a58ccf1aca096493e407987be2f8a03bc1870476097a032c2712669004e03c81411412004c30c80650a4a29040888a09046a019649581ed002601dc03285bb148d05060328a47088a004a03cc065148e004c22280130c3228245d08a4b00ee019452385ff11da1f643d084db125501de03c8077147901e600982d5141101de009807712e2282416d836f146101de263801280cb24ac009806506761352032c0651482004c19d897100f201dc1b48a4a80ef01945208013067625c422a8a09012a1494610406580ca24ac009861914120cec4b8845300ee04461ec82f280cb019419d897080cb292c49580130c3228245d08160802701f45268111147a01944b881411256034c0a18447148e182400984510c72178c44d85f3148228c40fc82cf2559050e0a08a4b00ca25c40888a3d02861a9450482d3078904460328141149a182c0a4842700fa001446f8b8b1ece04446fb414980ca25c40f58141149629342238451148e290461f8f1321124a849aa833d07ce29245228a4f00a618fc2be910324d2482c3cc40658282292c49581ed0d4a2934429820b0922291c0328a4501be15f40038005147a01b40458089062605243018f4d10ae1b1c240876d0d6e1ea43f5863d08c20e3444e8a4880cb082c526814110a609cc0778593000e001404580890216118c34688b500ca0dfc20f420b87ca0506526892b03da05045228a090b4e082c4b88271000e28bc51e80dd041a0f6452084d7148e3b2c22186c70d9a3cd43cf82610cfa12ba105c141148a0f640af855a8283169c49581ed149a3d343638f35141213b451e8141000e25c20a0ca4d125607b47a686c71e6a28242768a3d0c161b2c37080df04e201f4517858104c2417c105823b235e0b2451f8a4702820bfc2238573146113b649587d70ebd136e22292d886d307ac1b444d592e2131e16f8a08867728240a8807d02fe07d419d449182a23d542488806867704e45184069881e01a44b284c680d3324c022833b03860dcc01b8411080601a40aa827c80d343ec1128233054236ec6a380691b7d131e5bf8e6e898b010c38f9038896f36641148e0c896b188401d82a5104e417437e84b70f6e474a258c33d1df512265698a9d05a22a3a23bc6930fc111962ae90f8815716c405586ad07da0012055c63b08ca02ac7a4800488cb17bc2d792db038e4bbc002444d86fe001202dc05b07ad023e4bd8443089e2df200bc00f002e2074047428189a20a02218c03b104e1bfc36c86f90eee0a942b88f0f09123c5a216c3d101e1018e14f8062885301f457890531601021e4a08ad503da) (ReplayFast.packedGroup 6 0xcf413d8b0f211a0f92049c07d0422024c58b8189040e26a44a4815116120f941f08f55097a3a02049c07d040e26a44a48151001608d404983f701fe075c0ce841708320924416835100c205dc25c820315f9094e108830b066a01f2108c21100fa252458f822385862c22108c207063a26a2103c949040e2c740f5910b0f3e1b3453882df05f1081e0af88071eea0012065cae501960bfc57a418b888a111c0c58b1c83fb12b45ac8e80834f0b6c16682d9163a2bb40c5c007135105de17980c11611047e56f8499002600bc2498b4504e22c8c13c8303166500be13e811f037d006e00d82a1005d051642386388283448c0bd822e80e701cc18580d58916035209dc2dd00ed035649f807309020404912830702761a041428301158e29d40a08145015609c403b8a7d088a03520a2c133151e15d41f2889702ca41ec244413b890201cc080819502761364002413b832a071409d83fa80e701cc25340bd8fea0822056c38d06520ef2039c481091a283c32580ad12ce01cc996934703d602f450891cd0f3a1f5499680770cf217442fb8a0305ba3b7c3439008817b4cb403b883f0cf207f452885d107be280c2fd82dd05d6442a039c5af14221a944b381eb124a088c50382e10f8a00545058a010b2603bc05e8a0d088e051421b81a70d0e1e6c3cf90790ed21b343df833d01f2166c1eb8073236a062c1c68ef109ba46341de40bd87ee148c1a5910902b102b6507848d090224940f6817700ee02b41038a11017a281c22791cd0f3e1efc16540bd82ee01dc49280bd07ee0b841b685a708c9081e2d780ad8902283c246892502ee01dc32580ad0cf2081c503844f04e201f406a8a00840f05dc16483f708120db40698558815b1204507848d124a05dc03b81ed0c96081c50382c907ee0db450686790bfe174420482110ab2094c28b80ad09760b041f04207891a28442408a0f124a05dc03b864b089e1d8c10386788597281c3b1859b14210b2641f91c50c9611ec0ea82b7830205fc044832a817b47147db82b7017a0f642bf40bd817a105a0bbc83f0c9617ac99682c9238a105c20d82b725e213cc36b884707b205da164c0d307fa0ffc17085eb061247ac1048a02857f0afc249892f00fa29d453482c38d3e0c8486042bf925e01f4537848105c20b0c3528a710312110406e82be858729a453781891d010afe1388a5e85574ab41ab8326855316bc0e3428b8c5201da006c00b00190a160ca82348323064481640a5814a0b220b1d0df02c509ee1c7818904f64ca4235867d0f221dc41e4427b8cf61a0c855933e82c314840b0423f8c0e0d4a11dc5eb0ee902be05783f4845f053c28540e38496038a0f8c1f108fd087614282c282f71fe415f817a839343e476a81c8842708cc8b785bc841304f411f41f384e6077600582f50116133417e41bf8846254a08fc11f04f906d6179894b018e24b208fc2f3018e250203bca73023e01dc1778ad3142624f4016c22f2166073c016879a80ef29cc08f8a1300ee123455d407780ee2b3c08f8a1316ba24f20d2d1d51e6621fa0c6c2f51ed101de49e8abb14e6047c509848d10fa1c6c39d827114f6037403b83031549047e55d830106162a945698641052e24f2081c69f24e5023e08189e7011e278c4d0891b203a004c183811e828f079c24790030d0640a2081c3091372040c4d04141963609ea047c9a1011e047e4dc810383ea2622047c55b07b2277448d80df060e26840098271018208bc4d8936b13ce08ec18189d080bb047c0a1805d157609c40028a69070a452c9988aa70e3a130412a844f1bed017600282210b52040c08f83852296051c1ee837126621304182805d00b6023c07f83ac827f0e148a5814707ba4cc426084f51196016a08fc257023d04be5c28a84823f088431d84f50439040e42d800481d3138408f40cd911a3462052cfa30c1e2c6a01bcd3904b237ea015c24113ad005e00b8f8b00d604b400bc0170c760e241c9802b0b622e9a015c00b10820f9200bc02b002e01ac00580e9014a10ac0da85eb0826178c20685ef082a20dc21e8037019a07742b482fb07ae157c23a40cd801617bc2f1883725aa0f5c195805f06ee213c1d08052814b04fc1a4808c802f002c03585f30c760e240668017014a017c10440cd8be618ec1c4800b0b1e00ac1a740a58be618ec1c4800b014a158c30683e4814b17cc00583d10b1e09bc1e6863a8147207409a4037807e00dc688409f82f20f2a01dc03b022101ae5d28c75070a2e94015806b174a3b8c63a406b920a18ea01ec5890b0a161c4719254804b04f40df40238b12161c9034009a55a16bc1da80a50012050c45e82591bbe008c44784f10f9e10341a085491bb6376435d8f2b2329008e9568009028622f405283b504b2377c1db92f50e861d2477987b7007a0a2c01285490aae376404f839d032e188424282cb03ea008a012d2f50e8a3b9c3a487b7076e09642d78197022e03341b58621004a15b46e7845f0cda07cc5cf8d92807b13ac1a08dd9013e4bd43a487b70e863bcc1db85af007a376c8ca854911dd00f627583411bb23bcc051854909a20e741cd806b08b20f0c2db91e3007a373a051c4eb2362196c33685dd0722487c6e7406b89d60d046ec8ef309d20c642d7839d07361bdc22c83c309f201ac30c8f8c80d713a434285d70536)) (q (ReplayFast.packedGroup 6 0x3c60de80f11125033601b871d0b62003c2d780cd0a6e03b603b86291bed0336066933104e20462066d331012a09c4066812904aa0c0c8bc40cd813e003c138871d0b6216bc036853700ee08f431484650392031453c409f812a053c030902d019a087404f869308f202bc7c1820a81c309c4094409f80c2025423c82b30e3a16c42d7809e819b16bc2d88061012a3e8c23c82b30e3a01d404fc53710321fcc04f81f9050d027e2d885af00c2025423c871d019901d617881cc80c3017c1f6837100c2017c13193312371018600785b10b5e4a8c02f85971bfa1f4c0488043041a09c47c28eef09f21fcc1b08212801f1c740078037012a16bc0cb824711f204c43a78009233a09b42d88326801f003c1ee8587012a002c04f80ed00e9003e26980950b5e4b1c00792ad216a4da4030835880eb049c0d983d6806f16c400b401f80860d9a00bc383003e005c04a81e907ba16bc31c88070c164d6407088f907ae03fc180814d057201fc5d88495064e2a9c03a820f068d007e00f80430c72181430580ab012a06b47b9823f0c76005c0f483dd0b5e002c0f0809100b617ac2f7884f1f220e84015c053006e0a44534401f812a3dcc11f863b100e0f7400582470a8217bc015401787ba07a404a92d7025a0f3c0f98271000e448c0558017003d04b602d83b30259007e055836f0c7616bc1ee861900ca101407f81c1003e03a4004401f803e299a0f9c5af04e20254003912301560f7469383cf00ca15640d6836f05c201cc446803714cd04b605586190b5e165c7558ec5002e228c119812d09f213f427d82d51df63e146de40ff81fe11b47b9823f0c76002c07f858b109d03fe162849a819b37f46fb83650fe5007e06685af2546165c19382050df21bec773801f01fe14042948eb6803f07cc73c8db71d0637ac6ba831b003d03fe2d7836b06be3a72074c7d31bfa37dc0748818811b010c0488077011a4d3403f81790006099407f41fd826601220f9c52909f613f46da41a9821e05ea0bac8f902e904b627189ec820b25644628092803f041416b400d83e63ebc00583e5003e00340c188f9008a0e1c085863b09ea002c0a28273025a039200fc22103510066005801f003214520f9c3e503e61054115863a83e707cc0fe81831dc618ea0fed07b0be62f2a0f9c1d7205e0e14022849c83df10a44a141e3808a197a0efc30d16dd076e0198332838f11640b384871429033e87980ce8367002417b8f828353105431d41a7837645fc0d481bb07d6155c0d383e4835316bc0dd41a787b207ba0ccc29f052a357a0c5c2b105fe45120b5c00b01de0d9c0b5416f8a82127499881a082db085c530404b809605b2097c08f025e0b641698b2c82cb03bc1f1415d83a6001206fc69f091642f2041c2690e9e020a061c95b05da2982043c26114d101ee4ad807b010e2b7204ec3571bed00068a98f690001026e06f857d0135008e05a85af016a002c055809d04e216c42ad824b0c7220341ec8005038e2e2c7c580f11e76008c313409d860209c40ad809d0c120572010c0210c3502d605a8ad10d3e24ec0f68093157201cc081802d0f3628443e5911f06022a8a016c48f005902d6101830b1422165449d81ed157201cc06181fc80472eb405a860b10f100861448023078d000e002808b02de0014044808b000e002c7fd800311ce0592001c535000a001c005800303b62fb426740038a7604ac29c8535000a001c7fd800b0316007c072802124be000c2e081dd061d062e0028089011605de005851482df00140038089025a002c9a681658d9e007c28a412d9ff601fa095c13302c903fe12e816f06ce09ba065c22f22450126021808d06921d7201cc07705c600e201fc03f03a63b0201fc03f046639c201fc03f1dc6032a01fc0ff1d2600fc02080490366077c9a78e7080933aec1b5835f1d82012474f403f83a635047498ebb01fe3b041b5803f126a03148b8403f9d763a4c1b58d41007e14cc89083310e8a09647738dff06ae37346308e708243066411a40ff9ce20e247608233019503d611980768197058c31d80768127032c4d480f501fe04ac0d1894902ee2c2406589a901262c4c0d180d303c6111c2468d2f095204843cf84130d9a3ddc14e40ff81fe2c72095c0f500fa0c1c0d38ae481ff0b7c53840f5819626a40498b13088e065a065c0f515ca032c58e800705fe11dc2f9812b044d032e07a8ae506122c7c0498b13088a2b9418380cb00f903d60498b1301fe2c74222829301ea41ec02a819681ff03d4005800711f2060c0bf80ff01c6022c1398bed049a1b9a07fc09316262bf4221821081eb04e4572813300fa04b408d894903da024c589800b0352081c07f8b1f091e08440c5844515da2c7493080f501c62bd432a81f3000908460cb81a7834e29c2103c4bd0d3e2c7c101c5eb024106a609c8ae5025a024c5898afd088606a425e869f000e03d458f81970bd604f20d4c13300fa06a407f8b1e8353088c4a440ff929204cc03e830315ea061c7408b088127081c4d4809301fe04cc03e8f6f081610440968139082a3c4c1468ae5066a009207fc20726d226a2049c2110616081c4d48211129201f40498493162e2c240bb818901fe182425e81a9267e046c3cf86cd053a01b40c140ff80fa081c4d489490422024c5848493162e094c0f68151087e) (ReplayFast.packedGroup 6 0x1401c80d3000a010496a83e107ca235c04081b103ed00d601a801d1c8d007e132801e81c3097417380e0806b00140aa8035082a3b8c12f863b02c60c9c03b415b961a1dac579415782ae41ec2ad41578ab61ec4021933101221274100884502ae17241a240018002141c2878638819300740644153888e05c47e9842e828711142ff907903a20422096c5eb019319e40648276809f053c0c84019845a013a008c011003104ae2c98164816302c4216403f807e332a05bc0b7003503860708f9c822f130c096410987e64e2206bc26b02f500768e781090b5e0f940ad815306160c24069801d017b00bc06b895a803b054c2d783e5022e04240ad83410e16007406b80bd07b60dd205ec293238a168405e40d783fe08c4463401d82a616bc1f28117072a04240ad889106820f8438582c7028604ac0af8167032e069c00480d7250a11148e28b05003a42241b4416785b60b820afc3d30a0a3afc3128eb082a716bc1f28109022e0e540ad83410bca1c2c16383e1028605f41f181d71fd60c2c1818309201a034c0af8167025605bc0a9802482df035c20b80090fea0b74141808e82cf04242d7870b07ca045c1ca815b07c20d04185830907c6075c80680d302be0c0c2f281430412054e58d815282bf00bc4ad83791a7634bc3128d0082b70e0431d412b836a004c58580c112c100ee09581330076060a0a6ccc9070a3aaa005c00b07dd007e005801e828b002c0a2413f8016063209bc00b056d048600581208147002c05140478016011a09ac00b05e904b600582808103002c040411f8016225208cc00b06cd045600582408217002c09a405180160142083c00b035d038e00580e281ff002c44e40e1801609d206ec00b0215035600587ec81a3002c44040cd8016189a00ec00b0039032e00583a48193002c32340c3801620e2055c00b057900a60058028814f071c0b38acc810b066444b4067a1d611f2027c2b500b20852010c2710042057402e85af06120c0c089866b009e20d45c88005045e2e2c1288067014e1c82027c005004217ac2d7815d04e20c0c184867500ba013c042855b17160e1412881bb014e0ec2027c0210bd616bc0ae827106060c2433a805d0252029c02a819701561f040278385034d02ae9b4840d026e4b549b8404f804217ac5c440218b62013c18582710b5e0c0c02e80050c7603840108043014e02ac3ba816e815718ec2d783d90eea058c5888ad915ee2c649c68b0a814f4ab46fb809f8a6e0a2c6fe4021809e18ec2d78303000a0384185830904e2017483d817f048e008410d801b12b6029c045809f0d2604fc5d2802f03fe03a402a40a7801e030a04fc00500ba002c41c849d0b520f641bd404f8612027c05384210b5e0c0c02e80050ab618ec7c58b8b07b202ac00d895b0eea047c1d4804e815716a42a640a78b5e1dd4181830b000a3e2c5c581a103c5027e184800506163f62035c0230009017600280398046034a003c05d0ab600e4003806b14ce2bfc16d8add06120bfc0f7406b8ab6053c007818080bb0174003855a80bb09c40cb80051f9e003c3e04039829e3f44011c30100ba00ec0058023019a0c1c185827100d604cc2d78389032e41ec01c9123064d01761838023061609c40078541006e0f742c3854d045e032c259815d06dd00ee011808906ba01ac02e81330b5e186429d83d900fe0e14055803b06de3b146d881ad1cda3bfc1da810680d701740118133060e16bc04f8301006e022429d83d900fe18ec1c280ab06de17ac035827101aa04cc34089d5067e228c77f80e8813f0c040118133060e027c13880cb0fa205fa04fc2710616017401183070b5e01b40db809f029e3e8c0c88541022a0f64903409f81aa01dc11e86a31db2015202ec023060e16bc04f80a700ba09c41858301019606dc5ba405d80460174044800b0116064c09985af0a760f6418092db00fe23e40bf863b0bf602ac2ed83d504e212040db8ab3126e2af453c8a9f0cfe07b4826858106221e62053c3010041027e011813320f50176007805d006e027c011830700aa09c4117409f86021504011830705120a3c0a7846706a9017602e8023026604440af83070346002c2d780c900821c7435680d1014e0d740c9874f013e070c3a084190e9a1b0c44b831e819309c402e80230b5e165c06e800f1c8e4ab41ae808906ae0c04094815b0c3214ec1ec934301910376011806d15ae251406e894503da03f4366879f06162c3482684810359008e2d78023032e09c41808b8b11ae094495680ff00ae4a1207fc0950046235c5c585af070a0f647628a43034d015e04a8389070a0dfc0cb835d0b5e165c30c88070c7228e43058e471cda03fc02b40c99cda015e46a88f0804702541c2837f060e16c4185835d0b5e165c13883011716012446b8251174a015c0119321019206da02bc5b10b5e165c3908dfd1bee1fcc3e9862900ad03fe5ef826d25590336099808902e9027e2d78e4680cf065c95690e680c3065c0048066802f017c29d807e801f16c400b809f012a16c4007854126621c7400585af04e237f407982bd11f20332007c09500c2003c096933101fe027c08c412d80864b1c24e80f305ee05641ee411991f2091c066c2710252095409881d8801f03fc00785b10e3a033431185af0a6e01da066c0cd0b5e00fa07fc0cd17f1))) (q (q (ReplayFast.packedGroup 6 0x256c24080c1000a01b4232845300de061418a811b048e023a010c303000e1a9402381a300420de45ae4021929e255c99f879b1e5e2ea48ea81be800f011c0d18007007a079c002806d005a03e401586c906063cbc0229011091a0082023c047007a012c18583010056011432082970041011e033804712520c2c4ae404780ce02041858a8f00ce020418586a5001e008c04381951696031402389c302c23b6c4ad84810496038c2648114808f0c2c007801700f600ec023895b0a420fe2043c07b00ce020418583011672005c352800f16ae063c3228b4b0956031412d8edb1db24c9c11c89c300da0e3413f81330e1102060338a3b003a00bc06980231a0a280c0408481264608dc37a4081825a05744ad85211a79019e32d8081200e11c404090070cb6003c04380170956011e0778593026612040ca8e8f024e052c011825700764114210804726162f8c03340878102401c240865b000a07f446b81c5225612aa040c07b12520c044a786412056254a03dc1eb03da245401e892906160c044ae894f126201ec99287e70f7e0a9c93a895b0076254203dc95d0916254a037c3a7046a241a035c00500d3007c04a406788721b3a030cfa3205a044c7cc403f803e001201cc01d02c6007c31d801d007203d475b40398072007c31d801d01ea363201cc01f003a0d741c2863b007205a4031895b22661d3439882e50566062c20e403981ea3a4200fc03906ba007c00e838900da00d489987431dda044403382a500c200fa033c03520da0aac8ba406185260214033831300c1019e682801704ba01d46f192ad048501861738f8b241d007e1ae8035003a007c7ce8049052606dc8ba401f808600d400e835d011205e400f913300ce45c483687431dda01a4738829b1c1e0fc409b8061013202a472b83891bc6341419385510f9a0384122406986ba00d400e91330e863bcc0bc840d1cba04dc03084131cae378c34b8e68803f05e44508017003e4ab2033c293021641b405481bd25590196350809b0c521292030c08903e1001e0038104801b001c006405d800e02d202cc0070125015e00381aa80ab001c1a14053800e1652028c00705750136003891e8097001c51b4045800e2cd2020c00713a500f60038958806f001c4bb402b800e2d6a012c00713e9008e00383e48043001c5a34019800e27ea00bc00704e500460ae82c4801f001c1f040098bd609da003c00504e2001c1bf805d0b5e003c00b801900122e2c02581b9033630fc17f90d504a237da004c01704e2008400383d907120e14011800900ba0044467812901e203cc17f83e902a2052c18b8067016e02f2008c0070116003c2d4827100420dfc1c483850046002402e85af018605fc01b82ff0022050401284f7081a104c884802a806f04e41874025811609c402e85af027e0bfc0a08051020e1fe44094019802e008c00780130b5209c4010800707b20e241c2800900ba16bc01a819700320094045808902ee00dc95680c30082056c89188bb043d00de07b8129016607c417f82f1026212842fc801b074d009600c8007032e005c00785a904e200841bf8389070a008c004805d0b5e01845c590d5268a0d5c128811706e60bfc178802f009217e400d4019801e005c2d48271000e0e241c2800900ba16bc260801900c22e2c12a401984e212fc7c284c300ba022c0448177003223e4123936920f601bc05c4019806a01742d781f1255a010200bc00f000e0e2431d801700ae17bc003808901160e2431c827100420f640118009028a0aa407b80dd049e2ec41874017800e092c00383890c7200241548145264200840118bb1025e022c044812302ed003e1388021000e0e241c2802300da002402e85af1d8a0534693849b001e18e431d824b1ee6019c154819d033e0942007c05d0b5e434431480f4801300241ec800e8013003c12b8005001e00dc1ae85b1004a0a4c77f8009071a008c01e8045002e00640268009001e00dc2d8803d00460094149835d0112028c022838d1dfe005c00c836f258a41ec0f0404d80ba16bc119852e8033017403982bf05c222ac03b4017804601f40f3806d0b5e005c0018018808b41b401a403d804601b40098009071a251458181e700d209c456b4037800a0024011807d03ce2e2c1d584c900da16c41c685af04e23e1400cc32700310096002806d0b6201ac004838d00fa008413881e700320dbc01e8f8517021444381830e803324bc535806914bd002600280650b5e01742d88dfd001209c4003802301620dfc1ae83850fe637dc314801900be01fc07a40198b2e16bc02e8dfd09f64a8c6fb86290a4e1ebc76e8ef101d2206429b805900321ac410a81fb00ee0acc31d840d055e2f2c677400f800a001e02e85af0b2e4cc4011802500860114007804d006e00d40888ec5034e0574073846f1cda393c040844b000e07841934037806e003c011809500da09c40ab805522460cec0ae8052809b00dc007807b02ae013203dc07b0046004c01b800f03ce2c2c04385bb160901ee011802500864da404a405b81b603f2012c5b10122017c04a806d07ba161c02d800f006e09c40108157093a009419d805386de01dc1708465125d00969988541225601ec3fc83ad00a6126c8bc802480b7161c02d40c98bd60322074cba501d102064458e6c808316bc1938d7c8073) (ReplayFast.packedGroup 6 0x72c0088095003a0d74009829302ba41b40068326802701ac119801d02ba3a42008c049000200740e9806b04660a7c6c640098032002403980130012007c00881008013008400c8925002a00241838001000a116c034815d00ee4c844684021802a401c02e4015803e006450a802300120c1c0008005071201a400a82cf26422a7200cc01f004224fc00c8a748043051c02e401f86160b84011801f061200840048015032d008618582e10046007c0108076803f17ac064801f057d00862298008803300140368019004603040f280f9005a1b343cf802100a2015c02a933f034600940d180d3001a05f41b94025890201dc566844508a61584563899526e20d4404581208043006401180c1001a068c30c815d2642008400b80890116000c003934d047e025c13284cd06e6037415c830f011a039408f40218046057403680c101f21b343cf802d003200340d18f6706fe0dcc02e86f525b2029c9bd89e88033006401180c10346007e00283030612007c01080390fea2fba00fc309000205cc021820900ea429401282ac8033008c006815d000a007c03680c123420dcc00e866b022619d42f58303061200641338f83015e0f7c24f802f00c202240458017023221cc02e807700a603fc0ac80651156009c2438b76805f00040d1810d0012047414a8ccc804b00040068fa3029e013c052811323320092015c0a5214900a61ae8022804b007427f820d05464ab200cc15d1bfa03b4956400f897e1324284850d0a22051403c400d801a1134011400d8032003400740218562006c000400b80be010c7cd800b0121006600c815d003a1a6400292ef013a027c956401982ba001402f807e802b0004191813a801b3bec00b4009811e002400a8019001a12341858036801b002400a80190616002401b800900b2003400a801903da03141818041030e169c7fb4015801a00240f68059005a00dc0088c6f004900260068009018a07b401789ad0a621a0c8154009802e003c015800900460d2c77d838d0616003400a8fdd17b6049200ac00d0f361e7c3b486cd0f7e0ef407c859b065201b428b838a8013002400a802f13e50056006848b200d0026015800d03da008c00a87810f0a1dfc3b486cd0f7e1e6407c859b1fba2ef443d806d0a2e120400480ad058100560068033002a1f14015801d06ba0084240848b090600241c6830b13f248940228029019e27f496c879b0f3e1da401e83bc805348941d183a1032a03440188d33084a34ac1ff80cd1a7a0e8c1608c83066e0ce499b81150052086467040458742007400681ed028627f406883cf1a3e00c697788550581002600e800d03da3bec095833d069a050c0048195092e409406a89fd0bde0282004c9f9001227da010c7c503da1a947ee83f91db24e1c9bf879b03a2036406d80310d0e15ec2bc876907820efc2708021071a12c42194033801a07b401789ad16ce040c3fb879d0f36265c3c1876907820efc1c6802306ba00cc1e18efb067a0d2c4d280df03be14c40e880d901b61394343857b0af210cc37a8031004100ce00681ed005e26b4081879f0f7e1a9487889a2805f0c2c015c02b001a034c179802306ba003c00e8015005e01f44cb848d10fe1e6c3b483c1077e0ca41c68efb02560d2c1bf8eab21a214f427090e703b61d0c76e839901763382017c00d005e12345ae402f8046003c00e8975005e1204866864b265a25e401983e71e02075402291c51a2a0f3c19b83390196128c6994045801a003c011802f003a0ca422b83cf1a3e00f43cf84db087625ca01ec6a50d9a1efc07c859b054e00c428d86c0806725e400e800d1a560fdc4b984a309b617fc084879d03a23fb2017c00d002a25ac1ae83c303da1a947ee83f91db24dfc9c3879d0f361a1c2bd857903a2036406d80310f061da41e083bf09c20e340108efb067a0d2c219897280570034179802306ba07b43528483177a1e643cd879f0f161da436687bf005601f41fc8ed9172a03ec1e084e100661a0c2bd8579039e036406d8468805700345de879b1e5e0bcc5d4400d809a0034487802b123a0624017808f03ce3d4c3cd8f2f1226031c4f8402f805624740068487121d00ae015892309260074489800d121e023c06980c7091a34e2015c00d121e051c0264011832a125400284d91f162e2c066400d860e000448981f51221001e0ae8f72800300ac0038941000226640258007001a0044574400d800e003403e89410056011c7ee879b1e5e007411d8ae3005e2ea2008c007001a01f40008999128200ac0238fdd0f3e1efc366879d0f061b840f688850d4a29840b6859d0b36077c01e907501f21a1c2bd85790a2e14742e881d101b202fc96e815315c1003600380011332250401580471fba1e7c3df81ed0d4a068c0228ae902da166c0ef85170ba21a4496e8c0926fa2b82000c007003a016c96b800d15c2004403e803b208a2b7400081d308862382008c0071282004457482c315bd0046008805b92b6001c4a0802b008e3f743cf87bf054e2982023c0470346001c0228ae909162b7a025c95b02c22982023c00700fa12340038ade808b0c2c03e403d80e2016a015c00700b100861cb906b073d001e02381a3000e051c010895d08e22d72010c02112a60c0c010894f000e011c0d1835b034900860108047000e2d74246801d0476)) (q (ReplayFast.packedGroup 4 0xc000802300da00fc14a835d0016001c0078043001202240bc801700ee004409e840d002600342918a6d088a45c470c4013800201dc168805d02d63e8c54a8065047900460bc8089098a010c08780d700560fc403a813701d604d405c400f80060004011803f003a018c00483130109001e011800b0c32057400380090112023400b40078046057431d82c5000e000c004803b002e0c3c18981dc8007000c09c80088007008c1c28023007e074c00580090116022400b88f9003a0d7414980dd000601dc8ba8e8d0c523a42001c01d00064d44126814480130024005c013003208cc008801d05260054114800b02220a6415285170a82091c0bf801f029205043e88083001e006a00fcdb3062612da005c5170a824cc40058326803300542a0933100260a4c008801f008602ac00592c703ae140c92881d30042089400c4021806a065c7068e4d05360cb4737840d1cb5007e00f801d03a639b200fc0150a82004c1498011044a0a5414f815d1a8e35740a480d7028100560098293002200fc1198295053e0054031815d0626357200ac013007e08cc1128295003a00541c48dc880330a540ae8d9c802b0a4c00e814903a606a471a401380260054006802920d9004e00e8013006a08cc0e98e90802b00740db40138442055412f83268023) (ReplayFast.packedGroup 0 0x28023070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29693 : (runProg 6 (evenMask 217) (s29693,get4 s29693 0) p29693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h54 h72 h82 h84 h86 h88 h94 h96 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3996 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 (R Z885 u17 17) 18),(R Z5058 u84 84),(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨Z2135,Z6336,Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z7568 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z164,(R Z4254 u86 86),Z164,Z164⟩,⟨(R Z1259 u17 17),(R Z5223 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2348,Z6728,Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R Z7746 u54 54),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z406,Z4688,Z406,Z406⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5381 u86 86),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2610 49),(R Z6978 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),(R Z4923 u84 84),(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨Z1854,(R Z5810 u102 102),Z1854,Z1854⟩,⟨(R u63 Z2826 63),Z7146,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R (R Z5079 u86 86) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z6472 u92 92),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3085,Z7597,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z206 1),Z4314,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u18 Z1303 18),(R Z5252 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6809,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7806 u54 54),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4749 u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5417 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,Z7008,Z2665,Z2665⟩,Z3560⟩,⟨⟨Z669,(R (R Z4943 u86 86) u102 102),Z669,Z669⟩,⟨Z1911,Z5996,Z1911,Z1911⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z7331,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4124 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1032,(R Z5148 u102 102),Z1032,Z1032⟩,⟨Z2241,(R Z6584 u108 108),Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R (R Z7647 u92 92) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z261,Z4398,Z261,Z261⟩,⟨Z1387,(R Z5298 u84 84),Z1387,Z1387⟩,⟨(R u113 Z2526 113),(R Z6874 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,(R Z7852 u54 54),Z3359,Z3359⟩⟩,⟨⟨Z512,(R (R Z4785 u72 72) u86 86),Z512,Z512⟩,⟨Z1773,Z5550,Z1773,Z1773⟩,⟨(R Z2696 u84 84),(R Z7036 u54 54),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3620⟩,⟨⟨(R u94 Z716 94),Z4976,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z6096 u54 54),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u113 Z2943 113),(R Z7388 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4191 u84 84) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R (R Z5194 u84 84) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2305,(R Z6676 u108 108),Z2305,Z2305⟩,⟨(R Z3200 u30 30),(R (R Z7679 u92 92) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4556 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1415 u32 32),(R Z5334 u86 86),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u49 Z2544 49),(R Z6930 u54 54),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3434⟩,⟨⟨Z569,(R (R Z4874 u72 72) u102 102),Z569,Z569⟩,⟨Z1821,(R Z5623 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z7106,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5024 u102 102),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),Z6244,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112)⟩,⟨Z2992,(R Z7431 u92 92),Z2992,Z2992⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4018 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 (R Z889 u17 17) 18),(R (R Z5064 u84 84) u102 102),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u106 Z2170 106),Z6412,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3050 127),(R (R Z7573 u92 92) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z176,(R Z4262 u86 86),Z176,Z176⟩,⟨Z1282,(R Z5229 u84 84),Z1282,Z1282⟩,⟨Z2358,Z6738,Z2358,Z2358⟩,⟨(R u63 Z3245 63),(R Z7759 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4708,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5387 u86 86) u102 102),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u113 Z2624 113),Z6992,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3506⟩,⟨⟨(R u15 Z622 15),(R (R Z4928 u84 84) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z1863 104),Z5856,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2841 127),(R (R Z7165 u54 54) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4076,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z974 18),(R Z5085 u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2197,(R (R Z6488 u54 54) u92 92),Z2197,Z2197⟩,⟨Z3091,(R Z7621 u54 54),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z225 65),(R Z4334 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1320 94),(R Z5271 u84 84),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z6819 u92 92),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3318,(R Z7813 u54 54),Z3318,Z3318⟩⟩,⟨⟨Z486,(R Z4754 u72 72),Z486,Z486⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨Z2669,Z7023,Z2669,Z2669⟩,Z3577⟩,⟨⟨Z693,(R Z4949 u86 86),Z693,Z693⟩,⟨(R Z1919 u102 102),Z6016,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7337 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u17 17),(R Z5160 u102 102),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2250,Z6600,Z2250,Z2250⟩,⟨(R u127 Z3152 127),(R Z7652 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z269,(R Z4436 u102 102),Z269,Z269⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5304 u84 84),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2530 113),(R Z6881 u54 54),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3393⟩,⟨⟨(R u15 Z531 15),(R (R Z4796 u72 72) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1789,(R Z5557 u102 102),Z1789,Z1789⟩,⟨Z2700,Z7069,Z2700,Z2700⟩,Z3637⟩,⟨⟨(R u15 Z727 15),Z4985,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6120,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u113 Z2953 113),(R Z7395 u54 54),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4200 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2318 u47 47),Z6692,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3209,(R (R Z7683 u54 54) u92 92),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z341 79),(R Z4592 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1468 u30 30),(R Z5339 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6961,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3454⟩,⟨⟨Z581,(R Z4905 u86 86),Z581,Z581⟩,⟨Z1828,(R Z5755 u102 102),Z1828,Z1828⟩,⟨Z2790,(R Z7115 u92 92),Z2790,Z2790⟩,Z3672⟩,⟨⟨(R u15 Z763 15),Z5030,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,Z6272,Z2095,Z2095⟩,⟨Z3002,Z7447,Z3002,Z3002⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4046 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z5070 u84 84),Z926,Z926⟩,⟨(R u106 Z2180 106),Z6436,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3061 127),(R Z7577 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4290 u86 86),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1287,(R Z5237 u84 84),Z1287,Z1287⟩,⟨Z2368,(R Z6774 u108 108),Z2368,Z2368⟩,⟨(R u127 Z3255 127),(R Z7766 u54 54),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4734 u72 72) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5395 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),Z6997,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3525⟩,⟨⟨(R u79 Z645 79),(R Z4934 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1874,Z5882,Z1874,Z1874⟩,⟨(R u127 Z2850 127),(R Z7172 u54 54),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4092,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z984 18),(R Z5106 u102 102),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2214 u47 47),Z6548,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3099,(R Z7626 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z233 65),Z4362,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5276 u84 84),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u49 Z2509 49),(R Z6825 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7843 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z496,(R (R Z4770 u72 72) u84 84),Z496,Z496⟩,⟨Z1735,Z5518,Z1735,Z1735⟩,⟨Z2673,(R Z7028 u108 108),Z2673,Z2673⟩,Z3587⟩,⟨⟨(R Z697 u30 30),(R Z4957 u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1929,Z6040,Z1929,Z1929⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7341 u54 54) u92 92),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),Z5170,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 Z2260 48),Z6620,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u127 Z3163 127),(R Z7661 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4478 u102 102),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1398,(R Z5311 u84 84),Z1398,Z1398⟩,⟨(R u113 Z2534 113),Z6891,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3399⟩,⟨⟨(R u79 Z545 79),(R Z4816 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1800,Z5572,Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R Z7080 u54 54),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩,⟨⟨(R u15 Z735 15),(R Z4993 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z2007 104),Z6140,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,Z7417,Z2965,Z2965⟩,Z3854⟩⟩,⟨⟨⟨Z147,(R Z4216 u84 84),Z147,Z147⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5205 u84 84) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2330,Z6708,Z2330,Z2330⟩,⟨Z3220,(R (R Z7687 u54 54) u92 92),Z3220,Z3220⟩⟩,⟨⟨(R Z349 u72 72),(R Z4616 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u94 Z1478 94),(R Z5353 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2572 113),Z6967,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3460⟩,⟨⟨Z587,(R Z4912 u102 102),Z587,Z587⟩,⟨Z1838,Z5777,Z1838,Z1838⟩,⟨(R (R Z2803 u86 86) u102 102),Z7131,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3684⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5045,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2105 u42 42),Z6292,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3006,Z7460,Z3006,Z3006⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4056 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R Z5074 u86 86),Z962,Z962⟩,⟨(R (R u106 Z2184 106) u108 108),Z6448,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3071,(R Z7592 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z194,(R Z4306 u86 86),Z194,Z194⟩,⟨(R u18 Z1296 18),(R Z5244 u84 84),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2393 106),(R Z6788 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7788 u108 108),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4741 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5410 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,(R Z7004 u108 108),Z2652,Z2652⟩,Z3540⟩,⟨⟨(R u79 Z657 79),(R Z4938 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z7320 u92 92),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5113,Z1023,Z1023⟩,⟨(R Z2236 u108 108),(R Z6564 u54 54),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),(R Z7632 u54 54),(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z244,Z4374,Z244,Z244⟩,⟨Z1366,(R (R Z5282 u84 84) u102 102),Z1366,Z1366⟩,⟨(R u49 Z2518 49),(R Z6843 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R Z7847 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4778 u72 72) u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u106 Z1753 106),Z5531,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2687,(R Z7032 u54 54),Z2687,Z2687⟩,Z3594⟩,⟨⟨(R u94 Z705 94),(R Z4970 u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1945 u40 40) u54 54),Z6080,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u49 Z2929 49),(R Z7365 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4170,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1082 18),Z5185,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2295,Z6660,Z2295,Z2295⟩,⟨Z3175,(R (R Z7673 u92 92) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z302 15),Z4494,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1408,(R Z5325 u86 86),Z1408,Z1408⟩,⟨(R u113 Z2538 113),(R Z6899 u54 54),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3418⟩,⟨⟨(R u79 Z556 79),(R Z4823 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1815,Z5584,Z1815,Z1815⟩,⟨(R u113 Z2733 113),Z7101,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3651⟩,⟨⟨(R u79 Z750 79),Z5019,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2062 104),Z6160,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2988 u42 42),(R Z7426 u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3863⟩⟩,⟨⟨⟨Z159,(R Z4232 u84 84),Z159,Z159⟩,⟨Z1238,(R (R Z5213 u84 84) u102 102),Z1238,Z1238⟩,⟨Z2343,(R Z6719 u92 92),Z2343,Z2343⟩,⟨(R Z3224 u128 128),Z7738,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4646,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u94 Z1482 94),(R (R Z5373 u86 86) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2594,(R Z6973 u92 92),Z2594,Z2594⟩,Z3488⟩,⟨⟨Z593,Z4919,Z593,Z593⟩,⟨Z1847,(R Z5795 u102 102),Z1847,Z1847⟩,⟨(R u63 Z2808 63),Z7136,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩,⟨⟨(R u18 Z877 18),Z5050,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u106 Z2112 106),Z6316,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3013,(R Z7482 u108 108),Z3013,Z3013⟩,(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z5059 u84 84),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u106 Z2167 106),Z6340,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3037 63),(R Z7569 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z165,(R Z4258 u86 86),Z165,Z165⟩,⟨(R Z1260 u17 17),(R Z5225 u84 84),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u48 Z2350 48),(R Z6729 u54 54),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3238 63),Z7756,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5382 u86 86) u102 102),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2621 113),(R Z6979 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),(R Z4924 u84 84),(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨(R u104 Z1856 104),Z5826,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2834 127),(R Z7147 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4066,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5080 u86 86),Z969,Z969⟩,⟨Z2189,(R (R Z6473 u92 92) u108 108),Z2189,Z2189⟩,⟨Z3086,Z7599,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z207 1),Z4316,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1304,(R Z5255 u84 84),Z1304,Z1304⟩,⟨(R u48 Z2466 48),(R Z6813 u108 108),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7807,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4750 u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5422 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,(R Z7011 u108 108),Z2666,Z2666⟩,Z3566⟩,⟨⟨Z671,(R Z4944 u86 86),Z671,Z671⟩,⟨Z1912,Z6000,Z1912,Z1912⟩,⟨(R u104 Z2888 104),(R Z7333 u92 92),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4126 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u17 17),Z5155,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u48 Z2247 48),Z6588,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3136 63),(R Z7648 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z262,Z4400,Z262,Z262⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5300 u84 84),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2527 113),(R Z6875 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3375⟩,⟨⟨(R u15 Z518 15),(R (R Z4789 u72 72) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1774,(R Z5553 u102 102),Z1774,Z1774⟩,⟨(R Z2697 u84 84),Z7055,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3632⟩,⟨⟨(R u94 Z717 94),Z4978,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1977,Z6100,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z7389 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4194 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R (R Z5195 u84 84) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2312,(R Z6680 u108 108),Z2312,Z2312⟩,⟨(R (R Z3201 u30 30) u54 54),(R (R (R Z7680 u54 54) u92 92) u108 108),(R (R Z3201 u30 30) u54 54),(R (R Z3201 u30 30) u54 54)⟩⟩,⟨⟨(R u15 Z318 15),Z4582,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1416 u32 32),(R Z5335 u86 86),(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6931,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3437⟩,⟨⟨Z574,(R Z4889 u72 72),Z574,Z574⟩,⟨Z1822,Z5641,Z1822,Z1822⟩,⟨(R u113 Z2745 113),(R Z7108 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3666⟩,⟨⟨(R u15 Z759 15),(R Z5026 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u112 112),(R Z6248 u92 92),(R (R u104 (R Z2081 u72 72) 104) u112 112),(R (R u104 (R Z2081 u72 72) 104) u112 112)⟩,⟨(R u106 Z2994 106),(R (R Z7432 u54 54) u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4026 u72 72),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨(R u106 Z2171 106),Z6416,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3051 127),(R Z7574 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z182,(R Z4266 u86 86),Z182,Z182⟩,⟨Z1283,(R Z5230 u84 84),Z1283,Z1283⟩,⟨(R u48 Z2362 48),(R Z6743 u108 108),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7760 u108 108),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4728,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5388 u86 86) u102 102),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2632 113),Z6993,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨(R u15 Z630 15),(R Z4929 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1868 u108 108),Z5860,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2846 127),(R Z7166 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,⟨Z978,(R Z5086 u86 86),Z978,Z978⟩,⟨Z2198,(R Z6492 u92 92),Z2198,Z2198⟩,⟨Z3092,Z7622,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z226 65),(R Z4336 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1321 94),(R Z5272 u84 84),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6820 u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3320,(R Z7815 u54 54),Z3320,Z3320⟩⟩,⟨⟨Z488,(R (R Z4759 u72 72) u102 102),Z488,Z488⟩,⟨Z1725,Z5511,Z1725,Z1725⟩,⟨Z2670,(R Z7025 u54 54),Z2670,Z2670⟩,Z3578⟩,⟨⟨(R Z694 u30 30),(R Z4950 u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1920 u102 102),Z6020,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2897 104),(R (R Z7338 u92 92) u108 108),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1063,(R Z5162 u102 102),Z1063,Z1063⟩,⟨Z2251,Z6608,Z2251,Z2251⟩,⟨(R u127 Z3153 127),(R (R Z7655 u92 92) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z272,Z4448,Z272,Z272⟩,⟨(R Z1393 u95 95),(R Z5305 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2531 113),(R Z6883 u54 54),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3394⟩,⟨⟨(R u79 Z539 79),(R (R Z4797 u72 72) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1796,(R Z5558 u102 102),Z1796,Z1796⟩,⟨(R u49 Z2713 49),(R Z7070 u92 92),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3639⟩,⟨⟨(R u15 Z728 15),Z4988,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6124 u92 92),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),Z7396,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4206 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),(R (R Z5200 u84 84) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2319 u47 47),(R Z6696 u54 54),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u94 Z3210 94),(R Z7684 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4600 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1469 u30 30),(R (R Z5343 u86 86) u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2568 113),Z6962,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3455⟩,⟨⟨Z584,Z4906,Z584,Z584⟩,⟨Z1832,(R Z5759 u102 102),Z1832,Z1832⟩,⟨(R Z2800 u102 102),(R (R Z7116 u54 54) u92 92),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3675⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5034,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2096,(R Z6276 u108 108),Z2096,Z2096⟩,⟨(R u106 Z3003 106),Z7450,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4048 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u17 17),(R Z5071 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u106 Z2181 106),Z6440,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3062 127),Z7588,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4292 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1288,(R (R Z5238 u84 84) u102 102),Z1288,Z1288⟩,⟨(R u106 Z2380 106),Z6776,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3257 127),(R Z7768 u54 54),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4735 u72 72) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5405 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),Z6998,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3531⟩,⟨⟨(R u79 Z646 79),(R Z4935 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1879,Z5914,Z1879,Z1879⟩,⟨(R u127 Z2852 127),(R Z7295 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4098,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z985 18),Z5109,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2215 u47 47),(R Z6552 u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7629,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z4364,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R (R Z5277 u84 84) u102 102),Z1341,Z1341⟩,⟨(R u49 Z2511 49),(R Z6826 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R (R Z7844 u54 54) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4771 u72 72) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1736 u42 42),(R Z5523 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,(R (R Z7029 u54 54) u108 108),Z2678,Z2678⟩,Z3589⟩,⟨⟨Z702,Z4964,Z702,Z702⟩,⟨Z1931,(R Z6056 u92 92),Z1931,Z1931⟩,⟨Z2912,(R Z7342 u92 92),Z2912,Z2912⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4154 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1071 u86 86),Z5178,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 Z2261 48),(R Z6624 u54 54),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3164 127),(R (R Z7662 u92 92) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4480 u102 102),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1402,(R Z5312 u84 84),Z1402,Z1402⟩,⟨(R u113 Z2535 113),Z6892,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3412⟩,⟨⟨(R u79 Z550 79),(R (R Z4817 u72 72) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1812,Z5574,Z1812,Z1812⟩,⟨(R u113 Z2727 113),(R Z7095 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3645⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4999,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 Z2009 104),Z6148,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2976,Z7422,Z2976,Z2976⟩,Z3858⟩⟩,⟨⟨⟨Z152,(R (R Z4220 u84 84) u102 102),Z152,Z152⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R (R Z5206 u84 84) u86 86),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨Z2339,(R Z6712 u54 54),Z2339,Z2339⟩,⟨(R u94 Z3221 94),Z7733,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z354,(R Z4618 u102 102),Z354,Z354⟩,⟨(R u94 Z1479 94),(R (R Z5354 u86 86) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2573 113),(R Z6969 u54 54),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3464⟩,⟨⟨Z588,Z4915,Z588,Z588⟩,⟨(R Z1840 u40 40),Z5781,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7132 u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5046,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2107 u42 42),Z6300,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3007 106),(R Z7477 u54 54),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z5075 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6456 u92 92),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3079,Z7594,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z199 1),(R Z4308 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u18 Z1297 18),(R Z5245 u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6791 u54 54),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),(R (R Z7789 u54 54) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z459,(R (R Z4742 u72 72) u102 102),Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5411 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z7005,Z2658,Z2658⟩,Z3542⟩,⟨⟨(R u79 Z658 79),(R Z4939 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1894,Z5980,Z1894,Z1894⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z7326,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,Z3759⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4116,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1025,Z5114,Z1025,Z1025⟩,⟨(R Z2237 u108 108),Z6568,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),(R Z7643 u92 92),(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z247,Z4384,Z247,Z247⟩,⟨Z1367,(R (R Z5283 u84 84) u102 102),Z1367,Z1367⟩,⟨(R u49 Z2521 49),(R Z6846 u54 54),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3352,(R (R Z7848 u54 54) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4781 u72 72) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1761 u102 102),Z5545,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2690,Z7033,Z2690,Z2690⟩,Z3595⟩,⟨⟨(R u94 Z707 94),Z4971,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1946 u40 40),(R Z6084 u108 108),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2930 49),Z7367,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4184,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z5186,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2300,Z6664,Z2300,Z2300⟩,⟨Z3177,(R Z7675 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z305 15),Z4508,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1409,(R Z5327 u86 86),Z1409,Z1409⟩,⟨(R u113 Z2540 113),(R Z6920 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3420⟩,⟨⟨(R u79 Z557 79),(R Z4824 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1817,Z5585,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z7102 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3654⟩,⟨⟨(R u79 Z751 79),Z5020,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6164 u54 54),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R Z2989 u42 42),(R Z7428 u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3866⟩⟩,⟨⟨⟨Z160,(R Z4244 u84 84),Z160,Z160⟩,⟨Z1239,(R Z5220 u84 84),Z1239,Z1239⟩,⟨Z2344,Z6721,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z7739 u54 54),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4648,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1483 94),(R Z5376 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2597 49),(R Z6974 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3489⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4920,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1848,(R Z5802 u102 102),Z1848,Z1848⟩,⟨(R u63 Z2811 63),Z7137,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3704⟩,⟨⟨(R u18 Z878 18),Z5055,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨(R u106 Z2113 106),Z6320,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3018,(R Z7484 u54 54),Z3018,Z3018⟩,(R (R Z3986 u72 72) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4002 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z5060 u84 84),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R u106 Z2168 106),(R Z6344 u54 54),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3045 127),(R Z7570 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z166,(R Z4259 u86 86),Z166,Z166⟩,⟨Z1262,(R (R Z5226 u84 84) u102 102),Z1262,Z1262⟩,⟨(R u48 Z2351 48),Z6732,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3240 63),(R Z7757 u54 54),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4704,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1536 94),(R (R Z5384 u86 86) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2622 113),(R (R Z6980 u54 54) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3500⟩,⟨⟨Z618,(R Z4925 u84 84),Z618,Z618⟩,⟨(R u104 Z1857 104),Z5854,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2837 127),(R Z7150 u54 54),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z972 18),(R Z5082 u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2191,(R (R Z6476 u92 92) u108 108),Z2191,Z2191⟩,⟨Z3087,Z7604,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z213 1),Z4318,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1308 18),(R Z5256 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R u48 Z2467 48),(R Z6816 u54 54),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7808 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4751 u72 72) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5429,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2667,Z7012,Z2667,Z2667⟩,Z3572⟩,⟨⟨Z689,(R Z4946 u86 86),Z689,Z689⟩,⟨Z1917,Z6008,Z1917,Z1917⟩,⟨(R u88 Z2889 88),(R Z7334 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4128 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u17 17),(R Z5157 u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u48 Z2248 48),Z6592,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3140 63),(R Z7649 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z263,Z4404,Z263,Z263⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5301 u84 84),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2528 113),(R (R Z6876 u54 54) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3380⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1786,(R Z5554 u102 102),Z1786,Z1786⟩,⟨(R Z2698 u84 84),(R Z7056 u92 92),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3633⟩,⟨⟨(R Z719 u80 80),Z4981,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1989,Z6108,Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R (R Z7390 u54 54) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4198 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R (R Z5196 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2313,(R (R Z6684 u54 54) u108 108),Z2313,Z2313⟩,⟨(R (R Z3203 u30 30) u54 54),(R (R Z7681 u92 92) u108 108),(R (R Z3203 u30 30) u54 54),(R (R Z3203 u30 30) u54 54)⟩⟩,⟨⟨(R u15 Z320 15),Z4588,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1417 u32 32),(R Z5337 u86 86),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u49 Z2549 49),(R Z6934 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3451⟩,⟨⟨Z579,(R Z4892 u72 72),Z579,Z579⟩,⟨Z1826,Z5645,Z1826,Z1826⟩,⟨Z2750,(R Z7110 u92 92),Z2750,Z2750⟩,Z3670⟩,⟨⟨(R u15 Z760 15),(R Z5027 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),Z6256,(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112)⟩,⟨Z2995,(R Z7433 u92 92),Z2995,Z2995⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4028 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R Z5067 u84 84),Z922,Z922⟩,⟨(R u106 Z2172 106),Z6420,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3056 127),(R Z7575 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4278 u86 86) u102 102),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1285,(R Z5232 u84 84),Z1285,Z1285⟩,⟨(R u48 Z2363 48),(R Z6746 u54 54),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3253 127),(R (R Z7761 u54 54) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4732,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1545 94),(R (R Z5389 u86 86) u102 102),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2633 113),Z6995,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3521⟩,⟨⟨(R u15 Z633 15),(R Z4931 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z7170 u54 54),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4086 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,(R Z5087 u86 86),Z979,Z979⟩,⟨Z2204,Z6536,Z2204,Z2204⟩,⟨Z3094,(R Z7623 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z227 65),Z4346,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,(R Z5274 u84 84),Z1324,Z1324⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6821 u92 92),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3322,(R Z7817 u54 54),Z3322,Z3322⟩⟩,⟨⟨(R u106 Z489 106),(R Z4766 u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1733 u42 42),(R Z5512 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2671,Z7026,Z2671,Z2671⟩,Z3581⟩,⟨⟨(R Z695 u30 30),(R Z4951 u86 86),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1922 u102 102),(R Z6024 u54 54),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2898 88),(R Z7339 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3773⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,⟨Z1065,(R Z5163 u102 102),Z1065,Z1065⟩,⟨Z2252,(R Z6612 u108 108),Z2252,Z2252⟩,⟨(R u127 Z3154 127),(R Z7657 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4464,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1396,(R Z5306 u84 84),Z1396,Z1396⟩,⟨(R u113 Z2532 113),Z6888,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3395⟩,⟨⟨(R u79 Z543 79),(R Z4813 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1797,Z5560,Z1797,Z1797⟩,⟨(R u49 Z2717 49),Z7073,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3641⟩,⟨⟨(R u15 Z731 15),Z4989,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6132,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2956 113),(R Z7397 u54 54),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩⟩,⟨⟨⟨Z141,(R Z4214 u84 84),Z141,Z141⟩,⟨Z1167,(R (R Z5202 u84 84) u86 86),Z1167,Z1167⟩,⟨Z2326,Z6700,Z2326,Z2326⟩,⟨(R u94 Z3212 94),(R (R Z7685 u54 54) u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4604 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1470 u30 30),(R Z5349 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2569 113),Z6963,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3456⟩,⟨⟨Z585,Z4907,Z585,Z585⟩,⟨Z1833,Z5766,Z1833,Z1833⟩,⟨(R Z2801 u86 86),(R Z7117 u92 92),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3680⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5035,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2102,Z6280,Z2102,Z2102⟩,⟨Z3004,(R Z7451 u54 54),Z3004,Z3004⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u17 17),(R Z5072 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u106 Z2182 106),(R Z6444 u54 54),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),Z7589,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4294 u86 86),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R u18 Z1290 18),(R Z5239 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2381 106),(R Z6777 u54 54),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3258 127),(R Z7774 u54 54),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4737 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5406 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2645,(R Z6999 u54 54),Z2645,Z2645⟩,Z3536⟩,⟨⟨(R u79 Z648 79),(R Z4936 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1880,Z5942,Z1880,Z1880⟩,⟨Z2855,Z7304,Z2855,Z2855⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z986 18),Z5110,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2229,Z6556,Z2229,Z2229⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7630 u54 54),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z238 65),Z4366,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R (R Z5279 u84 84) u102 102),Z1343,Z1343⟩,⟨(R u49 Z2514 49),(R (R Z6827 u54 54) u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R Z7845 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z499,(R (R Z4774 u72 72) u84 84),Z499,Z499⟩,⟨(R Z1737 u42 42),Z5529,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2681,(R Z7030 u108 108),Z2681,Z2681⟩,Z3591⟩,⟨⟨(R u94 Z703 94),Z4966,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1933,Z6064,Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z7353,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4156 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1072 u86 86),Z5181,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2262,Z6628,Z2262,Z2262⟩,⟨(R u127 Z3165 127),(R Z7663 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4482,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1403,(R Z5313 u86 86),Z1403,Z1403⟩,⟨(R u113 Z2536 113),Z6895,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3413⟩,⟨⟨(R u79 Z551 79),(R Z4820 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1813,Z5576,Z1813,Z1813⟩,⟨(R u113 Z2731 113),Z7097,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3647⟩,⟨⟨(R u79 Z747 79),Z5015,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),(R Z6152 u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2978,(R Z7424 u92 92),Z2978,Z2978⟩,Z3860⟩⟩,⟨⟨⟨Z154,(R Z4222 u84 84),Z154,Z154⟩,⟨Z1235,(R (R Z5207 u84 84) u86 86),Z1235,Z1235⟩,⟨Z2341,Z6713,Z2341,Z2341⟩,⟨(R u94 Z3222 94),Z7735,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z364,(R Z4620 u102 102),Z364,Z364⟩,⟨(R u94 Z1480 94),(R Z5360 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2575 113),Z6970,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3465⟩,⟨⟨Z590,Z4916,Z590,Z590⟩,⟨(R Z1843 u40 40),(R Z5790 u102 102),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7134,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3688⟩,⟨⟨(R u18 Z875 18),Z5048,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨(R Z2108 u42 42),(R Z6304 u92 92),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3008 106),Z7478,(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4060 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R Z5076 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6460 u92 92),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3080,(R Z7595 u54 54),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z200 1),(R Z4310 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1298,(R Z5246 u84 84),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6806 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7794 u54 54),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z471,(R Z4746 u72 72),Z471,Z471⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5415 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2660,Z7006,Z2660,Z2660⟩,Z3543⟩,⟨⟨(R u79 Z659 79),(R Z4940 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,(R Z5984 u92 92),Z1896,Z1896⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z7329,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1026,(R Z5118 u102 102),Z1026,Z1026⟩,⟨(R Z2238 u108 108),Z6572,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,(R Z7644 u92 92),Z3124,Z3124⟩⟩,⟨⟨Z251,(R Z4388 u102 102),Z251,Z251⟩,⟨Z1381,(R (R Z5284 u84 84) u102 102),Z1381,Z1381⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6851 u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3355,(R Z7849 u54 54),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4782 u72 72) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1765,Z5546,Z1765,Z1765⟩,⟨Z2694,(R Z7034 u54 54),Z2694,Z2694⟩,Z3596⟩,⟨⟨(R u94 Z714 94),Z4973,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1947 u40 40) u54 54),Z6088,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u49 Z2932 49),(R Z7368 u54 54),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4186,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,Z5190,Z1129,Z1129⟩,⟨Z2303,(R Z6668 u54 54),Z2303,Z2303⟩,⟨(R Z3198 u54 54),(R (R Z7676 u54 54) u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z308 15),Z4510,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1410,(R Z5330 u86 86),Z1410,Z1410⟩,⟨Z2541,(R Z6927 u108 108),Z2541,Z2541⟩,Z3432⟩,⟨⟨Z562,(R Z4825 u72 72),Z562,Z562⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u113 Z2739 113),Z7104,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩,⟨⟨(R u79 Z753 79),(R Z5021 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),Z6168,(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u102 102) 104) u112 112)⟩,⟨(R Z2990 u42 42),(R (R Z7429 u92 92) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3868⟩⟩,⟨⟨⟨Z161,(R Z4248 u84 84),Z161,Z161⟩,⟨Z1247,(R Z5221 u84 84),Z1247,Z1247⟩,⟨Z2345,(R Z6726 u108 108),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z7740,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4676,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1499 u95 95),(R Z5379 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2598 49),(R Z6976 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4921 u84 84) u86 86),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u104 Z1850 104),(R Z5805 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2814 63),(R Z7140 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3706⟩,⟨⟨(R u18 Z881 18),Z5056,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u106 Z2115 106),Z6328,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3019 63),(R Z7486 u54 54),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3990 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4016 u72 72) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5063 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u106 Z2169 106),(R Z6404 u92 92),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3049 127),(R Z7572 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z167,(R Z4260 u86 86),Z167,Z167⟩,⟨Z1280,(R Z5227 u84 84),Z1280,Z1280⟩,⟨(R u48 Z2352 48),(R Z6736 u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3241 63),Z7758,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4706,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R (R Z5385 u86 86) u102 102),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u113 Z2623 113),(R Z6981 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3505⟩,⟨⟨(R u15 Z621 15),(R Z4927 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1860,Z5855,Z1860,Z1860⟩,⟨(R u127 Z2840 127),(R Z7164 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z973 18),(R Z5083 u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2193,(R Z6484 u92 92),Z2193,Z2193⟩,⟨Z3088,Z7611,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z221 65),Z4322,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1311 u30 30),(R (R Z5268 u84 84) u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6817,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3317,(R (R Z7810 u54 54) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4752 u72 72) u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5486,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2668,(R Z7014 u54 54),Z2668,Z2668⟩,Z3575⟩,⟨⟨(R Z692 u30 30),(R Z4947 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1918 u102 102),(R Z6012 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2892 88),(R Z7335 u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4130,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1048 u17 17),(R Z5159 u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u48 Z2249 48),(R Z6596 u54 54),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3151 127),(R (R Z7650 u54 54) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z267,Z4420,Z267,Z267⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5302 u84 84),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2529 113),(R Z6877 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3392⟩,⟨⟨(R u15 Z530 15),(R (R Z4793 u72 72) u86 86),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1788,(R Z5556 u102 102),Z1788,Z1788⟩,⟨(R Z2699 u84 84),Z7065,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3635⟩,⟨⟨(R u15 Z726 15),(R Z4982 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1990,Z6112,Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z7392,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4199 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),(R (R Z5198 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2317 u47 47),(R Z6688 u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3208,(R Z7682 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z340 79),(R Z4590 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,(R Z5338 u86 86),Z1447,Z1447⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6959 u92 92),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3452⟩,⟨⟨Z580,(R Z4904 u84 84),Z580,Z580⟩,⟨Z1827,Z5696,Z1827,Z1827⟩,⟨Z2781,(R (R Z7113 u92 92) u108 108),Z2781,Z2781⟩,Z3671⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5028 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨(R u106 Z2997 106),Z7444,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4030 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z925,(R Z5068 u84 84),Z925,Z925⟩,⟨(R u106 Z2179 106),(R Z6432 u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3057 127),(R (R Z7576 u54 54) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4280 u86 86) u102 102),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1286,(R Z5234 u84 84),Z1286,Z1286⟩,⟨(R u48 Z2364 48),(R Z6767 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3254 127),(R Z7764 u54 54),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4733 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5394 u86 86),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2634 113),(R Z6996 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3524⟩,⟨⟨(R u15 Z634 15),(R Z4932 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1873,Z5872,Z1873,Z1873⟩,⟨(R u127 Z2849 127),Z7171,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4088 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,(R Z5093 u102 102),Z980,Z980⟩,⟨(R Z2212 u47 47),Z6540,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3096,(R (R Z7625 u54 54) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z232 65),Z4348,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 Z1333 94),(R Z5275 u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z6824 u92 92) u108 108),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3323,(R (R Z7835 u54 54) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4768 u72 72) u84 84) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1734 u42 42),Z5515,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2672,(R Z7027 u108 108),Z2672,Z2672⟩,Z3582⟩,⟨⟨(R Z696 u30 30),Z4952,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1923,Z6028,Z1923,Z1923⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7340 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,(R Z5164 u102 102),Z1069,Z1069⟩,⟨(R u48 Z2259 48),Z6616,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u127 Z3162 127),(R (R Z7658 u54 54) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4468,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1397,(R Z5310 u84 84),Z1397,Z1397⟩,⟨(R u113 Z2533 113),(R Z6889 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3397⟩,⟨⟨(R u79 Z544 79),(R Z4814 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1799,Z5564,Z1799,Z1799⟩,⟨(R u49 Z2718 49),Z7076,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3642⟩,⟨⟨(R u15 Z732 15),Z4990,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2004 104),Z6136,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),(R Z7411 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩⟩,⟨⟨⟨Z146,(R Z4215 u84 84),Z146,Z146⟩,⟨(R Z1181 u95 95),(R (R Z5203 u84 84) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2329,(R Z6704 u54 54),Z2329,Z2329⟩,⟨(R u94 Z3213 94),(R Z7686 u92 92),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4612 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1471 u30 30),(R Z5350 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2570 113),Z6965,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3458⟩,⟨⟨Z586,Z4908,Z586,Z586⟩,⟨Z1834,Z5774,Z1834,Z1834⟩,⟨(R (R Z2802 u86 86) u102 102),Z7128,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5042,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2104 u42 42),(R Z6288 u54 54),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3005 106),(R Z7459 u54 54),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4054 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R Z5073 u86 86),Z961,Z961⟩,⟨(R (R u106 Z2183 106) u108 108),Z6445,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3068,Z7591,Z3068,Z3068⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4302 u86 86),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1291,(R Z5241 u84 84),Z1291,Z1291⟩,⟨Z2384,(R Z6781 u92 92),Z2384,Z2384⟩,⟨(R u127 Z3260 127),Z7775,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4738 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1659,(R Z5409 u86 86),Z1659,Z1659⟩,⟨Z2647,Z7003,Z2647,Z2647⟩,Z3538⟩,⟨⟨(R u79 Z656 79),(R Z4937 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨Z2859,(R Z7305 u54 54),Z2859,Z2859⟩,Z3756⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4104,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z990,Z5112,Z990,Z990⟩,⟨Z2235,Z6560,Z2235,Z2235⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z7631,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z4370,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,(R (R Z5280 u84 84) u102 102),Z1364,Z1364⟩,⟨(R u49 Z2515 49),(R Z6828 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R Z7846 u54 54) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4775 u72 72) u84 84) u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u106 Z1752 106),Z5530,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2684,Z7031,Z2684,Z2684⟩,Z3593⟩,⟨⟨Z704,Z4969,Z704,Z704⟩,⟨Z1942,Z6068,Z1942,Z1942⟩,⟨(R u49 Z2921 49),Z7359,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4168,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1074 u86 86),Z5182,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2266 u42 42),(R Z6656 u108 108),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3166 127),(R (R Z7665 u54 54) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z4492,(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1404,(R (R Z5318 u86 86) u102 102),Z1404,Z1404⟩,⟨(R u113 Z2537 113),(R Z6896 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3417⟩,⟨⟨(R u79 Z555 79),(R Z4821 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1814,Z5580,Z1814,Z1814⟩,⟨(R u113 Z2732 113),Z7098,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3649⟩,⟨⟨(R u79 Z748 79),Z5016,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z6156,Z2029,Z2029⟩,⟨(R Z2986 u42 42),(R Z7425 u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3861⟩⟩,⟨⟨⟨Z158,(R Z4230 u84 84),Z158,Z158⟩,⟨Z1236,(R Z5208 u84 84),Z1236,Z1236⟩,⟨Z2342,Z6715,Z2342,Z2342⟩,⟨(R u94 Z3223 94),(R Z7736 u108 108),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z375 u40 40),Z4644,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u94 Z1481 94),(R Z5361 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2593 u82 82),(R Z6972 u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3467⟩,⟨⟨Z591,Z4918,Z591,Z591⟩,⟨(R u104 Z1845 104),(R Z5791 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2806,(R Z7135 u54 54),Z2806,Z2806⟩,Z3697⟩,⟨⟨(R u18 Z876 18),Z5049,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R u106 Z2110 106),Z6312,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3010 106),(R (R Z7481 u54 54) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R Z5078 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u106 Z2187 106),(R Z6464 u92 92),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3082,Z7596,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z201 1),(R Z4312 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1302 18),(R (R Z5249 u84 84) u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6808,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7796 u54 54),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4748 u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5416 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R Z7007 u54 54),Z2664,Z2664⟩,Z3553⟩,⟨⟨(R u79 Z660 79),(R Z4942 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,Z5992,Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7330 u54 54),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3761⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4122 u84 84),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1031,(R Z5129 u102 102),Z1031,Z1031⟩,⟨(R Z2240 u108 108),Z6580,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7646 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z258,Z4392,Z258,Z258⟩,⟨Z1382,(R Z5290 u84 84),Z1382,Z1382⟩,⟨(R u113 Z2525 113),(R Z6861 u54 54),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,Z7850,Z3357,Z3357⟩⟩,⟨⟨Z506,(R (R Z4783 u72 72) u84 84),Z506,Z506⟩,⟨Z1770,Z5548,Z1770,Z1770⟩,⟨(R Z2695 u84 84),Z7035,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3613⟩,⟨⟨Z715,Z4974,Z715,Z715⟩,⟨(R (R Z1948 u40 40) u54 54),Z6092,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u113 Z2940 113),Z7385,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4190 u84 84) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R Z5193 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2304,Z6672,Z2304,Z2304⟩,⟨(R (R Z3199 u30 30) u54 54),(R (R Z7678 u92 92) u108 108),(R (R Z3199 u30 30) u54 54),(R (R Z3199 u30 30) u54 54)⟩⟩,⟨⟨(R u15 Z309 15),Z4512,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1414,(R (R Z5331 u86 86) u102 102),Z1414,Z1414⟩,⟨(R u49 Z2543 49),Z6929,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3433⟩,⟨⟨Z565,(R (R Z4870 u72 72) u102 102),Z565,Z565⟩,⟨Z1820,Z5611,Z1820,Z1820⟩,⟨(R u113 Z2743 113),(R Z7105 u54 54),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨(R u79 Z755 79),(R Z5023 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),Z6236,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R Z2991 u42 42),(R Z7430 u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3873⟩⟩,⟨⟨⟨Z163,(R Z4252 u84 84),Z163,Z163⟩,⟨Z1248,(R Z5222 u84 84),Z1248,Z1248⟩,⟨Z2347,Z6727,Z2347,Z2347⟩,⟨(R u63 Z3236 63),(R Z7743 u108 108),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4686,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1527 94) 96),(R Z5380 u86 86),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R u49 Z2608 49),(R (R Z6977 u92 92) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3495⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R Z4922 u84 84),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u104 Z1851 104),(R Z5809 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2815 63),Z7144,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩,⟨⟨(R u18 Z882 18),(R (R Z5057 u84 84) u86 86),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u106 Z2116 106),(R Z6332 u108 108),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3024 63),(R Z7488 u54 54),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3994 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29693 ok29693)
