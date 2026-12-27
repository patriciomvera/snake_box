import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s18764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265105207707556298792) (lf 57349) (lf 57349)) (node (lf 30239992635415) (lf 1004418178912763974) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 891810589734125618) (lf 794719) (lf 794719)) (lf 3424565)) (node (node (lf 1220629) (lf 1008919572671742004) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 765686709349597192) (lf 1564847) (lf 1564847)) (node (lf 108807751488355205487820840) (lf 909834882774548548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3449251)) (node (node (lf 1351843) (lf 1099000913752653832) (lf 1351843) (lf 1351843)) (node (lf 1810629) (lf 7748515297854340235284) (lf 1810629) (lf 1810629)) (lf 139104933028053) (lf 107214061076526)) (node (node (lf 59926403964965) (lf 909832139498405930) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 891802893421166628) (lf 64327672045589) (lf 64327672045589)) (lf 2105567) (lf 1135039060579942512))) (node (node (node (lf 4630683653) (lf 1135002771930857516) (lf 4630683653) (lf 4630683653)) (node (lf 8120639543) (lf 122609505861712) (lf 8120639543) (lf 8120639543)) (node (lf 140752589668560) (lf 846777892263657528) (lf 140752589668560) (lf 140752589668560)) (lf 3195205)) (node (node (lf 12416376981) (lf 9298239990318203011150) (lf 12416376981) (lf 12416376981)) (node (lf 15369674949) (lf 8117414143935113560072) (lf 15369674949) (lf 15369674949)) (node (lf 7449731119) (lf 1098986069003436100) (lf 7449731119) (lf 7449731119)) (lf 3539327)) (node (node (lf 88859811084653856798556166) (lf 105013293449236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 81371109064724) (lf 7583965263) (lf 7583965263)) (lf 16577880279) (lf 113262784528436)) (node (node (lf 1071961176664260750) (lf 1004418177570586674) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653250196) (lf 1098968476817358884) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 8658067553) (lf 1080959575597105180))) (node (node (node (lf 1188972292462395396) (lf 1008908577555300396) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103916399583387) (lf 12818645080) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 1098979471933636664) (lf 1990851) (lf 1990851)) (lf 3424599)) (node (node (lf 14698373275) (lf 9298239994716249522262) (lf 14698373275) (lf 14698373275)) (node (lf 4765294601) (lf 909801897425715208) (lf 4765294601) (lf 4765294601)) (node (lf 7584194641) (lf 114356189331536) (lf 7584194641) (lf 7584194641)) (lf 92369915838504)) (node (node (lf 57727112241189) (lf 1004417077119418404) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020455122562727954) (lf 765702103586127908) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 140754200477880) (lf 954870335869190202)) (node (node (lf 92487031319405306755432466) (lf 122607895248952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8120901717) (lf 91266445148198) (lf 8120901717) (lf 8120901717)) (lf 3219847) (lf 1135026961187029020))) (node (node (node (lf 1712265) (lf 1117015860944044076) (lf 1712265) (lf 1712265)) (node (lf 4094074909) (lf 666607518621007880) (lf 4094074909) (lf 4094074909)) (node (lf 16443547813) (lf 936852083566051388) (lf 16443547813) (lf 16443547813)) (lf 3178857)) (node (node (lf 1269903) (lf 860278797419986952) (lf 1269903) (lf 1269903)) (node (lf 7047159817) (lf 738671708655091732) (lf 7047159817) (lf 7047159817)) (lf 16443662515) (lf 13086654508)) (node (node (lf 101716168319113) (lf 1004413778718703654) (lf 101716168319113) (lf 101716168319113)) (node (lf 64327403610195) (lf 7305757420083579682852) (lf 64327403610195) (lf 64327403610195)) (lf 68726792364093) (lf 1008923975214694486)) (node (node (lf 64325524299827) (lf 909834889686761540) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398294557) (lf 891806191956049962) (lf 51133398294557) (lf 51133398294557)) (lf 3227941) (lf 1080956277062205480)))) (node (node (node (node (lf 548869) (lf 8855446054063609479208) (lf 548869) (lf 548869)) (node (lf 11437512781245968597014) (lf 108864469794886) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843423) (lf 97863514914866) (lf 1843423) (lf 1843423)) (lf 3440955)) (node (node (lf 14228299922) (lf 1008926169741606964) (lf 14228299922) (lf 14228299922)) (node (lf 1441222253529727008) (lf 801715506368626696) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7181262891) (lf 936856481880997956) (lf 7181262891) (lf 7181262891)) (lf 3219847)) (node (node (lf 1351717) (lf 860285395295158292) (lf 1351717) (lf 1351717)) (node (lf 100949364644900102929465358) (lf 891794095985967124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135043461982863572) (lf 954870335063883822)) (node (node (lf 59927477723173) (lf 105014769844266) (lf 59927477723173) (lf 59927477723173)) (node (lf 134704470319301) (lf 909817291930681380) (lf 134704470319301) (lf 134704470319301)) (lf 2056415) (lf 1080956277062172700))) (node (node (node (lf 4765048839) (lf 116553870114860) (lf 4765048839) (lf 4765048839)) (node (lf 12416639145) (lf 114362027966544) (lf 12416639145) (lf 12416639145)) (node (lf 106994141370981130044981282) (lf 9002893914660080746552) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342661)) (node (node (lf 10067542152) (lf 9150566961834990714964) (lf 10067542152) (lf 10067542152)) (node (lf 6912925767) (lf 7305793433487435923464) (lf 6912925767) (lf 6912925767)) (node (lf 16175194287) (lf 936857580050448454) (lf 16175194287) (lf 16175194287)) (lf 13086654492)) (node (node (lf 127005338443943) (lf 860278799299035172) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948559) (lf 7674593222366639472676) (lf 16174948559) (lf 16174948559)) (lf 66528306077785) (lf 119859854393396)) (node (node (lf 7583686701) (lf 122607492726834) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038939215052822) (lf 6936804525309719674918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1056889) (lf 131948911951900))) (node (node (node (lf 2885804043) (lf 1080977167783411756) (lf 2885804043) (lf 2885804043)) (node (lf 9224227824150619963546) (lf 134155384815704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 7674728343549600366652) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 10478164982626875818004) (lf 9150666044325327929434) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7047159879) (lf 936823496532164616) (lf 7047159879) (lf 7047159879)) (node (lf 16175186128) (lf 115455700959314) (lf 16175186128) (lf 16175186128)) (lf 92369915904040)) (node (node (lf 57727112241161) (lf 122606553202724) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410819158163) (lf 7305712384087305895972) (lf 120410819158163) (lf 120410819158163)) (lf 8389615675) (lf 963883583041880142)) (node (node (lf 133603213598867) (lf 1099000916973879352) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 7231970447087142141994) (lf 121510733439179) (lf 121510733439179)) (lf 3211529) (lf 1117024657037197340))) (node (node (node (lf 5570207763) (lf 819750793317351470) (lf 5570207763) (lf 5570207763)) (node (lf 8389107741) (lf 6936714436824497684488) (lf 8389107741) (lf 8389107741)) (node (lf 7047274567) (lf 103361073053756) (lf 7047274567) (lf 7047274567)) (lf 3244397)) (node (node (lf 1564823) (lf 1004410478170505224) (lf 1564823) (lf 1564823)) (node (lf 58829979607051) (lf 7305712375291212873748) (lf 58829979607051) (lf 58829979607051)) (lf 2007157) (lf 117660831105068)) (node (node (lf 101166412513416) (lf 122606687289382) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995624981) (lf 8117414159328276348964) (lf 51132995624981) (lf 51132995624981)) (lf 141304224719037) (lf 1117010368419266646)) (node (node (lf 33538930286629) (lf 122608700555332) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057693) (lf 93465736839210) (lf 68725987057693) (lf 68725987057693)) (lf 3162407) (lf 8855220874082240544808)))) (node (node (node (node (lf 1335431) (lf 95661001654316) (lf 1335431) (lf 1335431)) (node (lf 7010591510958326464662) (lf 1099000917913403462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 990889781804892210) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 1237127) (lf 1117024657037197364) (lf 1237127) (lf 1237127)) (node (lf 614467) (lf 828737105206640648) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 990899676335767620) (lf 68727060930605) (lf 68727060930605)) (lf 3506557)) (node (node (lf 88255274378863047984037892) (lf 1004410478975811604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912858267791) (lf 945837291514511380) (lf 114912858267791) (lf 114912858267791)) (lf 8121147507) (lf 1008913530592428078)) (node (node (lf 3154436111) (lf 1004403883919212594) (lf 3154436111) (lf 3154436111)) (node (lf 121510330671253) (lf 945846087607533604) (lf 121510330671253) (lf 121510330671253)) (lf 2023615) (lf 100059182366748))) (node (node (node (lf 13355786375) (lf 136347495333932) (lf 13355786375) (lf 13355786375)) (node (lf 136351858475176) (lf 115461539430482) (lf 136351858475176) (lf 136351858475176)) (node (lf 1876163) (lf 936849884542795832) (lf 1876163) (lf 1876163)) (lf 3359055)) (node (node (lf 1269787) (lf 9298239993616737894484) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442498) (lf 882780300735184904) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911023) (lf 945864779305205830) (lf 16040911023) (lf 16040911023)) (lf 116561319460892)) (node (node (lf 100617059360903) (lf 860288694903832612) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079633) (lf 747687705345048612) (lf 16175079633) (lf 16175079633)) (lf 113643749955258445950812216) (lf 138551552344116)) (node (node (lf 368681) (lf 882810542673657912) (lf 368681) (lf 368681)) (node (lf 1108007568553853078) (lf 7231970444888118886438) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249050873) (lf 1008922871206674460))) (node (node (node (lf 1171591) (lf 1080980466318344236) (lf 1171591) (lf 1171591)) (node (lf 4094124077) (lf 12818677864) (lf 4094124077) (lf 4094124077)) (node (lf 7047258149) (lf 882808888305942588) (lf 7047258149) (lf 7047258149)) (lf 3440993)) (node (node (lf 10478164998020239958036) (lf 9298240000213807661152) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 7047094341) (lf 990866692060708872) (lf 7047094341) (lf 7047094341)) (node (lf 1990771) (lf 120953259130968) (lf 1990771) (lf 1990771)) (lf 954870334661230632)) (node (node (lf 57728185999397) (lf 860285396503117862) (lf 57728185999397) (lf 57728185999397)) (node (lf 8929206034056162730178) (lf 9002812838871671652388) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16846315707) (lf 1135020368882270286)) (node (node (lf 1089973376418857106) (lf 105015977639996) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 846770195682263082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229) (lf 92362466754600))) (node (node (node (lf 12013707411) (lf 8855256906177794457646) (lf 12013707411) (lf 12013707411)) (node (lf 95509714816837451367415836) (lf 8117306057544056471560) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911015) (lf 103361341620284) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 999903581216882830) (lf 1004417075240370184) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1053962173398212802) (lf 828743701202665492) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 68727329169461) (lf 131948911886371)) (node (node (lf 90068884532266470469812234) (lf 105014501408806) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51133264076869) (lf 7305793448880598712356) (lf 51133264076869) (lf 51133264076869)) (lf 1153060609606779068) (lf 1080983770423492698)) (node (node (lf 33538661720085) (lf 107764958199876) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853205) (lf 846774592386596914) (lf 14832853205) (lf 14832853205)) (lf 3195179) (lf 1134999473396023336)))) (node (node (node (node (lf 1409359877) (lf 963865983540641836) (lf 1409359877) (lf 1409359877)) (node (lf 1515577) (lf 122609103339594) (lf 1515577) (lf 1515577)) (node (lf 106390194929471083827036192) (lf 7674692312553558081592) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3506497)) (node (node (lf 14429642899) (lf 9150593966940080570422) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 7305757404690416893960) (lf 1663171) (lf 1663171)) (node (lf 13429788191944845590572) (lf 990899677409542212) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408255)) (node (node (lf 125355601207458) (lf 122605479329812) (lf 125355601207458) (lf 125355601207458)) (node (lf 8781650092566125265038) (lf 81371108933652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7986667575) (lf 1116999921649516590)) (node (node (lf 131403384971431) (lf 891817741525762098) (lf 131403384971431) (lf 131403384971431)) (node (lf 990909030104334484) (lf 1098968476817227812) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445859000902036996286) (lf 123151745122332))) (node (node (node (lf 13355901063) (lf 981884780365135916) (lf 13355901063) (lf 13355901063)) (node (lf 11585104750433446281242) (lf 122609640243282) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892547) (lf 101162049798200) (lf 1892547) (lf 1892547)) (lf 3162451)) (node (node (lf 6107144219) (lf 9150566962934502342742) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 891787498916200456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211049) (lf 1098987168514900038) (lf 7584211049) (lf 7584211049)) (lf 131952334995484)) (node (node (lf 8486322024707295297670) (lf 1004410480049553444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 7305676355290286866468) (lf 50033618231379) (lf 50033618231379)) (lf 140754200477940) (lf 1008913531129298998)) (node (node (lf 1466419) (lf 936853738202202168) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 9002857875967457067046) (lf 66526963769431) (lf 66526963769431)) (lf 17249018081) (lf 1117010363385823260))) (node (node (node (lf 13892968591) (lf 1117010363385823276) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860085) (lf 134153237332076) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 891816087560699964) (lf 7852564549) (lf 7852564549)) (lf 3539297)) (node (node (lf 221199) (lf 860268901815189512) (lf 221199) (lf 221199)) (node (lf 7046995977) (lf 1098953083654602760) (lf 7046995977) (lf 7046995977)) (node (lf 8255332403) (lf 134148204101736) (lf 8255332403) (lf 8255332403)) (lf 1080971124227833896)) (node (node (lf 7046766601) (lf 860290894061338662) (lf 7046766601) (lf 7046766601)) (node (lf 8929206034056095482002) (lf 828752498369429540) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 70926889492573) (lf 1080980471888609364)) (node (node (lf 31339638579221) (lf 122608163848252) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555817045) (lf 882798992432857130) (lf 53332555817045) (lf 53332555817045)) (lf 3522845) (lf 954855485616783400))) (node (node (node (lf 12013756563) (lf 9150666020136072118318) (lf 12013756563) (lf 12013756563)) (node (lf 16912982202) (lf 747672310840082440) (lf 16912982202) (lf 16912982202)) (node (lf 8121098345) (lf 891820484265033796) (lf 8121098345) (lf 8121098345)) (lf 3342709)) (node (node (lf 303139) (lf 105012488110088) (lf 303139) (lf 303139)) (node (lf 1810635) (lf 846758100785922068) (lf 1810635) (lf 1810635)) (lf 139104933028083) (lf 136350381572140)) (node (node (lf 1053944579064422562) (lf 860290894329774122) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972254741) (lf 882795694166409252) (lf 48933972254741) (lf 48933972254741)) (lf 14093889000144529899614) (lf 1117015863829921888)) (node (node (lf 93091568025198314593337364) (lf 909835989198389318) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103322218709) (lf 9002857882564526833714) (lf 139103322218709) (lf 139103322218709)) (lf 3326257) (lf 8855364989270316662824))))) (node (node (node (node (node (lf 90117) (lf 8855401018067335692328) (lf 90117) (lf 90117)) (node (lf 11437233557518980268054) (lf 108864469663814) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 778331) (lf 9002902918560800620594) (lf 778331) (lf 778331)) (lf 3359031)) (node (node (lf 46732801187861) (lf 1080977167783411764) (lf 46732801187861) (lf 46732801187861)) (node (lf 499769) (lf 765686710423339016) (lf 499769) (lf 499769)) (node (lf 1925227) (lf 909834883848290372) (lf 1925227) (lf 1925227)) (lf 3473785)) (node (node (lf 1368227) (lf 860277698713649172) (lf 1368227) (lf 1368227)) (node (lf 120960239354052) (lf 882786896731209748) (lf 120960239354052) (lf 120960239354052)) (lf 139104664461525) (lf 819750800632234030)) (node (node (lf 4094009381) (lf 105014769680426) (lf 4094009381) (lf 4094009381)) (node (lf 64327135043605) (lf 9002902910864219226148) (lf 64327135043605) (lf 64327135043605)) (lf 2105535) (lf 1135043458626453624))) (node (node (node (lf 4630814725) (lf 100059182432300) (lf 4630814725) (lf 4630814725)) (node (lf 3825639465) (lf 990906280049344592) (lf 3825639465) (lf 3825639465)) (node (lf 843877) (lf 9002857885863061717048) (lf 843877) (lf 843877)) (lf 3227973)) (node (node (lf 12416376969) (lf 8265105231896812109908) (lf 12416376969) (lf 12416376969)) (node (lf 125358554259650) (lf 846751503716155400) (lf 125358554259650) (lf 125358554259650)) (node (lf 16175194347) (lf 909835982286176326) (lf 16175194347) (lf 16175194347)) (lf 10939105308)) (node (node (lf 88859811120682653817520134) (lf 122605479493652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 1098959680724336660) (lf 62128917192783) (lf 62128917192783)) (lf 16577781975) (lf 116561319460916)) (node (node (lf 1071961176664227982) (lf 105015306551346) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 1098968476817391652) (lf 48934106587207) (lf 48934106587207)) (lf 1056893) (lf 102258474123292))) (node (node (node (lf 1122439) (lf 1080966172666970156) (lf 1122439) (lf 1122439)) (node (lf 102816351084699) (lf 14966128728) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 1098979471933669432) (lf 1990819) (lf 1990819)) (lf 3490135)) (node (node (lf 119859250946194) (lf 9298276023513268551766) (lf 119859250946194) (lf 119859250946194)) (node (lf 5973352519) (lf 909801898499457032) (lf 5973352519) (lf 5973352519)) (node (lf 7584161873) (lf 114356457898064) (lf 7584161873) (lf 7584161873)) (lf 92363473387560)) (node (node (lf 3825541159) (lf 105014367027236) (lf 3825541159) (lf 3825541159)) (node (lf 120410953392339) (lf 765702103854563364) (lf 120410953392339) (lf 120410953392339)) (lf 140754200461496) (lf 963877535123947578)) (node (node (lf 102816619585683) (lf 105015709335608) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967257) (lf 6936777505910978658346) (lf 8120967257) (lf 8120967257)) (lf 3252619) (lf 1080987063388209180))) (node (node (node (lf 13959807112) (lf 1117024657037197356) (lf 13959807112) (lf 13959807112)) (node (lf 8389107765) (lf 666607518889443336) (lf 8389107765) (lf 8389107765)) (node (lf 15369543845) (lf 936852083834486844) (lf 15369543845) (lf 15369543845)) (lf 3211625)) (node (node (lf 1564827) (lf 1004393985495842824) (lf 1564827) (lf 1564827)) (node (lf 12101532535098593280008) (lf 738671709728833556) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 16846315699) (lf 100066497314860)) (node (node (lf 828755251310133384) (lf 945860936248999974) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 48933972369429) (lf 7453331372673524531236) (lf 48933972369429) (lf 48933972369429)) (lf 114852675792889672658288700) (lf 1008923977362178134)) (node (node (lf 29140480991253) (lf 1004417079266902084) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605853) (lf 936842187961401386) (lf 68725718605853) (lf 68725718605853)) (lf 3260709) (lf 1116985074618040360)))) (node (node (node (node (lf 548875) (lf 9150593959243499175976) (lf 548875) (lf 548875)) (node (lf 101717107957927) (lf 122608834904134) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 97863783350322) (lf 1827035) (lf 1827035)) (lf 3506491)) (node (node (lf 1237015) (lf 1080983764853276724) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 801715507442368520) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 9002947964452679057476) (lf 16040943787) (lf 16040943787)) (lf 3391869)) (node (node (lf 29140078338053) (lf 860288693830090772) (lf 29140078338053) (lf 29140078338053)) (node (lf 100949364644900102929432590) (lf 891794097059708948) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1117027414004498644) (lf 963877534318641198)) (node (node (lf 1433647) (lf 122606955888682) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 936838888352776228) (lf 117112149942421) (lf 117112149942421)) (lf 2056383) (lf 1116985074618007580))) (node (node (node (lf 9597689991) (lf 117653515960364) (lf 9597689991) (lf 9597689991)) (node (lf 136901614297257) (lf 122609506025552) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892581) (lf 891813887195267128) (lf 1892581) (lf 1892581)) (lf 3457353)) (node (node (lf 12349259924) (lf 9298140914424935563348) (lf 12349259924) (lf 12349259924)) (node (lf 5839052807) (lf 7674728314962298044424) (lf 5839052807) (lf 5839052807)) (node (lf 16040943823) (lf 936857581124190278) (lf 16040943823) (lf 16040943823)) (lf 107214597963804)) (node (node (lf 100616656707719) (lf 1004393987374891044) (lf 100616656707719) (lf 100616656707719)) (node (lf 1712335) (lf 747687704002871332) (lf 1712335) (lf 1712335)) (lf 66528306077753) (lf 123156241842228)) (node (node (lf 385065) (lf 105015306715186) (lf 385065) (lf 385065)) (node (lf 1108007568553951430) (lf 828753596807315494) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8657969249) (lf 138546787024924))) (node (node (node (lf 2885902347) (lf 1117005965339246636) (lf 2885902347) (lf 2885902347)) (node (lf 9224227823600260169882) (lf 122610311299164) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 882808886963765308) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 85837127663781805736280084) (lf 9298239996915272777818) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5973270537) (lf 74773770731528) (lf 5973270537) (lf 5973270537)) (node (lf 140753663541456) (lf 115455969394770) (lf 140753663541456) (lf 140753663541456)) (lf 107213658423336)) (node (node (lf 3825541157) (lf 122606553235492) (lf 3825541157) (lf 3825541157)) (node (lf 133605361377491) (lf 801730899531415588) (lf 133605361377491) (lf 133605361377491)) (lf 8255135803) (lf 1008919579315667022)) (node (node (lf 837769598262853778) (lf 882810542942093372) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 7674692304856976687146) (lf 120410684874907) (lf 120410684874907)) (lf 3178773) (lf 1135039055815114780))) (node (node (node (lf 5570453523) (lf 837765192095268910) (lf 5570453523) (lf 5570453523)) (node (lf 33538661785629) (lf 7231862342004387381256) (lf 33538661785629) (lf 33538661785629)) (node (lf 7047274535) (lf 103361341489212) (lf 7047274535) (lf 7047274535)) (lf 3309933)) (node (node (lf 1826967) (lf 891817738707189768) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 801722103438393364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727597867093) (lf 119859854393388)) (node (node (lf 101166412497032) (lf 1004423674323501094) (lf 101166412497032) (lf 101166412497032)) (node (lf 64327135158341) (lf 846766896878944292) (lf 64327135158341) (lf 64327135158341)) (lf 139104664395965) (lf 1135024766928781398)) (node (node (lf 31339638464533) (lf 1004423676336767044) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718556701) (lf 93465736970282) (lf 68725718556701) (lf 68725718556701)) (lf 3211559) (lf 819747494782468136)))) (node (node (node (node (lf 1597575) (lf 819750793317302316) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651925142) (lf 936859785985917002) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106390194929471084095537232) (lf 97863783481394) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3375425)) (node (node (lf 1499287) (lf 1135039055815114804) (lf 1499287) (lf 1499287)) (node (lf 680003) (lf 828737105475076104) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 107759119564868) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539325)) (node (node (lf 88255274414891845003001860) (lf 1004411578487455764) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092566125297862) (lf 945837292856688660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147495) (lf 1080959579020197934)) (node (node (lf 25841409253391) (lf 860290894866645042) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206549) (lf 990882084149723172) (lf 134705007206549) (lf 134705007206549)) (lf 1958111) (lf 102258474057756))) (node (node (node (lf 11208351879) (lf 138546787024940) (lf 11208351879) (lf 11208351879)) (node (lf 1531963) (lf 122609640079442) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 936849884811231288) (lf 1876131) (lf 1876131)) (lf 3440975)) (node (node (lf 1946378259) (lf 9298276022413756923988) (lf 1946378259) (lf 1946378259)) (node (lf 963883583311200390) (lf 882780301003620360) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040714415) (lf 990900775847395398) (lf 16040714415) (lf 16040714415)) (lf 117660831105052)) (node (node (lf 6715398561535624495238) (lf 860290893927120932) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1843409) (lf 6789167521225479897124) (lf 1843409) (lf 1843409)) (lf 113643491687329514818043960) (lf 927848737836482614)) (node (node (lf 925741) (lf 1004410481391730744) (lf 925741) (lf 925741)) (node (lf 9076798001593970114710) (lf 7674692302657953431590) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050865) (lf 1117009263874179100))) (node (node (node (lf 1433743) (lf 1117009263874179116) (lf 1433743) (lf 1433743)) (node (lf 4094124061) (lf 14966161512) (lf 4094124061) (lf 4094124061)) (node (lf 7852630117) (lf 9002893916859104002108) (lf 7852630117) (lf 7852630117)) (lf 3473761)) (node (node (lf 270363) (lf 9298276029010826690656) (lf 270363) (lf 270363)) (node (lf 5436383241) (lf 9003001974662858768392) (lf 5436383241) (lf 5436383241)) (node (lf 7852679251) (lf 120953527566424) (lf 7852679251) (lf 7852679251)) (lf 963877533915988008)) (node (node (lf 57727112224777) (lf 1004400584578973734) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 6936804524210208047140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16846119099) (lf 963886881576763476)) (node (node (lf 8929061901273685835922) (lf 990896933999181884) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 9002857878166480322602) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375389) (lf 819747494782402600))) (node (node (node (lf 14161191059) (lf 8855364992568851546158) (lf 14161191059) (lf 14161191059)) (node (lf 1548474) (lf 738665112659066888) (lf 1548474) (lf 1548474)) (node (lf 16577781959) (lf 1098981670956892220) (lf 16577781959) (lf 16577781959)) (lf 3178869)) (node (node (lf 270365) (lf 105012487979016) (lf 270365) (lf 270365)) (node (lf 14027415749) (lf 828743702276407316) (lf 14027415749) (lf 14027415749)) (lf 112434528969722038816768052) (lf 131952334995500)) (node (node (lf 102266259726498) (lf 1098983323579875366) (lf 102266259726498) (lf 102266259726498)) (node (lf 64327672078421) (lf 882795692824231972) (lf 64327672078421) (lf 64327672078421)) (lf 1139548161054572732) (lf 1117012567442522202)) (node (node (lf 64325524299813) (lf 122608700719172) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103053766869) (lf 8117414167024857743410) (lf 139103053766869) (lf 139103053766869)) (lf 3326251) (lf 8855256902879259574312)))) (node (node (node (node (lf 2483101701) (lf 1008901980485435436) (lf 2483101701) (lf 2483101701)) (node (lf 3825655861) (lf 122609103372362) (lf 3825655861) (lf 3825655861)) (node (lf 123709958095056) (lf 846777890921480248) (lf 123709958095056) (lf 123709958095056)) (lf 3522881)) (node (node (lf 12282159239) (lf 8855446063959214129210) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 7453331357280361742344) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 9003002007648207601732) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 15302172834) (lf 1004423673115541524) (lf 15302172834) (lf 15302172834)) (node (lf 8781650092016033906830) (lf 1098959680724205588) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130803) (lf 1135002774548742190)) (node (node (lf 131403384938639) (lf 1004411580500721714) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 990882084955062308) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105473) (lf 131948911886364))) (node (node (node (lf 13356032135) (lf 1008906378532012076) (lf 13356032135) (lf 13356032135)) (node (lf 11585104750433446215706) (lf 1098993770618060882) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1892515) (lf 101162318233656) (lf 1892515) (lf 1892515)) (lf 3227987)) (node (node (lf 6107389979) (lf 8855446079352376918102) (lf 6107389979) (lf 6107389979)) (node (lf 5436399685) (lf 891787499989942280) (lf 5436399685) (lf 5436399685)) (node (lf 62129722695761) (lf 1098987168515031110) (lf 62129722695761) (lf 62129722695761)) (lf 131954482479132)) (node (node (lf 1384489) (lf 891817740586237988) (lf 1384489) (lf 1384489)) (node (lf 63227757764691) (lf 7674611236765148987428) (lf 63227757764691) (lf 63227757764691)) (lf 1153058410315284664) (lf 1080971125167358006)) (node (node (lf 32439284441139) (lf 1004417078461595704) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901719) (lf 882796792335859750) (lf 8120901719) (lf 8120901719)) (lf 17248952545) (lf 1008926169741606940))) (node (node (node (lf 1171593) (lf 1080983764853276716) (lf 1171593) (lf 1171593)) (node (lf 33539064438813) (lf 134155384815724) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564517) (lf 909830485801779260) (lf 7852564517) (lf 7852564517)) (lf 3162467)) (node (node (lf 188431) (lf 1004384089891045384) (lf 188431) (lf 188431)) (node (lf 7047159889) (lf 6567779561946705330196) (lf 7047159889) (lf 7047159889)) (lf 7718199347) (lf 1116999921246863400)) (node (node (lf 101716168335525) (lf 882810541465698342) (lf 101716168335525) (lf 101716168335525)) (node (lf 1744981) (lf 828752498637864996) (lf 1744981) (lf 1744981)) (lf 68727329366109) (lf 1117009268907638868)) (node (node (lf 64325255864371) (lf 1099000917242314812) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057755) (lf 882798992701292586) (lf 68725987057755) (lf 68725987057755)) (lf 3490079) (lf 963862685005742120))) (node (node (node (lf 14161240211) (lf 9298239972726016966702) (lf 14161240211) (lf 14161240211)) (node (lf 2064573) (lf 6936741458422261956616) (lf 2064573) (lf 2064573)) (node (lf 66528037642281) (lf 891820485338775620) (lf 66528037642281) (lf 66528037642281)) (lf 3252619)) (node (node (lf 319523) (lf 122604674154504) (lf 319523) (lf 319523)) (node (lf 14832771269) (lf 846758101054357524) (lf 14832771269) (lf 14832771269)) (lf 136905641320661) (lf 136352529055788)) (node (node (lf 3020251173) (lf 882810541734133802) (lf 3020251173) (lf 3020251173)) (node (lf 64327403610133) (lf 891802892078989348) (lf 64327403610133) (lf 64327403610133)) (lf 2105595) (lf 1117015865977405536)) (node (node (lf 93091568025198314593222676) (lf 1004413780866187334) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16980386013) (lf 882803389405626418) (lf 16980386013) (lf 16980386013)) (lf 3162419) (lf 8043735271623384268840))))) (node (node (node (node (node (lf 155653) (lf 9150548923247225389096) (lf 155653) (lf 155653)) (node (lf 11437512781245968695334) (lf 122608834773062) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 778327) (lf 945853784188928050) (lf 778327) (lf 778327)) (lf 3424567)) (node (node (lf 10182981059645083369476) (lf 1008923970718318644) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 466977) (lf 765686710691774472) (lf 466977) (lf 466977)) (node (lf 7315742795) (lf 936856480538820676) (lf 7315742795) (lf 7315742795)) (lf 3539321)) (node (node (lf 1400995) (lf 860278798225293332) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 882786897804951572) (lf 1695823) (lf 1695823)) (lf 9298276040563618513108) (lf 878301994572759086)) (node (node (lf 7315234853) (lf 990896932791222314) (lf 7315234853) (lf 7315234853)) (node (lf 121510330785989) (lf 909817290588504100) (lf 121510330785989) (lf 121510330785989)) (lf 2056439) (lf 92361929850908))) (node (node (node (lf 1105927) (lf 102258474123308) (lf 1105927) (lf 1105927)) (node (lf 8120639541) (lf 114362027933776) (lf 8120639541) (lf 8120639541)) (node (lf 942183) (lf 7748515317645549535288) (lf 942183) (lf 942183)) (lf 3260741)) (node (node (lf 12416360585) (lf 8855401042256591503444) (lf 12416360585) (lf 12416360585)) (node (lf 1630279) (lf 846751503984590856) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 909835983359918150) (lf 16175194343) (lf 16175194343)) (lf 95668450738204)) (node (node (lf 100617059377319) (lf 1098983322371915796) (lf 100617059377319) (lf 100617059377319)) (node (lf 7584096337) (lf 6789149506826970382372) (lf 7584096337) (lf 7584096337)) (lf 16577650871) (lf 117660831105076)) (node (node (lf 8781505959233624260750) (lf 122607492595762) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 6936741474914936373286) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8658034801) (lf 119852807651356))) (node (node (node (lf 11342520455) (lf 1116994970222805036) (lf 11342520455) (lf 11342520455)) (node (lf 9224227824150620029098) (lf 12818677848) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1597603) (lf 7305793462074738245692) (lf 1597603) (lf 1597603)) (lf 3359067)) (node (node (lf 33537319477269) (lf 9150593986731289870426) (lf 33537319477269) (lf 33537319477269)) (node (lf 7047094343) (lf 936823495189987336) (lf 7047094343) (lf 7047094343)) (node (lf 140753663541456) (lf 1098992666073170000) (lf 140753663541456) (lf 140753663541456)) (lf 107213658357800)) (node (node (lf 2751782921) (lf 122606553071652) (lf 2751782921) (lf 2751782921)) (node (lf 133605092925651) (lf 9002776810074652622884) (lf 133605092925651) (lf 133605092925651)) (lf 2056315) (lf 1008913531397734458)) (node (node (lf 133603213631667) (lf 122607895412792) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398278219) (lf 6936804527508742930474) (lf 51133398278219) (lf 51133398278219)) (lf 3285391) (lf 1117015860944044060))) (node (node (node (lf 1204243) (lf 1135039055815114796) (lf 1204243) (lf 1204243)) (node (lf 4094009373) (lf 6272631650169745866760) (lf 4094009373) (lf 4094009373)) (node (lf 134155788124324) (lf 9002947960054632546364) (lf 134155788124324) (lf 134155788124324)) (lf 3178861)) (node (node (lf 1826971) (lf 1004403881100640264) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 9002749779680795328532) (lf 1663051) (lf 1663051)) (lf 16309182643) (lf 107214597963820)) (node (node (lf 101166412513444) (lf 1004418176765280294) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995625029) (lf 7674692301558441803812) (lf 51132995625029) (lf 51132995625029)) (lf 114852675792889672121417788) (lf 1080981571400237142)) (node (node (lf 64324987412517) (lf 945863686705791044) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725987057749) (lf 936842188229836842) (lf 68725987057749) (lf 68725987057749)) (lf 3309861) (lf 1134999473395957800)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666016837537234984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135802102669491) (lf 108864469827654) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827031) (lf 1098976173398622258) (lf 1827031) (lf 1827031)) (lf 3522875)) (node (node (lf 5838921751) (lf 1080987063388209204) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 801715507710803976) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 945863679793578052) (lf 15772246187) (lf 15772246187)) (lf 3416479)) (node (node (lf 55528894341157) (lf 860290892853379092) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912858300615) (lf 9002902902068126203924) (lf 114912858300615) (lf 114912858300615)) (lf 1135041812513980628) (lf 981880387217866798)) (node (node (lf 3154468903) (lf 1098983323848310826) (lf 3154468903) (lf 3154468903)) (node (lf 134704470319253) (lf 936838889426518052) (lf 134704470319253) (lf 134704470319253)) (lf 2023663) (lf 95660598984732))) (node (node (node (lf 10134560903) (lf 123151745187884) (lf 10134560903) (lf 10134560903)) (node (lf 16711622839) (lf 1098992671106433104) (lf 16711622839) (lf 16711622839)) (node (lf 1925349) (lf 909828285704781880) (lf 1925349) (lf 1925349)) (lf 3162443)) (node (node (lf 12349259912) (lf 9150593983432754987092) (lf 12349259912) (lf 12349259912)) (node (lf 56630687948871) (lf 882780299661443080) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943791) (lf 936857581392625734) (lf 16040943791) (lf 16040943791)) (lf 102265520603164)) (node (node (lf 127005875314855) (lf 860280998322323492) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101206735) (lf 8117315080136474017828) (lf 15101206735) (lf 15101206735)) (lf 66527500640313) (lf 123158389325876)) (node (node (lf 7583686697) (lf 122607492759602) (lf 7583686697) (lf 7583686697)) (node (lf 999917328870719638) (lf 828753597881057318) (lf 999917328870719638) (lf 999917328870719638)) (lf 1056881) (lf 1135009369000722460))) (node (node (node (lf 5033517067) (lf 963886874261880876) (lf 5033517067) (lf 5033517067)) (node (lf 1548349) (lf 122610311331932) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 8117450201319434911804) (lf 7852597349) (lf 7852597349)) (lf 3375457)) (node (node (lf 10478164998020239958042) (lf 9298276025712291807322) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7047012361) (lf 74774039166984) (lf 7047012361) (lf 7047012361)) (node (lf 140753663541456) (lf 1098993765584666706) (lf 140753663541456) (lf 140753663541456)) (lf 878301994170105896)) (node (node (lf 2751766537) (lf 1098983323445657636) (lf 2751766537) (lf 2751766537)) (node (lf 120410953375891) (lf 801730900605157412) (lf 120410953375891) (lf 120410953375891)) (lf 16980599003) (lf 1080977173353726030)) (node (node (lf 1089973376620322978) (lf 1004411581171810364) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 8117414162626811232298) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077) (lf 1135043453861691420))) (node (node (node (lf 10134659219) (lf 1080959575597154350) (lf 10134659219) (lf 10134659219)) (node (lf 68723570810909) (lf 7305649318299359805448) (lf 68723570810909) (lf 68723570810909)) (node (lf 6912794663) (lf 990895279094595644) (lf 6912794663) (lf 6912794663)) (lf 3342701)) (node (node (lf 1564815) (lf 1004411577682149384) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 801722104512135188) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 68727597867061) (lf 123156241842220)) (node (node (lf 90068884532267570048622626) (lf 105014501376038) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 46734814781461) (lf 846766897147379748) (lf 46734814781461) (lf 46734814781461)) (lf 1153060609606975708) (lf 1008926176385433690)) (node (node (lf 64325255864357) (lf 107764958167108) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101305051) (lf 828760193877082162) (lf 15101305051) (lf 15101305051)) (lf 3227943) (lf 1008898681950601256)))) (node (node (node (node (lf 1597587) (lf 837765192095219756) (lf 1597587) (lf 1597587)) (node (lf 9076653869361651826838) (lf 111063492919370) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 1098976173398753330) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3408193)) (node (node (lf 1761431) (lf 9150539923744552026166) (lf 1761431) (lf 1761431)) (node (lf 1614019) (lf 9002839845076273135624) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630956) (lf 107759388000324) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3359103)) (node (node (lf 88255274414894044026257412) (lf 945860935041040404) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8191291231262545068174) (lf 990873288056700948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8121147479) (lf 1080971124630487086)) (node (node (lf 61026049810471) (lf 882810542271004722) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 90166933520420) (lf 134704470204565) (lf 134704470204565)) (lf 1958079) (lf 113254932512796))) (node (node (node (lf 13355835527) (lf 927841584031383596) (lf 13355835527) (lf 13355835527)) (node (lf 33539064487979) (lf 122609640210514) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 945857082723811384) (lf 1925351) (lf 1925351)) (lf 3457359)) (node (node (lf 1946378251) (lf 8265123247394833252438) (lf 1946378251) (lf 1946378251)) (node (lf 1035941177349128326) (lf 9002893888271801679880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8855513644349823500462) (lf 108858631192646) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 119859854393372)) (node (node (lf 8486285992611741450374) (lf 846766896274964516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1974481) (lf 6936741473815424745508) (lf 1974481) (lf 1974481)) (lf 113643749955258445145505848) (lf 954870335600754742)) (node (node (lf 925737) (lf 1004411580903374904) (lf 925737) (lf 925737)) (node (lf 5973401685) (lf 8117414160427787976742) (lf 5973401685) (lf 5973401685)) (lf 17249050849) (lf 1135023662652096540))) (node (node (node (lf 1695887) (lf 1008923970718318636) (lf 1695887) (lf 1695887)) (node (lf 8389107771) (lf 134153237332072) (lf 8389107771) (lf 8389107771)) (node (lf 7315693637) (lf 7674737350748855124028) (lf 7315693637) (lf 7315693637)) (lf 3490145)) (node (node (lf 270359) (lf 9298276037806919712880) (lf 270359) (lf 270359)) (node (lf 7047159877) (lf 74774039298056) (lf 7047159877) (lf 7047159877)) (node (lf 7852679219) (lf 134148204068952) (lf 7852679219) (lf 7852679219)) (lf 981891932425502760)) (node (node (lf 3825541129) (lf 860288695038050342) (lf 3825541129) (lf 3825541129)) (node (lf 8929188018558074372242) (lf 7305739405685070168100) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2072701) (lf 981901280086278228)) (node (node (lf 33538930286643) (lf 1004423675799896124) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 7305793452179133595690) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391773) (lf 837761893560320040))) (node (node (node (lf 12013723795) (lf 9298140893534214635566) (lf 12013723795) (lf 12013723795)) (node (lf 16912982202) (lf 738665112927502344) (lf 16912982202) (lf 16912982202)) (node (lf 16577781927) (lf 1098981670956924988) (lf 16577781927) (lf 16577781927)) (lf 3277173)) (node (node (lf 6509830173) (lf 122604674023432) (lf 6509830173) (lf 6509830173)) (node (lf 1712331) (lf 846758099712180244) (lf 1712331) (lf 1712331)) (lf 112434676543674628493180980) (lf 131948912074796)) (node (node (lf 128654538793122) (lf 1099000915765919782) (lf 128654538793122) (lf 128654538793122)) (node (lf 51133264076821) (lf 8117450188125295378468) (lf 51133264076821) (lf 51133264076821)) (lf 1153060609204125884) (lf 1135026965952036954)) (node (node (lf 64325524299797) (lf 1098986074036666436) (lf 64325524299797) (lf 64325524299797)) (node (lf 16980353243) (lf 846774593460338738) (lf 16980353243) (lf 16980353243)) (lf 3178801) (lf 9150404808059149271080)))) (node (node (node (node (lf 4630585349) (lf 1080959575597105196) (lf 4630585349) (lf 4630585349)) (node (lf 66524279136309) (lf 945870283775557712) (lf 66524279136309) (lf 66524279136309)) (node (lf 140752589668572) (lf 8117414170323392626744) (lf 140752589668572) (lf 140752589668572)) (lf 3547567)) (node (node (lf 14429905047) (lf 8855401038958056620110) (lf 14429905047) (lf 14429905047)) (node (lf 1613893) (lf 7674692286165279014920) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 107759388131396) (lf 7584211023) (lf 7584211023)) (lf 3473791)) (node (node (lf 1368103) (lf 105013293416468) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 990873288862040084) (lf 1712209) (lf 1712209)) (lf 16712130775) (lf 1135014320159031342)) (node (node (lf 855780147877691534) (lf 909832140035276850) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098995421161226388) (lf 990882085223497764) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8658067577) (lf 138546786959388))) (node (node (node (lf 7305658333200028598407) (lf 1080963973643681836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916399648939) (lf 120959097602136) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1098979471933505592) (lf 1990891) (lf 1990891)) (lf 3277139)) (node (node (lf 12550627475) (lf 9298167937122211463254) (lf 12550627475) (lf 12550627475)) (node (lf 5973270597) (lf 891787500258377736) (lf 5973270597) (lf 5973270597)) (node (lf 7584194665) (lf 936859780147445834) (lf 7584194665) (lf 7584194665)) (lf 136352529055772)) (node (node (lf 2751782949) (lf 1004411579561197604) (lf 2751782949) (lf 2751782949)) (node (lf 63228026216531) (lf 765702102512386084) (lf 63228026216531) (lf 63228026216531)) (lf 1153058410315284664) (lf 1116999922186387510)) (node (node (lf 92484965266054652776169490) (lf 1004418177973239864) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510288981) (lf 936839989206581286) (lf 6510288981) (lf 6510288981)) (lf 3162371) (lf 1080983764853276700))) (node (node (node (lf 1712271) (lf 1135026961187029036) (lf 1712271) (lf 1712271)) (node (lf 68723570860061) (lf 7231790284410349322248) (lf 68723570860061) (lf 68723570860061)) (node (lf 6778560549) (lf 936852082492309564) (lf 6778560549) (lf 6778560549)) (lf 3260771)) (node (node (lf 10551960966120767406094) (lf 860277697908342792) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5973352457) (lf 6936714443421567451156) (lf 5973352457) (lf 5973352457)) (lf 16846332147) (lf 95668450738220)) (node (node (lf 92919941079177) (lf 1004410480183771174) (lf 92919941079177) (lf 92919941079177)) (node (lf 51133264076883) (lf 9002839860469435924516) (lf 51133264076883) (lf 51133264076883)) (lf 68727329366077) (lf 1135023667417153620)) (node (node (lf 33538661834789) (lf 891820491177246788) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332555816989) (lf 891806190613872682) (lf 53332555816989) (lf 53332555816989)) (lf 3178789) (lf 981877083783659560))) (node (node (node (lf 14161436819) (lf 954865381221548084) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 7231889363602151653384) (lf 1564859) (lf 1564859)) (node (lf 7584161833) (lf 891820485607211076) (lf 7584161833) (lf 7584161833)) (lf 3375481)) (node (node (lf 352291) (lf 122604674187272) (lf 352291) (lf 352291)) (node (lf 1712325) (lf 9002857866071852417044) (lf 1712325) (lf 1712325)) (lf 139104664576213) (lf 138549404860460)) (node (node (lf 4094009387) (lf 891817740988891178) (lf 4094009387) (lf 4094009387)) (node (lf 64327672045637) (lf 8117459195324550135844) (lf 64327672045637) (lf 64327672045637)) (lf 2105591) (lf 1135030264486920288)) (node (node (lf 1499191) (lf 936857586962661446) (lf 1499191) (lf 1499191)) (node (lf 16980353237) (lf 882803390747803698) (lf 16980353237) (lf 16980353237)) (lf 3277107) (lf 8265096200508301541416))))) (node (node (node (node (node (lf 286725) (lf 8855419032465845207080) (lf 286725) (lf 286725)) (node (lf 11437512781245968695318) (lf 1004423676470984774) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778319) (lf 990889780731117618) (lf 778319) (lf 778319)) (lf 3522871)) (node (node (lf 14295408787) (lf 1080981565829988404) (lf 14295408787) (lf 14295408787)) (node (lf 1056825) (lf 7305712368694143107080) (lf 1056825) (lf 1056825)) (node (lf 7315742763) (lf 936856481612562500) (lf 7315742763) (lf 7315742763)) (lf 3187075)) (node (node (lf 1466531) (lf 860280997248581652) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 882786898073387028) (lf 44535523139655) (lf 44535523139655)) (lf 1135043461982863588) (lf 927848737299611694)) (node (node (lf 7315365933) (lf 105014769811498) (lf 7315365933) (lf 7315365933)) (node (lf 121510330785941) (lf 8117477209723059650596) (lf 121510330785941) (lf 121510330785941)) (lf 2056431) (lf 954855485616750620))) (node (node (node (lf 2617319431) (lf 113254932578348) (lf 2617319431) (lf 2617319431)) (node (lf 8120639529) (lf 122609505992784) (lf 8120639529) (lf 8120639529)) (node (lf 942187) (lf 882806687940509752) (lf 942187) (lf 942187)) (lf 3293509)) (node (node (lf 101165137297544) (lf 8265123246295321624660) (lf 101165137297544) (lf 101165137297544)) (node (lf 5839118407) (lf 9002857859474782650376) (lf 5839118407) (lf 5839118407)) (node (lf 16175194319) (lf 909835983628353606) (lf 16175194319) (lf 16175194319)) (lf 10939170844)) (node (node (lf 96218610196615) (lf 1099000914557960212) (lf 96218610196615) (lf 96218610196615)) (node (lf 15101206735) (lf 6936723459416915230756) (lf 15101206735) (lf 15101206735)) (lf 2039929) (lf 119857706909748)) (node (node (lf 385069) (lf 105015306682418) (lf 385069) (lf 385069)) (node (lf 103367511432038939215151126) (lf 6936777503711955402790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8658034785) (lf 123151745187868))) (node (node (node (lf 1384585) (lf 1008919572671741996) (lf 1384585) (lf 1384585)) (node (lf 9224227824150620029082) (lf 134153237332056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 7453367414664683094076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835)) (node (node (lf 10478020867438799962132) (lf 9298167939321234718810) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 5436399625) (lf 936823496263729160) (lf 5436399625) (lf 5436399625)) (node (lf 17181843694) (lf 990907372917162066) (lf 17181843694) (lf 17181843694)) (lf 878297596123529256)) (node (node (lf 7046766631) (lf 105014367158308) (lf 7046766631) (lf 7046766631)) (node (lf 118211795902611) (lf 6936777502612443775012) (lf 118211795902611) (lf 118211795902611)) (lf 8389615707) (lf 954876383787122766)) (node (node (lf 133602945163411) (lf 1098983324787834936) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 828755795830571050) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3318163) (lf 1135030259721961500))) (node (node (node (lf 3422724115) (lf 1135043453861691436) (lf 3422724115) (lf 3422724115)) (node (lf 8389107757) (lf 6789140484234552836104) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 9002956967253887303740) (lf 1892455) (lf 1892455)) (lf 3195245)) (node (node (lf 1237135) (lf 882810539452432392) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 6936777493816350752788) (lf 58829979639883) (lf 58829979639883)) (lf 9224480056519836713138) (lf 102265520603180)) (node (node (lf 92919873962120) (lf 105014501244966) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045651) (lf 846766895805202468) (lf 64327672045651) (lf 64327672045651)) (lf 139105067245757) (lf 1117010366271782998)) (node (node (lf 64324987412501) (lf 1004418178778546244) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332555767837) (lf 93465468403754) (lf 53332555767837) (lf 53332555767837)) (lf 3326245) (lf 8264925063722461151272)))) (node (node (node (node (lf 1204359) (lf 9298239969427482083368) (lf 1204359) (lf 1204359)) (node (lf 100617327796375) (lf 122608834936902) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827023) (lf 990889781536456754) (lf 1827023) (lf 1827023)) (lf 3277117)) (node (node (lf 1237139) (lf 1135030259721961524) (lf 1237139) (lf 1237139)) (node (lf 581699) (lf 828737104132898824) (lf 581699) (lf 581699)) (node (lf 1126030764498567338) (lf 945863681135755332) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3441021)) (node (node (lf 88255274414894044227608610) (lf 882810540257738772) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 131405666967751) (lf 909808494495481876) (lf 131405666967751) (lf 131405666967751)) (lf 1135043461982748884) (lf 1008901984982138926)) (node (node (lf 7449468971) (lf 860288695843356722) (lf 7449468971) (lf 7449468971)) (node (lf 134705007206597) (lf 936838889694953508) (lf 134705007206597) (lf 134705007206597)) (lf 2023647) (lf 3490021404))) (node (node (node (lf 11208302727) (lf 131948911951916) (lf 11208302727) (lf 11208302727)) (node (lf 16711622825) (lf 1099000918584492112) (lf 16711622825) (lf 16711622825)) (node (lf 1990885) (lf 936849883469054008) (lf 1990885) (lf 1990885)) (lf 3244363)) (node (node (lf 12349243528) (lf 9298167936022699835476) (lf 12349243528) (lf 12349243528)) (node (lf 47834057990151) (lf 8117450172732132589576) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911055) (lf 9002947965552190685254) (lf 16040911055) (lf 16040911055)) (lf 113262784528412)) (node (node (lf 127004935774343) (lf 860285396368900132) (lf 127004935774343) (lf 127004935774343)) (node (lf 16174948559) (lf 747687705076613156) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445950943320) (lf 131954482479156)) (node (node (lf 925743) (lf 1099000916571226162) (lf 925743) (lf 925743)) (node (lf 1108007568553951382) (lf 828753598149492774) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1056865) (lf 981901273039798300))) (node (node (node (lf 5301985295) (lf 1008922871206674476) (lf 5301985295) (lf 5301985295)) (node (lf 4094124085) (lf 1099000919389798492) (lf 4094124085) (lf 4094124085)) (node (lf 7047258181) (lf 882808888037507132) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 10478164998020038606868) (lf 9150666047623862812768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5973352517) (lf 1098953083654438920) (lf 5973352517) (lf 5973352517)) (node (lf 17181843664) (lf 9003002015344788996178) (lf 17181843664) (lf 17181843664)) (lf 927848736896958504)) (node (node (lf 7046766629) (lf 1099000915631702052) (lf 7046766629) (lf 7046766629)) (node (lf 133605092909203) (lf 801730900873592868) (lf 133605092909203) (lf 133605092909203)) (lf 16980598971) (lf 1117005970372755534)) (node (node (lf 1089971177395601554) (lf 909832140706365500) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 846770195413827626) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293461) (lf 783718697226567720))) (node (node (node (lf 10403094675) (lf 1135002771930906670) (lf 10403094675) (lf 10403094675)) (node (lf 68723570745373) (lf 738665111585325064) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 990895279363031100) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 1826959) (lf 936853734980976648) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 9002812830075578630164) (lf 14698537163) (lf 14698537163)) (lf 66528305913909) (lf 123158389325868)) (node (node (lf 90068884478223274941366282) (lf 122606687420454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 9002857874867945439268) (lf 64327135158293) (lf 64327135158293)) (lf 1153060609606975676) (lf 1080983768276009050)) (node (node (lf 64325255864341) (lf 122608700686404) (lf 64325255864341) (lf 64325255864341)) (node (lf 139103322218715) (lf 828760194950823986) (lf 139103322218715) (lf 139103322218715)) (lf 3162411) (lf 1080956277062271016)))) (node (node (node (node (lf 106663500726406) (lf 954858784151683116) (lf 106663500726406) (lf 106663500726406)) (node (lf 9076653868811560468630) (lf 111063493050442) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 7231970454783723536440) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3440961)) (node (node (lf 12282159251) (lf 8855446061760190873654) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 7231970428395444469768) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144620) (lf 1098986069003272260) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3383707)) (node (node (lf 11275640994) (lf 105013293285396) (lf 11275640994) (lf 11275640994)) (node (lf 8781650092566125297806) (lf 81370840498196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121147447) (lf 1116988376039227438)) (node (node (lf 96218744414351) (lf 1004410480989077554) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364932) (lf 90167201955876) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1827007) (lf 117653515894812))) (node (node (node (lf 11208417415) (lf 963870381587218476) (lf 11208417415) (lf 11208417415)) (node (lf 67623924949035) (lf 115461539594322) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 990893079266000952) (lf 1990887) (lf 1990887)) (lf 3490127)) (node (node (lf 3959660571) (lf 8855419057754612645974) (lf 3959660571) (lf 3959660571)) (node (lf 1035945575395639430) (lf 7674737322161552801800) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974385) (lf 108858899628102) (lf 1974385) (lf 1974385)) (lf 123158389325852)) (node (node (lf 8486322021408760414342) (lf 882810541331480612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728595) (lf 7231889378995314442276) (lf 1728595) (lf 1728595)) (lf 113643749955257345633878072) (lf 963877534855512118)) (node (node (lf 1369155862459154472) (lf 1004413779926663224) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 6510288983) (lf 846767996659007526) (lf 6510288983) (lf 6510288983)) (lf 17249018097) (lf 1008923970718318620))) (node (node (node (lf 11745222791) (lf 1080981565829988396) (lf 11745222791) (lf 11745222791)) (node (lf 33539064504349) (lf 134155384815720) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 891816087292264508) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 221207) (lf 107764958093380) (lf 221207) (lf 221207)) (node (lf 5973254153) (lf 1098953083654569992) (lf 5973254153) (lf 5973254153)) (node (lf 7986896947) (lf 1098999263142936668) (lf 7986896947) (lf 7986896947)) (lf 1008913530189774888)) (node (node (lf 7046897705) (lf 1004403883113906214) (lf 7046897705) (lf 7046897705)) (node (lf 8929206032956583854226) (lf 828752497295687716) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 68727732019293) (lf 1008922877850550356)) (node (node (lf 31339638579237) (lf 105015977803836) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 882798991359115306) (lf 1810525) (lf 1810525)) (lf 3490077) (lf 927833887449907240))) (node (node (node (lf 14161207443) (lf 8855446057362144362542) (lf 14161207443) (lf 14161207443)) (node (lf 16912982202) (lf 6936723444023752441864) (lf 16912982202) (lf 16912982202)) (node (lf 15503777959) (lf 7674737355146901635140) (lf 15503777959) (lf 15503777959)) (lf 3309941)) (node (node (lf 794657) (lf 1004423672310235144) (lf 794657) (lf 794657)) (node (lf 1663173) (lf 8117414150532183326740) (lf 1663173) (lf 1663173)) (lf 112434676557187076642734132) (lf 131954482479148)) (node (node (lf 128655344099490) (lf 860285396771553322) (lf 128655344099490) (lf 128655344099490)) (node (lf 64327403610181) (lf 882795693897973796) (lf 64327403610181) (lf 64327403610181)) (lf 1056887) (lf 1080987068958376032)) (node (node (lf 64324987297813) (lf 1099000917779185732) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101305045) (lf 846774593728774194) (lf 15101305045) (lf 15101305045)) (lf 3244337) (lf 8855274917277769089064)))) (node (node (node (node (lf 2483200005) (lf 1116988373152940076) (lf 2483200005) (lf 2483200005)) (node (lf 3825655849) (lf 114362027802704) (lf 3825655849) (lf 3825655849)) (node (lf 1153045214564942032) (lf 846777891995222072) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178821)) (node (node (lf 10134659209) (lf 9150666037728258162766) (lf 10134659209) (lf 10134659209)) (node (lf 11953940565910645915652) (lf 846751502642413576) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584210991) (lf 1098986069003403332) (lf 7584210991) (lf 7584210991)) (lf 3506559)) (node (node (lf 56628540203047) (lf 122605479460884) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223439) (lf 990873289130475540) (lf 6510223439) (lf 6510223439)) (lf 16712130743) (lf 107214597963828)) (node (node (lf 1071961176664260774) (lf 936853737799548978) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 90167202086948) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8658067569) (lf 95661001654300))) (node (node (node (lf 1122313) (lf 1116992771199516716) (lf 1122313) (lf 1122313)) (node (lf 103916399648923) (lf 122610311200856) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 101162318364728) (lf 1925315) (lf 1925315)) (lf 3408215)) (node (node (lf 14698111123) (lf 9150666042126304673878) (lf 14698111123) (lf 14698111123)) (node (lf 7047012421) (lf 9002902895471056437256) (lf 7047012421) (lf 7047012421)) (node (lf 8657969261) (lf 111057923014730) (lf 8657969261) (lf 8657969261)) (lf 138551552344092)) (node (node (lf 22542605918217) (lf 936853736860024868) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438002440724053245970) (lf 8117333094534983532580) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 136905708437688) (lf 1135014320695902262)) (node (node (lf 92487031301390908245950482) (lf 105015709204536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769429) (lf 9002947947960004640806) (lf 66526963769429) (lf 66526963769429)) (lf 3187075) (lf 1117012562409111580))) (node (node (node (lf 14026924169) (lf 1080987063388209196) (lf 14026924169) (lf 14026924169)) (node (lf 4094074925) (lf 7305577260705321746440) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 8117504244514963456060) (lf 16443547845) (lf 16443547845)) (lf 3342691)) (node (node (lf 1269911) (lf 1004392885984198664) (lf 1269911) (lf 1269911)) (node (lf 7047094281) (lf 7305649324896429572116) (lf 7047094281) (lf 7047094281)) (lf 16443662547) (lf 10939170860)) (node (node (lf 101716168335497) (lf 1004411579695415334) (lf 101716168335497) (lf 101716168335497)) (node (lf 48933972369477) (lf 7231970443788607258660) (lf 48933972369477) (lf 48933972369477)) (lf 68727329235005) (lf 981902379597906006)) (node (node (lf 33538661834773) (lf 1004411581708681284) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605909) (lf 891806191687614506) (lf 68725718605909) (lf 68725718605909)) (lf 3195173) (lf 1008898681950535720))) (node (node (node (lf 7748434236364146507923) (lf 1135009369000722484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564855) (lf 7305676339897124077576) (lf 1564855) (lf 1564855)) (node (lf 8121032745) (lf 9002902928456405270596) (lf 8121032745) (lf 8121032745)) (lf 3424633)) (node (node (lf 417827) (lf 1098983321566609416) (lf 417827) (lf 417827)) (node (lf 1810641) (lf 7305793440084505690132) (lf 1810641) (lf 1810641)) (lf 139104933028069) (lf 95668450787374)) (node (node (lf 7315234859) (lf 1004411579963850794) (lf 7315234859) (lf 7315234859)) (node (lf 51132995510293) (lf 891802893152731172) (lf 51132995510293) (lf 51132995510293)) (lf 2105583) (lf 1117024662070427760)) (node (node (lf 31339772796967) (lf 1004417079401119814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520916) (lf 891810588660383794) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3309875) (lf 9150539916047970631720))))))
set_option maxRecDepth 524288 in
private def p18764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd4a099c10302650ade14b82b6876710341d943b1881a0ec21d7c40d075d084613f8210842709fc10941d3820e074a0e6c1070399074608381d082f304140bc42b5852e0ad2158c29705610ace14b82b286af0a6c1ab43ab881a0eaa1d6c40d07591076204841c87ab102c1ea43d188160f421e7c40b079d0f4e20583d28837102420d441f8812107a15cc2970571349e1168d3886a30a6c1a84d1b820a346a222c4451a4d342623081189a07103468145c3820e170a325c27f1a110686099813708e206822e7c64b0b9e0212321c6570c8518163408604857300ec23b82b89a7b015c00b4d3b8872004c09a4d3984fe147c0498212960310042d7841486ef34e41b0837b06ee2c0269ccd3906de0dac5814d3996220e0c6464cff8502014c67f463f8b4e101469a83390c8a191c34b868d0c9a18fc5e380d5074d34de07a86590196176630e85d89a6b02ec2a58339078d34ce2a782448833100420c44a3894a128c2234d3184fe024c1084d2f8ca219fe340867e9a5b118c08c4d2b8afa16142b64d2985360a541ce4c6795fa319c1b68c529a4f10e40098136848f09f412345f38c2217ca692c0eb014d348e03983569a4311d468fc02f026d0d46205840d06a111d623a84710b3106fe07f81be86ab0a6c1aa4d1d81260852124c27d0491346e246817683470a040d1411b8202118408d4d19833e345e25884ad088d345668a8c93059a31e268ac2d9058232d2689c5850af61502688c59f0ac5343e04a83ae9a17037c054404d81fa01340b84cfb88aa0a7a313c64b0c4d33be034801f03ee0dbc6828ce19a02021261dc64b0b9d174630885d08b9311dc2e44c2f8106032a5e3c3bf08292a3e2d182888d13114c67745cb8bf6172a334c297081e103415c4655809a05ba2fdc6870bf5188603e8358861b0c3431041c7802e025c0e382128193100420b80c90c5b193c2eac68d0ba917ae02980628233040408c4135820604d22e4c10319c10c5e2078059062d171e30c85c58cae19522e1c4e500fa073a2a1c45102250c3634485c885d712a4265402b987200ac547854316ae054c18685eb185a112461d8485030a33742f085c30cd20bac25e849485d7171461d82eb0c5a30f22e2c5c70a8700ac54784630b8914fe2a1857d0a7d0c3600e801b061a309a2f5c5eb05ee309a5d5c3110bc117ae01582d9151d171e17584648b8b0b6461343058b8619a424b4123829e05ec66e4111886210ac15a402b85d630f401584330862048c5ab8017060a053c088430589a6135461a807d17d904460918b5702222bc400f82eb187a00ac2e380f90892044c2f185c50cea0c146138c3b0bd60e062ad838109e9044601584330862005c4df89c1022118b62ad85eb860230da2e3c433086207dc0f28af117da01c400b430582462d5c01180f900560bac61e8449086610c400b83050c4e171c2f2814f022607dc0f28af100e22fb2182c28d08b20a7c578836b00e630d2091c463184e0b440308c2e8223016c036402b886610c4007802b0a1e045a015c123183610cc21689bf138204445e3802b02ed04460888b57005e2eac0a08c3b01f600c46158469004a06342f58cfa824700bc5d580fb05d630f4224830516ae05040f98c3b024606240874305806230ac231802c822300bc5d5803118560c14088802d857e309a015c02d0056188e12080f08bd3339c33245bf8c460c4633d8668822303ec1758c3d089210cc216846316ae30ec0a08111022606040c481e50c5a2f1a182c03118560afc6138305061b118c5ab43059876048e0188c2b08d200bc5d585dd0b7e17a401280fb0282048c0fe81090cb60a3c175844908ca0b146178305085212141798c2c860b003c61e8433085e13540e78bec85d711845ab845f184e008c14680f9187611242198431085a10ac16882bf05b20c446178c2b151e2bc401882b5060a0c346168d0b05d62f1c0a78111022606240f1862d82ee306c11e8bec85d71214026818105d63374316847d0b7e199424b4d0d829e3372685cd0b15e20c4622f8c27187210cc218842b137e270416882bf05b230bc6158a8f00620ad4188806d002d342e2f285c70c4e11845ab845f184e008c1468c3908920a7c1bf82d1186e0bfc6174d098a4a02741094d07897a125a04fc09f01e1116622c802107060a7a682c45b03ee0452681c525013a0eba680c5e30b9b19bc2e64cff8952068a210c4090841133e05080f0899313242bf84ce99fb121424c406d80de01b40784cfb82fe33c267cc10102b6045a67bc5fb0d0e19ca18bc4b3062d15d614081a08ae715cc2bd857499bf041c66f4ce98012000c6744cf5881e0c5a64ecce301e117be64e85ee800f1a1c3164001800e0004235812099db001c00281e119d933ce34385ee99e3001c001848702dd33be2ae84988cc70254078463d8b8a18f22e0c5c10cc533b611a84d5038117f62e285fc99d7118c6724ce9890a0baa64ec6870cc917ae2f581208be3118c64e419d850206722f5c5eb0d1217c2673c6870bd10a8e14a82a299cb040408d40978136025c00b4ce38122023c00b4ce1807604da3fac071039d143e02280168a13143c21785088447089410d82230fe93096670835d06e23092670cc2706ca30d266fc07109c2073a55cc2bf05b20b5455c4cdd81f2044201bc033006e03c266dc0f70511) (ReplayFast.packedGroup 6 0x17344ac8951030e25b426384bd105d259e13e827492b7112c683495184fa09fc0fa81df12e62544494c4e103990dbe4b8836f12e609fc13e8d8912a2162c2c185cd12b215bc0f0855d0f5621fe129887e8b9b09f4139436f86de046c494436f86de25446d6896d0b9a256c16a896692ab1e8c12a87aa90d314a444845cd8b9a04244348166906311e4418486992aa0d6c4b688690b9a04ec05289051b7e007c4b1c0851a02150a4aac8691b6225b42e6822f112214a44b345cf803e173a434c5cd021205922e1c45f1ae10dbe2e6813b04fa09fc0e681cb0b863624270806512c624144b9836f03ee007c22d85cf99c2044a2e6c5cf125236bc13f85cd0fd60a0443445cf9a1236d44a88d2d12b617344b98955120a36fc01083831b5613540df85cf0bfd36d613e827f039a10bc08c4dab9b56079c4a8495592e609f413f8d891b6a25440ed895511c336cc1184869835621a22e6cdb9125236dc4b388e1014a24146e085cd08a225b26e0c35b06f20dec4ad8db19ab625ca2e6cdb711c202944828dbf1b7224a400f8db1010a17342f181131b7224a40a7896c9b7f09f413f806500ce072c4a84db79b6e36f62c185910a8136ee26f8d229b7334246d98db79b6209fc4488231044225526dac97304fe25b46d98891046214ac4aa4db38b06164429c4db18b0609fc2c88dab12a236bc4948d0912e6076c4aa8539046136be6d589511b5b075c0f18955120a0294470c96711c20b844b64dab84fa09fc0e68d89085e1384482811912e607dc4944a8f84fe0a04099c02f02650c6619783188c27095404685190376086c1038a8f0c06184a6d4cd4f19b90d3e21b82b5069d369e0828103033d0d3e1a783b29b4b145c0dd821d0409368e28a83bb0a5d368669785369b3f02540544d9d8182154c1e84d9b8b62140429e4d9980a2005a6cbc0b70a9208e26cac26f04ba210a548c3e90199299e2f385bc829b299c0ac814d16b1299e548814f14cd364e07a80b907ba347668e8414847703d411d4d9188f22022461c3c3076e22e41ed88c29b1f02741d94d8d8a2a14c203bc07b00ee03c2688c54707be344244fc8cf063e227a6bfc08d1afd182e270850a847702dc2a583dd0c1608ea6c5c087002d0d0e1a183ae89c7138c05f81ca9b0712cc6c144e38b86138c0e645658a8e15926bdcd7b0195138e27183d08387070c69e46538c6a194a6c4c0710395361e04e83b09b0b02541d843cf85360a641e74d8380b2068a6bfc519040d355e18b8d1b178d0bbe1778d7e8c67355c3194d81817e03c26bfc57b0afe0f4c0708cf48c17182c2eb80cc9afb17640664d7b8bae182a6bcc3f70839351e6a380cc9aef11dc01d82b6978f01645e34d7581c2018a6b9c093015535c61ca82a29adf03342eb86189adb00bc00b4d6b817a03c26b4c043002d359e2be85850ae1359629085989ac718642e284189ac302dc12980cc9abf16340d24d5d87d2168420b4d5b88be0a8a331c40d0cc5356633a86149aaf19041d44d558b6a0fec20e4891906222446a9c335099120c60d988309aa306740d184ad02ed353e2f3862885d70cc41754d4d809e0c2a6a5c55307a935261db82a70a3202341d44551866213220e4c551017a07241254d478c8a174a349c0c107a517662ec86929a8b01540314d4381ce02a26a0c02f026934fe24d84ca97572eac24c4d3580a615d2690c5030ad9347631680cc9a3302e40664d058b8e105a67dc49d054e0c2a677c3d708390ce605c854706720f1a5e3c4b30ae91a8619984208d3f18f4312469d81ce02b22f9c5f30b791a6e32d864c8d2f037432f4319894e0c62346c07d09ca07420e3c27f038d068608181a08c7f145431f468b84fe3472343c2811a311a060818d20819303d4064467b8b4e2f1a1c0c453070119c62018d348caf03e46774655851a33ea324c4890ca9187600f8d048a8703e42a1412388a2048a0dec0ff037905b607e816c82e303f40b8416f81fa05ba20bc401082d048607d8120822703e4089410f81f2043a08ac0f90229070607f81c0853f0a3414f433f85260cfa184c4070611186e30e861a8c1b187430646078c3a181a06ec65701b9175e32b85d68c6f195c31b46118cae19222fcc6110bf1179e30885e68c6b19c431a462b8ce218aa300c6810c01190634086408ceb1a3434546478d1a191a32dc6970cb5191634b86448c631a5c31846038d2e180a337c66f0ce9183e337860e8c5f19ec31745f78cf617da2edc6870bb50036343800c8c731a1c31c45798d3a15e234cc6a10af11a5634c85788cbf1a7c2bc465d8d3615e232dc6950af110a632e84288bb7196c21445bd8cbe10a206ec5db01b900362de800c878f100c1e343a7880a0e9a1d2c40507490ea620283a88617101c18542ed85220bb21a0c293068110562008414882710042094b0181ee2c02699c27d1a65347e0818d1e9a1f10346874d238536348a026c48900991886272862088b30a3422c41118062044269cc463173d067e140819e834b0a040d241178202045a18dc40f063505ce082817282eb04140ba43cd88160f32178c29905e11fd608387f4862b103c18a4313881e0c4a18cc40f0631085613f8214842f09fc10b424b84fa092a122c27d048904de08181368273040c09c4177820a05da0e5c1070395073e08381ce86b30a6c1ac43538536)) (q (ReplayFast.packedGroup 6 0x78c2a185e50c4e275c32a80c5120a25e2062c90d13ae008c22e899303c6150c2ee8cf3001203ec0c080c5139e063432440c586fe0be44e9404b82f200641b7890f003226540ee800904fa0a0402581ff12f5012e033801f03ba36ac14789e113e2120c216843d0522115c2a185dd0bce17ec06285550095031600480fb050214344fa84d50aba16f40df811f10dd012e00f81dd11ae115c0c485430bba178c2f08cf30bf6183c188804b12f60754147404b80ce002411a848702da05c40e08271037a12540ca81930096135c26c85ad018a080434b454385e6002222cc1cb02290dbe13e836f0a8624240ee887d046a11622a1c27d03e221f4128882886df0dbc484837913451266243849886df07741b7845907060dfc1bc845d00461e7c5228189022a178418884850a851e7e3cf8dab14291e7e4c282f91301150e4c184990aaa0a3c216843d0a1a341c52a4459920a241a1b7c1dd001209f414081fe860b186c3424179803224bc2e68179120624cc0ef800904fa0a04482892d03ff08d41824179803224dc0bc81ff12610c160c6886a83ff250c05282d711b90756241849882f324bc0bc827d03aa09cc499417982f20b3c4a14179801207fc49f82190012047413f806102c6050c3f5401980320c1413e827f1b12073427085cd04fa10f41408179125a25344818009126607d40c6827d050221ac129879e860b09f413f81cd085e339200cc1b90032117422d8dae80330064182836f0012150c473813d03ee008c22c48e787a6295246cc487092d150e13e827f039a01f448a83d3124a0dac21e828f120e008c004813d02f6134222cc1130bca189c22c44d1839633721e9c27d04fe24a21b7c305121e01f44f281b9120a25ec0bd86571b5d0c1613e827f1b110bce09e8112851f09f41408178803309f413f8d890031048e29584f28033006409182d5122d048e00c80230012050409185430bca189c22c8023001205042a1807d04fa09fc147892914750a3e2f2862706da0a7a091c019004601f413e827f050207dc0e6843d09c205e44c68a3b06da048c0e5c9510bc900660dc827d04fe00646c48daf03ee243a00cc07d13ca0a4c004846b028203ec13e827f050236240e6890f09a210f400f81790a8625ec2ee85db090e27c2004c36f039600244c3836f12e2266400c82bf132900661e9800911b20a3c49d898708a200641798cdd135626742f084bd090a0c121e9c28f001224ec01182fd13290a3e004836f12e20a3c0e58998851f261c162836f0012072c4cf40099276261c22880f900120f4c00c82fd05ee0c04473828f08d2236466e85dd0bc20c4447582c51426288c2428cfd0bb6156c26d8a2d143a117c1c482a291d7261c47383d305fa2622473c3d305ee0bf400c80091276261c228836f12e228344fe89f90976121424b866d0bce337409d8153151e23aa46cc987029e24ea1e9c0091276261c228836f11b223bc47f88e7151e04ec66e85e106220f4a47fc98706de25c44ee48ef91b2002449d898708a223bc686893b130e11441b789710bc20c4416882bf13fa0bd46e48d0691df261c1b78971057e283246cc93b130e0dbc4b8890511b205ec15f897c91b3371c49d40098012006649d81851215002600c836f130e24ec22888d9151e04ec004810e91b324ec00d8023130e0dbc4b888ee803324ec00d80230212075c0f288d90032239c2e188fe91b324ec1b7858304fe1644140802f1b6204e44d888d9138e10ac21b83950a82142a004c93b00461784188800907a724ec4c3845113e2341c24384851b8500264c3893b06de006c01189710b16038c17e82f706020f4c00488ef91de23aa004c98f130e0dbc4b8827f050200bc09c8437001212144fc82c51425263e1b7898712e228344c4c2c5145100262f083110bba0dbc4c3893b003636b400f800908a203e42ed84d509b6341c4908a59146e0e346914987930e29444c7893b08ae27b41b78989151e04ec08785e1062212642aa827f050200bc09c846701f225c4504828f0bba176c21b842b1b62160c2c881cb134e135452a85410a0d27b61b789891b62270c49d81d71b7d261e49d817b130d262647c898906de25c450488f905fa0b1c5124987920a261a4c4c98913d9263e2438485130e36ac50b48ef86de25c46e082cd058a0bf4477494785fa018a49dc98f06de25c4076893b1b72018c17e8dc113d924ee4c7836f12e2251c49d893705fa0b1449f4dc191ce277616689dc931f0dbc4b8898f1b72251c15f893a931f0dbc4b889891b8223e24c4c36f12e20b641608a08921724140bd898891b3072c46c890b03c6263a46cc1eb1b89006600f801911b1372e07480ac9b9312144fc4dc782f624144bd4dc583ae072c4844dc392f636ac4f045f3891217cc0264dc1857e0b644754dbf8396269a6dcc15d151d225610f88949b6f14ec6dac52b11210d5626f8073071a0d526d8c15f151d238613f88e0839709f413f8281039a072c21b800f027136be13e827f13ea24a44ca4dad92e209fc140846708d204e401788ea9b5709f4140848d02f1340624385da8033006c00c890292e7116c0f2811292c7019c0f1896292e309fc140896d88ee00ec09c495980620ada4a8c627053d074e294837b09e501f613e827f00fa13940e9490584fa0a040b9436f8b2a160c1b7890512e2) (ReplayFast.packedGroup 6 0x2432091c50104f500164868123000a11ac23482e111c50016002846908d6109423388a512be23ec0af802f032607f4696899b115601ac0df85ff18760d841bdc0a510510d8600f8084824711a4235835b06c218f426c8123120e0d7c334436188d211ac1b0837306f6241c31788af1051048e1ad846908d61364483835d12210016234846b0cba243c483800506ba0d7c31783010cd100162358469121e241c481890b035222ac0a888290cba108c21282d50cd20bdc33b85c30c7a048c33986790c72179c089800506820f14488c3010c5d243e485882908d611a432e838b121b0b5433442b993360ae44a9490b81d6242604080aa920f1034207896505722802476cdb70c79048e21184250245238e206840f11da0ae4471486989d211a423585810b1e14e4434865c9207103420789b50572255a47fc40908161f743ef83dd0f0923ee0af8d1e82a705040a988e29157103420788aa91ef01c404448b994420b1450243a3874622e21a9c38d06a5227e205840f05e106a61c8800703520c0417f88b712210e4600381a907220bfc45b85930b020bfc2628301000e10242c7840f13e626cc4f184bb023614ec4fb852b113d0e460d48007081a103c1c880890602003c05282b310ba2ae44ef439183520bfc1c8800711ee23ec4ff82d113bd23ee206840f056210ac67248f783520e4446dc00710bb0b2415f89e8889703f42258d00835316242c081a9023615b20d4c1a9023609ec42e8a5b149e15844ed48d581d602b242ec85d0ab6157c13d89d890bb29342ae827b13a906a647d85930b02131c003858f023606a429d885d097a296c4e2852b0366219a42ec69711a906a667c8ce5022e10bc23181610a8606a44f582d911ed06a607785930346102420581a910ea12f4261885d05ea28aa43ac8db0f95217650d83c5147106a642e88cb035221d247dc91b1246046c493855b0b1216042b688fb11fe0f7449180070b26160426384bd0f9523fe49180070b26160420584c7097a232a47dc923000e164c2c08409098e12f446848f991ba1f2a477c93905aa2512475c46b08d21972473c2d50cb904fe0c6813e91af235c3cd48dd9196236e1ee88d091af1024205885f07ba216a460c46b004e0524090486b8812102c1c9886a916f0b6415f82d113fe229447848af870e0d4a455c46b08d224ac15c893c915322ac4544829800e20a448c48ab915a0f743d9482985c20b2446d88a512251e7e1db88b88d2f1a5c295852913811a5e524852d139119de206840f08d611a44b082b913f519a6206840f08d611a44ae82b913bd1976206840f12d20ae4502463d881a103c4ba82b91421150e206840b0a8518ee0038a3f05c20b2447b88a5140d18be206840f08d611a44b582b9140d18961e280c48a5f13841c2c07103a10e061058cde86cf058408c43518a5e19fc32e42ed9a5e14d2001c4850c7618f4317862505da000c32a42ad806219a2003c00713de20a4521400786020ab40038a35115e295c529879f143216242c0840b149615b41b383c50ab622aa156c007146a22bc52b8a530f3e286434b85890b0210242c7840b148614e41568391149615b41e2855b119a0ee446342ad800e28d434b80eb148602a41d188a51415001e52988af14ae114c14a879f14321214148869701d610342058621071626a448f80ff09aa019c0f3835106b60e1452580a90702229433986771416001c2ed8c3b055a33a4042435186a210bc15148af915e28d41c484d8915f290c22f869701d60e8c50588a51ae202a2452c40d081e0dba414c829057a282a1c5c38b06a51e7e206840b081e1e7c51a88a5123e01cc1ac843d05e12296206840b05321e7c51a86211352019c2078a5305f20bdc1788a4b13de10b41bf845500420a7c31485d1010a078c67289488f6b102420587b511560f74457489d845e150243ec5810b1e1502437c40b081e1234178486b8ad60ffa3cfc6970f3e290a414c40d081e0b5c159803111f5206633f85348f3f0e8c3cf47af881a102c26b479f94161034205840f056210d417846978d2e1a7e2c98581098d1a5e204840d0d2e21540d988ba8d2f16242c0840d08161a7c42b88b70d2e289c17f8a53149606141ec83db129222944608d2119c91a5e18e86968d3f0c940d98a27081a164c077840f036a06bc3ed8819008e068c17e88fb057227bc1608a0a8d2f289c192840d081e0c7c44e40c78c32175c063460f948623d416f82d914420bf44f4454380e60d621a9c40d08160d4a26cc4df06a10d4e039835289af0a6c310436f80620aca179c3db0f5d0a3e114821484e308cc0bb41d5805204820dec54d0799064e105813682f314946c7417180d607740e081bd022904fe09081b70bee17b208fc009028204fc05288f880971a7c14f401983aa012c0bc801906b6241408f845d00460d6c0c9411f823e24840f189aa823f1174011829f0c52179c08f8907030205c208fc1e312ee060408f41ff86b602120eac04b02f200644ca890f03c6007c0ea854308ae27c20eac995121e019c0f1801f06b633820e5c45b09aa044c0df81bd8bf617720cac97b031a0022025c5cd0095064e00481cb05e5031603580c482e31174011800919ba050448e411f88ba008c004829f0c52179c66e8141134d031626d8340809705e400c804b1326272c486802308ba))) (q (q (ReplayFast.packedGroup 6 0x161c2bf82ff0ae210bc216842b11ce244c2f9820b11d6064a489c8e308fa24463f287d504ba1e12473c8e7097a1f840ac8117121f0184534490d954e156c55048e7822e2db2064c0c911ce24340c388ec921b161c2bf88ed097a24342b78571111613fc23083fb10a2218c42f83bf1715243647684bd11ce242e4328263105d241e240851105aa196c33e853091db2e3c231816119120b6456448e796ca118c0b08c4905b22a722f9c587048a066e0cc8174819303240cd88ed11ce061c2f948ed8192241c47687e0920f051c5de8b29176612f423088650aba2efa064c5870afe15bc2b8888b09fe11841eb83fb07ea2e3c5b284bd030e1e6c42d885110c620bc42f80b90b4e020c064419b885a10ac0cd8135096a3504019803b062a240e17b82c68337161c2c9857f0332066c481824504161a04031490383320d3c2f988e311db12f4473c117171d238e3cd8d9510c917ce08b8b64869f0d3c0c3817d17c90d3e631817f179505c626d817085230a442f941c78882071a007c00f069d22e600f8962915703d4548463f877218fa340ca8f0d01122607a848888b3117422c42e787ba0b9a109c01f0425227e22a8cfc91170ff4690467b864233ea19cc3e1067113ce200867a8137026c279428f81260a3a443c25d1b2d192607a8d5c81fb03f4324461d81f21872435c5af19b50bbe19382ee872302041c84869871a36ea18cc0550631072e0e5896e8f6f0b6c1628b7a8cf3069c0d586c08cef05340a5815714e519ce6a881728cd301b4044465d8a4a361a103c517040d18f620b8653061518be6598cb1078a328a04cc00f01320d3a310c46f0569182e01a80f089e704ac10a4155807e14ec2308155029913362668aeb03ba2b82266c1f103be2d2a163c60b099a13cc16682c6899b182c2668aab058a2ac2305c62109e6182c1634621899a2aa2305c4f305be31da163c2c7190d13ce16984f28bff17fc15f82bb198917fe65d82d1195d170e23581208b2f165c0f281e31619165e57481f71805150e2a18c1503ee2bb22a1c1e503c62c8a279c2d9058232aa163c2df058e31ea266c4cd158e0afc55b44cd85a20aec55d44a5881e0154078448987ba10520fcc1bb03f1107e2668167094a04e2177c3ed05de107a22cc02308b1120e2bf85870ad9108e2d88538870335a41bdc40b1b010d4e67180a685cf02e407a80cc857303cc6b042a589aa06fa08cc11905920ae408c82a505fa22e215cc85d02310ab6034806713410a4e206840b09be0d62138c4e10a0d084e0f5811283ff176c241889e8397072c4b441e987c61eda0e5c2c90233046447182e10cb904b604080eb01510466452811900c227fa08cc8a5025a27342618581063a164c266895f0232072c21a8005121624f4228814f0306227c4fd81e9105207c40ff41e9852203e4206840b081e0d4c48381e91106221c445810f05ce0cf453341e983ba07a415c8381120504b645284c30b020c742c984cd12be04640e584350816242c49e814f042620a41a9886b113e241c50389fb078a201c445812d02be337c48181d70571084e452811912be242c49e8581063a164c266802f039610dc2cb80ef03fe078c0f582b91206082c0af81cd047a06820ffc4c30812103c44181d3863e223208cc1cb087218f40e988a50231074e206840b09a6135448386210571046608c893d01f2257c017863d089a072c21d8439086e10d4002827103a620a42a18213113e241c4fd82930bb612244bf801700ca01c40ff82b883a7046449e863d03ee007c226814f0226178c33781d284e31134339827103ee074e0e9865c84e319cc2ee895f089a072c21b842b1052053c10981130046277c05289030a5613cc1ad82a2842707940f682b91206082c3fa411992be072c215815d0231072e2c0858f055a257c0e582b90b86240c109893d0352242c31e853b03de36d2109c1cb0572170c48182ad12be084c21181ed105218f41bd88e713bd084e0e582b90b86240c15685810b1e09c44ef8213105223b41bdc5810b1e117c1ca85410c1509c60e582b90b86240c0a884510046044c2f28627004611440e582b90f5e241c14f835f0cb9084e0e582b90f5e241c2e18903003e054422881130bca30ec32e806906c602120e5c2ad12be00bc075858f0372072c1098047026d07fe43789fb052203fe2fd80ff0bb60704241827083970ab44af88fb06f6072c49e890b0c7a079c4af81b91a4e197448588910a5218f20e5c37b00ce07f44af845103c6007c0a78113039617742f2863d0bf630ec31784db120e07fc26c446790120c7c3fc400588ce11ac234867911c60ab400288290cd20ae42ff80a5120519a6233846b08d219e447182ad000a20a42e189030cd219dc31e8395121a1972002c46b08d219e4471800508ce257c21188ab02ba0464485842f0c7a07bc0fa81e7120621a415c442383c607ac15c84231205242e0ae8d0891ef22bc0d445ff800a075c0ec85fe91d7003c0e748af810202a2434c59301de257c4e6820b039e0734007823d0aea04e233cc2e111d50ae6206840f057119de0028469035220a445581d711ee266a334c00503da07bc2ff400588d211ac002865c8c5f07f4105899b00ce06fa2ffc1a911550016234846b000a21a431e45c3914a257c211c15f005e064a002c46908d6001448384d90712) (ReplayFast.packedGroup 6 0xdf4230847b16d50df6090846109822e3417f812106fa11845b581870b0e15fc2b8826a86fb11845b585611736118426082ff171904862c3857f0ade04841be81870c4e16fc43246278242189a335c5170a69195628b88188c4f11942f6c4c105fa2e322dfc55d17410df65b581218b0e15fc2b78463022e0584090818702fe31cc6278aa3179e06cc2df837d085a05dc2c3857f05fe107463682f510ea1a4c46545bf830e156c63682ff06fb0b4c63041218b0e15fc2b7837d024216fc2ae826a8b7f0df413584c1198a0df42b082ff19ad0df6639811706fa219441784ed045e218a1bec463189e045c0b08aa3003a31cc2608c610abe0bfc63682f506fa316c32a85bf113d170e2b0855d19ae0bfc662455f98e631842ad82ff18d90566000815908c22e7a0acc00102b231c21b9c053033905662c3857f0ade17b40ac826b90660596130879c82b3098c04dc2690f1d0006216800101360dcc0c3817f02b2117c2308b5f166a05d40cc816504d60b644878b6482b3026c000837302fe061c25e842d0b0e15fc2c6856f0a7605645b78b53166a14ac0ab8175101a06640b241598b1a15fc29d817f030e12f4231855f034e05642e185e9808e05a22e1c15d0332170a0acc87910f6056443645c394f60b645e4455f8b1a15fc29d817f030e12f42af8157101a088429587f317a6024c49182148abf05fc0c384bd1846305c5e289231752051c407855b05a2307417f8c1886e712f41b984610abe11ec5a9455f88c2055c3f08557808e05aa1b9c4bd0afe161c2c6856f0a7621944318373050615740908b5c86e712f4137c82f02b313b41128c228137000404d846104dd026e0ac80010afe161c2b785ed0b1a15fc29d8431085e31d4610852b02ae0a8444881db03de2fdc57d8071039e026c00b42a1836620320acc00102b209be5b6828316b505662c6857f08c214ec2c3856f02b209bc090883104c611e4433426f98ea30842958863112206bc10d881f107e049434541598b1a15fc230853b0b0e15bc13782a102b20dcc249c91d0fc10dce0a38157175d0566230858d0afe14ec13785870ade10c44918249017a24540ab81591ada2a4a150c8e3036a2442137cc75184214ac0ab87e2832720bc1278842819306bc3c640018b0e15fc00084c3019209bc2498193030e0b445af845f05420c042b78b6f16d2156c458837316cd064e26185870afe064c22f82a10ade214443282db0aae2e620c9c4c308f6064a249c46302c2157c0c384928abf058423184c30242124e16882df152d09be261842d0856161c2bf826f16da124c0be8b4302ea12cc0cc816705a22de422f830105ee15bc5d18b9d1712157c45083071702156601882b48aaf13c44174493898609bc23d8b6c84df161c2bf846308c205842b785570b860482064c0010192045c1358187098611ea135c42d04d6064c18082f7124109ae261842b0fc2051c0ac8b2714d2248c6a08b350316121c4ad866519e603f45b182f703270b445af40c98986045c5b680c902fa2d0c4918b31028e1e2413587ee81932db42c3857f0fc2051c0ac8b311226064c27f856e805310bc2168587124617cc124820b00f2073a000c42d019209bc01486f1030e05fc0008b3505fa2d7c0ba84b3033217a40b340018276118c230815b02c20bfc25e842d08920bd42ac8001152e314c6268c471792156c242849302ea19940c58ce71181000625e842d08920b645538a9b1542243453d837d090a124c0ba86650cd6062c673862700021952378c0c9005209bc21686f116da0bf40be8b79168605d40cc86f48de3161c2bf846308c205842b785570bdb06cc2e1c26704be224a0afc4b30c4100a6014826e8243161c2bf84610ade242a088c32b096900a6090813b085a161c2bf82ff05fa0bd42b885ed097a238c43282330aba15843788b75170e12144ad866519e6339c02682d9167e29c40af8175165a062c25985c3022200a45be46f188c2058464d82d915a517b62c3857f05fe15c417e81210bda2de437886f582ce0afc4928b808de3057c48c4667859a2e022f6c42f08c2058417e82ff0cce0b644228ad9106607d40f08a630bda2a32333cc991942157c41981f503c22c1c5fe85ed84521fd22f4c111057e2d822accbb105b229da2abc8e718a1048609d82190892161c2bf849b05fe0bf417a8571124e12f437a86f110ca048449a8b6916be2d8c2ad85570ab212144ad86650cce170416c8a6902be2c9c23589070bb5048609d842d08c2056c0b0890d11d611ac01385e9123e05d40c581210bda0c4416c895b090a311a2f4c46b031a121c09085e912b5249e6288b6d02c2239e16c8aa484df09bc4734925861e0442491c42d033509be21685870afe0bfc17a8571022e24840c3817d168605d40cc8b31028e06cc407826f0f1124862c3857f0ae22da45b684bd02fe2cd40bb817503322c9c0a3880f0f120f8c3498806923f2f342ad8bd2923b11e43f1484595b2157c568447b905e09843cd4193885a10ac53a802f1a82064c0cc85f3169e2d0c11a884308f6211248dcb7912330b6453a4913885a10ac53a802f032617cc0da88e2854b019c15248e78b0e15fc17f857111ce244c08b8919097a1f8443281470ac22cb248ccb31028e24563f282690f09244e08b8b6d164e12f40a387e091d72ed42ad8bb891cf)) (q (ReplayFast.packedGroup 6 0xae11087f28003000401585c30066045c21885950b260554030805b0f9e066c066414382ae050c597419b885a248c0cd879d08ca117c168867688cb1e742bf858d0a76119415086930a561e323e7c4310b2a164c5ad817f1666248c06647b792362e7a150c1b10541170e01980470b851a6e5c18adf03ce2d2233bc67716f11a3634682168b8700cc0308001006600ac0aa805309661a6c21685c3124600bc0cd862110621edc1618b7e8d37058408b467782fe2cda0aac1b30fd100ce019802b02aa059c216842b0cee0c3c34d81750ccd1a6e21581670f9e19de216842b0cee189a0aac02b02aa1fa402980330056000421885950b261a6c066c0cd19391e763ce8b9e8fd306c40d387e8826b00ec09a469b8856248c34d820890632e5c0bf8b3c90332e5425e8b968f9f0c3c0cc86668d370c3c333c69b0cce05fc5a082cd16711e760bf8b408f1b05fc5a2469b94ea05fc532419b83362e3c0bf8b3a860b0a2418285348cef12cc0b3812703321884333817f16822cec16f8a648aaf2b2c55c8aac819b03840664461957e2b5c15f8ab48387025c2ca85930b1a03c40e1821680671184000842d085600cc088446180021184216842b0d350df60d3887682b3069c4364155836600aa0a6c32d041100ce2308158805700ac2ab8033029a011c3f0828f10c6089c43187e108fe2d620a6c16b0fc205544318227029905562bf858d02aa19da019c033008e0df2350c59d09da14c21bec557000200ac1be80328d072e540a38b2a86fb1f840d5837d103917a62bf86a086fb12cc42487e10b1a0df443180a30086188423f83b116fe0a9c42b437d80a6161c2c9857f045a1a042e14033800200ac2ab85e9085a10ac0b3822f10c608a410284b5027200cc1be4205845220f40b3811d0432161c0938199040a03cc3cd42058a2e16a4417824d08620a2430b8605040a36940dc8843049602f400b45e98aae00042f487e10356207402984310b2a164c118809301e209cc06680bd0262005a2f4c5570fc206ac40e805300560004031827b09fe0bf42324557800200ac2f485570d0606d42bf858d0fa208942af853b09fe09ea2e1c5950b26028c2e140cd819a0dca378c6f109821e32378cb9f09862e3a33ec6f10cfa29ac15e8a6c8cfb0b2c16b8b708bdb34843ec45e9800200ac2f480470b1a09ac259879d098212f45c6892516fe19f405183b08bd310ac3e784c1097a2e3453985ed02ce0c3c5bf82c116ee117c2f4480d81ee16fa187c30f00760ad22f6c7cf097a29cc13585ed00a612cc21585950b262ddc1608b7f05620ad401d80950b87170c1b947cf973e29d41708b968f3b2e7c2618b8f124a2e041648b968ccf2e7c3338a748f1b12f45c646f194de2dcc1608b7a8d2734e42958ba28d0b06bc40f468396b612f45ac467d836a027e04f87d68c5704c410a4603866617aa104c42d08561a4a06ac67d0d0a180c30d820901aa0a22311c62b0d0503361208d50813f0a9c3ed402b813e00ac23085870afe163441780cd0a76218c11286231881033604f80cc8d37018c0ac869a88c715fc2c68538813f118c04f84c100561184000878d022e1bc4112879c8de316342bf853b0de21e762f48c308f1b11842c6857f0a76157c0d7881f00a6011c2f48062897f06d43e944638002027c015811702c212fc260846108c606bc0ac8219085a10ac25a80550452018c409832d0a2e206c07b82ec8deb03d41764463822e0584230822f035e056440f4385854e0ea2135c1af036a1f3a090c1b50fa100ae04f846108c615fc2c684bd024214ec431826b105e08941c2804700562a521c2c2d9185200ae294802a84d711842c6857f0a76218c0f7c47f0fc10486000809f022e058425e821908c20934216842b045e218c0ac84b500aa018c18e832d10be03dc1e185be813f1184000857f0b1a0484135853b187e027c4318225105d027e1358c3f08c216342bf853b19b210c421781170de2076c0f78c13164201c41c28d99039e08fc2ca85930126027c05646f1912206bc110881104de208a311c4ef09da214444588648b87188c6a8426b822e058456a84610be210b42158159096a0cac1698cc282b3161c2bf85c30bd50486090815908c216342bf853b10c620bc2c3857f044a09ac621469b80aa12d20acc121019b10ac230811702c210b40ac80cd063a1a4e2f586279a8a12d2066c8630b520864000824d0b0e15fc13d856d07ae1e6c07982890c3217142eb8417019a217c05c83ef10b5171e58085c710d516fe2d78d6310d509ae27684ef10ca09ac4284121800204842df8047022d16fe2c684610afe14ec261811702d211e42df45e98b0e15fc2e1c27b05fe15b22dfc5870afe22440d7881f024a09ec41f856d04360bfc619455f836a1f8a23dc54b0d350df6195806284d70ff42b641218002045c26184610b0e15fc090827a82b308bc08b41218ada0bfc476400180020564090826b030e2dac0bf8187085a2f3c0ba81990bd2045a135c00102b20484135837d16d50bb61e182ed08310df61418b58851f15fc2c6854084df0494147426b8afe161c2c684610ade14ec135886510c609bc141855d188109be230826e84d711842c6857f0a760df4135857f08c2163429d837d0982170a1becc1f06fa219c112883286fb1184260855e824304842308b6b030e) (q (ReplayFast.packedGroup 6 0x1f8404a80bb10c607bc1e1822708320bb432885170cfe20f41d3856510a215dc417409f8bd206d40c582af0a2612cc2bf858d0fbe1f5c07b809f01761f6c1db82050ca219046a484bf01b308b469384e10a7502ee2bf858d012a14e426f83ae813f1f7c07b85ad09661f5c0c582af0a2612a400085570936157c0f783c3040a194432686410cfe18c432285bf097e024c1d380bb0aca027c3ed830b0a2a036205dc7df01ee12a425987d9017617622dfc2210cd5144e00081b50a250f1e1f683cc817712b404e83a702f202ec272824d0c9608642df43a7895a12c42c6803306e6085c0e28176811b146404685870b1a190430283a68697079c5a540bb8b1a02740bc833709ca0d2c10b87dd0be60f643ea854b01760f1a2ecc7e30fb6027c0f783bb196917162e18861076e21622e1c3c3077621522cbc59707760ed44294597909a0f0442c457990aa0ef4426457783de13bc299456582f20a6c1a28d1683df11e40f74557820a040c1b945438d06053c2a143a7874e35fc19b81b909cd150e09e8bc08a6f0d1468745338a6e15dc29945138d821b1468b40019aa60002288c57f0b1a2272287c22902d513ce2d386f489e3330464282bf1951125624a8830869b02341a644b58a8e02e42b185d90195125e2788890883f018c028841e869b0a9c28c834c892b05ec0c28be889071f8c0d5881e88db17fc64f82c518fd119604e821686f734dc20b42038a86080c5d081e703ee2d321a9ca7303ca2a2a1a6c63306150c261f482690b8d0b965818b0905c70afc58b42af864a206c2598321108d09ae2ff8c8a8487097c406423b84ca1ea2104c5af1a0a21aa102c5ab0831080e2a18ae2836f165c34d4113904609843c8411184c22032068c0db061502ce68a8556801703440aa826b03562072000c4330166011c21980010166002c08881090226059a0c9c3c302db0c7c4064113830a05ec0cc8112829b008c14f411388562a145f582cd04762f841878be4816b090c078400b886602cc023800a805301e4078401b8c460b8a005c4330166080c1178203022610cc00081090166218c005885f02ce006c1e182190052203200dc31d063e3514424400b8226218c00d8203086602cc09d8001021203e421684490856126c0a68209096a212418e818b036e17d42fc85a90cda059c014830f033202d4005820514f500a612680290325006e0898433085a10ac059813b0002112400d8cdd0bc217dc0b681b68227082418e84330225092613085c6840708242198001021202cc0b18111024e017421984310b2a164c00b806d086610c41a94111885a0824215811082df06bc40d4113800202cc216842b022605b60c584b506563512089c10902ce04ec216842b0226044417a842b061e11240cc80b5097a05b400d8cdd0bba33cc0b78bdf05820bf45ec416f81fa329416082fd190505b65418ac301fa33cc2ee8cdd00460bf455840b585ea112405a8abd15aa0afc17e8ab2816b006c66e85dd19e605b407e80b482db32fc1668ca6822710b421586270212059c22484b3024e188412484bd0405002e243800b092901260118112801733cc20380fd02de05b400580490a920c2431a85790a22144c2ed42499592330c1668cac84770b7c5f542038966062c09d810902ce2b1c0cc812700362f8c3108cdd0bba33cc07e89031979075624384970cca19b467985e719e233720e1c46d03a9048658b81e31811036606d83a881a716346c240d182aa09ac3f040cf817235f42b240b38bd202ca066c0cd159a2af415e8ab2819b033463e82cb1929033616082d7196d02d65f082cd17d502ce05981b1000202cc0aa80b5036605ec0c281830f12202402984310b2a164c06684310b2a161c2c9857f019e1a040178097002e03c41bd80bd100e08ec3fb40cf80c60bf42158923061e2a145ed82c117c102d60aa84b302f606140c18bd112462edc09e81b310121e2405a85870afe15c463783e9101d02d617f846718c502ce2f480010166053c0a585870afe02d40da885f01ee16bc068824d05121e6c30c85d701a6033c445882f01062142069c5870afe0f5c1f3856d0a062142068c5870afe15bc2b884e90a0613fc1eb885110c60efc6d084f2816b0004059813d029606d442f8865035603dc2d7881d0966212405a824d051218642e2879b063e192205ac1ab103a16bc07b88650862161c3cd826907d20a2430b86190c0a175c15c88ab1086035c0588247049206e44918203038620f2059c0010fc202cc6aa80010fc202cc3f28785122a09ec3f0826b09661f5c190857f01e633bc199841d0a1e0fdc1808c4907da174c2eb87d90fba19143488d110a8e02e41b583c6816709ac25987d70b5a1f7c07b80b30f0a170c241864f0cb2175430d80b5049a033c43581eb024102d62c3857f0ade048428182610fb2020c06740b384d612cc3eb87df064603dc2d686c301f210c4224858709361f943c2891507d21924232864d0c9e007c31885d519ba0b9c45585dd0fba036405880b3016a18f4184800d05ca009415783d50fb60d3400b40cf819e034c06845c38b0e15fc1eb83e70bd9120e191841709060f9c28187d88a1f10741f683d71a321f72241c323082e19241eb84830fc911961f486490c5a03420afc2b500ae0672019c1350076057a000c001008e00ca0cdc0bd0a1d) (ReplayFast.packedGroup 6 0x2e404c44ab8986130466c43a5844a0e92014c029002d0c1607982610609128e0398396805b30ac0168c38805316542c980750051122e58e8b9b03c6303a241c023003e2c0a233c5a90511107e27081ce8753015418a43058b520c12088c8190222078c1d4412182422e521dcc3b905aa0b8454b43b9989e0b5c55143ab98d2312c16c8a9e8753302425e8c0a874f2b1464282d919810df61ee88c8861f11bc158424f849e098413187ac854313841dc41c78326071c3bd41938786064a137c3b70f71071e1db876883270eec3b1403580e200d46cc40c781e6098406383a481a7098413187cc813303cc1308d6f074900d622081ce805700d415a400f801e00f4000857f036206cc015804304de12cc25485570c420a840368d1701a602644018421095206c40d984b30ff20a9c1dd8467195102662c680991ad1034e01e84a90b5206cc0d884b30ff2126c18e80d310060eec199880901ee1064328864d0c8218c406840d38086188406940d18a2a0a9c06883a8805700f4007826f09520a840298063000212a42ab803d00da345c0d881b30966163419987f90aae20243c4826519c6064c10c802b0c56071a137c00f0477354c00541c98cce05ec0c28beb17c20b34542416d90160edc402400f801e011c3018001008e003c1d383330b2a161c2c9857f19ca018c0b3805108ea04e2007c16d000200f420f81b3008e155c2c6826f09660eac0cc812704761ddc44b87c31a2e338c00b848301e622340e4800f11a2226c30988ba8477011c029806309620eac187831d0b1a0df40fd821904750df66c2824387860edc45f423b848608ec406416d807a06cc023841f00020df41d3803d0366069c20f887910e2088402383c310da097c121816d063a3514439448380a6011c0318d170afe161c1d582ff0332049c2b88017039209ca20fc001083e07ea23dc18517a1107e2bf8001095208a4023833519ca107a236c29b052a0e5a1dcc2ed07390d0e200847b091102360bf8b3480db06cc0d886d8807b354c036803d0771020e18f82a706861062036c08d007a000424d858d010601b440f88630df21bec25384a3109614dc42c848308da20fc2a88861076e013a236c047074d01b6041857f1af2354c03643438ca63532008c011056901b6041808d007a00042c6881d10be002c02383c3074e20f40368857012a0d0c42d879b105e0d361ee816e80db0f0c37b86f30936013c42484af09560154223806d00c5013e027831f06990e9e11483a68457011c04982290159020e046822b0106154443143a581e60984144408384561544041426b88da09aa041c08d007a002c42883c1008e20bc11280830f3507ee02383a6810713bc2d480f30106098414486170c0219fc0fd85310212145c0b5822910790926081810102c508ae6a9808d10c6217c428879b077e0f9c417816f844a0922064c0c90f1e094c41240c984c2093c3c9409f81ce018a046c03d0afe163425b800b113a15fc0b78d7902de00f434284791aaa027c342808d09de0324115827b0a1209b4639416f807a12dc005857f0b1a22740b7420581ee10620b7c03d02de0c94342848b096e002c0238001074e00f425b800b04520e9428b8219019205bc07a85ab040a194433f82ae891700f41e1816e8773144400543a799ca05aa12bc0b704ae30ba1d2c1af10250d7e24581748617191c34a42af88f214d2115c1af1041036e443825d016e35ea04fc1af102d02360d7881080db0c74046403d813e01b406d84a90dee1bcc01e40db895201b404f805300021bcc37b8d170b1a218c115885704de011c41e8063063a023406d885e811b03dc046422b800212a403686f30dee345c04f84b30b1a011c04c83ab024e005a046c5af04420ee420c808d0ca101b62f4806c82272c4c1af8b0682232c6425e8b1681b70ccc02385ea811b19fc04684e91b1901b604f800101b61bb43778111007b014c25884b30b2a164c023822f074e0ac467180a700da005c093803c822312c425680bb0b1a218408883c10b8614dc427411190c2014c2d686ef0dda16542c9858d04de011c1d5883b023a049c26f851704421e6406a825319c6005c6b5884081b7027c25684b1000215fc2c6855701b60ef41e183b702220e9c2bc86e9045e12fc68b411190a6036429b885881b7062c157809f0002139425980db01ee08143288641074e044c6a4882702221e52089c30b043620aa088c21b0221036e02380f7040a193431886510c8212cc02983a70b56161c11588350f2220dc08980630cf60a9c17a80db074a364c17f8337079a20e2115c125045633940b144e58aae16ac0c582af013e12b425884b3000216542c385930b1a03dc10286510c8219fc27284df10961bec06c80471a920eac42c81270132005a272c55700a61394220826f107e011c23c8ce301e20eac0938017013201dc03c883709ce13a46d144e5888e09bc37244df88f216fa25fc4fb0a790eae6728166874f0254023822f01590e1614d829707550c2e3cb811110550bb6083829b09ca111a06cc6f90df6111a05dc6ed0dde111a04fc4a9013e000405d85e910bd02ee2ab84a90dee345c25988490afe126c2c6831f0b5e03dc05d8857076e0a9c20c86510c9a19043188d49061620f406d83850a2a036443140bb81ee16bc25984a910920c7c2ab86f71a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4522d5c29516e603e414d8c8d0532320414b8c79054e0a2c2b58c4b192a07c422b84850e521c9408a833d0552299a2d2c015072602222c8c5db090a3252286c2bf199113465bd84a7857e2e52153c4f9052a0a5c1538b7316f60aec0308b8a875b0a6414d8755037a0f343ae857b083a1152153c591054e13e42d28295052e0eb426884a7058a018427844d189f2011c2d2844108620a5414c829b09a232046468c93078a054436886d5072e06f41e68d130a0d134622e8023053e052c6d443ad852a0a5c14d8c79196232d422e802306ca054426842a78b2213e42208431052a0a5c14c829b014a0e641538c7919622c2431783650cae1d5465c83f50a190a9e14b829b09f2028c1d68295014a0e6415384a7057e32341b48b02854f011c3688753054e1d1c2148d3b0a85169614a8595852e00b22c8c295052e324465982bf19a107d6220843106b614341b6407d80fa07d22c5cbed03ca30f22b0c4f9052a149661380a516050d8e00a829505360d6c04483628a3f0054044451d88ae325227fc29905362e141e28b9089f30a5414b80b289ab1b4c15386ce899706bc397437788ba33721b6c29505360ddc64b8b1b06da3332194c73f02f21daa189c329052e0a64189446586560ea21f7c45908ca1afa09ec3ef0379049609e812489831ce40bc8762894f0a5414d8cd119920d946494487890e1dec2d5877e890f16942d3877688cb11943be446d8d5605e435943cf85320a6c1e783cd01c2161c2ba446587ba1dd20dec299053606f222cc45907c60fa43b644598d6e0f6c35a445588aa0fac1f4875688ab1ac41f286b685d716ec1754331866210ea1c2c51d0709112e280846c87eb0a6414d854d07e910a625982970532016418d4423852e0a6c1fcc09507590f4e14d83bd07820ed43bd81950ec50f2614a829b198e32441b68b148627129c189432f8e6a05e43a9424f845a35ca03ec26900f907d603e824f10fd07860f0880b07821ff20f0c3c3077a1ffa09ac13500620784029838283c335dc2e481350066184c4528297065d077e0ef81f30249077e0ef8ae503c22b6a0efc1df03ea2d42197c32f1a050e0e6c1862103450cbe14080770b7d0abe11285c6826b0abc09a8d5306f10abe030838282870abc0a1832e8707002c2db84cb094e15921bcc00b001e08d2107cb1b15c2079457540b5841e02d21b5c51f1b3503f646c85ef01f90d8e5b98b9106da2b8219bc4f909fe111a197c2af164a051c5ac42af829e16520abc15702962e5211ac0530345075602a84a7065e33d20cac0950a3a0eba0c0c52508c905c61fc85b5083904f60f281f303ee2b9a092c12503c607c45fc412595fa0774577411f824a068a07dc51f0bd1038e28a83bb055d01362f7804c819f0f8c0674073948a038c4a18905130601cc0ca800905fa287c0c08457027a063426081d481c701cc675819480fb093c4aa4073948a09f413f8073148e01f449489a280fb01cc52380fb01c633cc2ee890513061154011818100fa0452071c073148e038c07dc11b1285038e482898303021154011807d022a1784188829d021200640398a47093206042aa896713a208d42b08171009a28f45188a15079221a203ec29d0212006448289830302008c22a80e904fa03b407181dd03ae27442f68277023e15542fc8cdc80e701f41b58a310706245c039835b011101f603e8905130501f603e8337146101f603e89a309aa121c22a828d001203ec13e8a4108d6112c214861f0bfa0a7c676827313a10cde1bc8943066e0d8c672437984fa09fc0c0845903ee079448b8d8913450d8e0748591075e10ac52082d911e60afc4ac8a0284ab10346b241bf80d606fa0cac90513e225ec0ca817f04aa17344e54255850209f440a858b0b06093412a8235104226541e9856e8227044c58c8c9506da332a089c11306f20d8c64740bf8a02108a03fc0bf00fd184e09a80590271183607a8d1c8c0f0fdc20d44678ac635642334605817e005a1d9c313062a163407383b28c0703046a543f587ea0f322ffc5b3099517e62438baa8bef054410941bf89b606fa23bc0430159082607b8208827300ec23b4037806e04e22facbd517b20b3453e447788ee0ad20dbc203059206da24bc4970eba1e0c2778730892f125c3ad84ed0e45125e27584968be7153c12545ed938226fc078409d8a4a02722f4c22d0d1516c62d8856c8bb313e421143b18a3a0ec2239c4730b31170e6bb81a309660c3a2dcc5b9083916b62d688908b7f369c00b8d3d005e068a2d6c47f08f21fba2cac13d02962eb22bccd5f042d10ee14c82950605004621d8010805710dc015457787fa15ca04ec09d0cba340c09a868c8ae3046400345378b721082289ccd5059a32e226fc51309bd14861ec863e88e3148429b413588ee04d2019c47100650af615e8c770592321a15ec2d5057a32aa2b2c0310c41157e15e82d5059e32aa29ec3cb018514d610f82271131144e0d581b510ed0ee63f182210fa50eae1dc83aa8a230b641608cba86eb0d8c1ba8cce8a13135427a44e789ca1d6c1da876889cb0eec1e0875289bf20240d787e6897f12fc0da81ab0e2912fe36c81af0d8d08e604f8d7500c61294015416d82da0eec1e18800843b338c0564029820e00a2103c6b907ba1dba06bc517043a06ec34c86070c1a081c06b8238896f) (ReplayFast.packedGroup 6 0xa5414d80d5038e0f5c1cb41c780d6076c0d387110e020abc38c40d5801e110421885070382071c0ed81b101a9076e0358441086210fc21c80bb0dc20abc06c41c7887e0a6414d83d708b2180c0bb83ce81ab01ac06a88910e5a1b2c2e38053023e088438f40d580d603542e3822504361b6c39e8053023d03562d1806b0ef61b5c0a5822500a608d408f86a1023a035439c41c1852a0a6c1fb8396814f011c05340838942020a0ddc29708520c6425f41b9808e0cd41634193829601ac0c9847906a1052e14b829b0a2a145c260413d880a100c3af410d866610ea07fc2970532119206dc29705361ccc0bc87488197145c19440b9852e0a6c28a851708d90266035800d018a1252035c42301320a5414d80ff021a16e435b80b9072e0e6406d84e901021cb43be826d027a0fbc3b680cb0bae1a44035413d81fe026408685b90172036c3be86b70e5a09b414d8295073202041cb84e90882005414c8603079a1d140e88d270e7206ec44386090c0207e410c8d12817303fc04c810d0b721d5c1da80b8821b043427340ff876e02e206dc099089502e604c829505320a6c35980b90ea60e5c1cc84e901021c9407f876301ea04f4280876b07d2168413684b50ebe180c3a1852f01b6349c0dd8736827b02e43a9810d838e03fe14d8099052a0e5c22084310b7205c428340b98d660264220843105320a6c1ad83bd0ec610742dc859b0af616d40798769079a1dac282875f04d20fac27583750969026604c82ff0991026621180ff076e04343bb8099036a1b5a04cc10d07a61d5c396877707ae0ff41f886b70efa1db42cf80b9013208ac0dc410d83ea108c07f83d702961af41f683fb07ee1dcc3c1875b017203cc19c82691a8d042e35b82b90e8903fe1eb8725027a1d8c2d780ff03b61da411286b3047a02640e0876a81ff04f43b1872507ae03fc085873704120984359410b845a0dac08640ff8ec61c941eb8441002a0a6414d876b04c6042c3a482090e6e349c0e886030ebe1acc07f83fe8413042c3a4821b063e082209ec72503ea0f5c3b485a9044a0a0c09e86b3096e1d7a141c76907ae1dac359823d84c613b411285a905320a6c079809908ce02c405c854507aa1d7a0fac2ff0a6d076e3a983bf0ed1075602a831a838302e41f9875e8373086c39c41af85b631ea0c9c49d093e1d2c21487108297108c0c983f709c904361e98752821710a4385829903aa06bc3b240ff863e09a42d780f501720dec20b80810c9e34a433a84e900d5032e07980b9019501ae2a385a30ac5012e38f81790e49007e011845d0095000e06282950006042c00f806b16ae309c22e8023029501ae27c806b052a0a6c39180a5073101ae27c80a5052a0a6c07f83c906d20dfc646401f803e01ac27c810d00d6042c27c80a51a521c8a086c0a506d9007e00f806b852a000c2ca401f89f201ac052810d003e06e2035c29500d6114422e8c92803f031414a8021003e2dca0dcc295052e0a6c0dc856b03ea01ac0e08cb10a1a32320e0c10b001a0a540c28c95053e031427c84390c3e18a42fd85e7037e01240fe88fb0a8506e60dc80c516ce00340c38b96837300340c1800d030a31aa086c29716120a541718b028217000c0dc8295052e01ac0f181e5021604342d282e4821b13e42c580a51635042e03581e3001a0434085800301fe0a0c0a5c29505320a6c6138c35185a30dc612804a81ff0a5414c829b16060e645878b11162a0f141b283ac8097012c312406b818a0a5c5bd8295094e2dca001c0c5052a0a6414d81db00d607640eb8ae116e62e145c88b9906c616945c984ff0c4a000c5cb406b80d606c4006404988ba0122035c0ff001a06cc062829709a2003421f829b08ba05ec02485dd0bbe17ec2e081c119922f9c03584db0295070621f829705360afc2408cb117ba1094035814b82ee08cc0e040ff818a00341458295052e0a6c63c8c8d16e601ac26d814b192605ec0d9846908a22f5c24080ff0cc1052e14a80c502962dca0edc1db09d2086429f8890822b087c38240fd889e12f407e400d801a03162188ce4801b0a9c00680c505fe0452062c2970189045614b8ca9057e3302089c4f1018b0aec1688cb4801b0314006835b0a3d03161538295052e31e414c8c81053632345b9800d018a120c1b6835b088210c414582950536142c1c281130e4a0aa419d8484818b0d6c14a851f16060db40fa81f10ad6312a006c29516e613e411e800d03ae078c292400d852a2dcc28e829b052a323411e806b09b62dcc07c829919020a5c63c828b0522120c08a85dd0c72031419f82a9055600342ed4291852a0a6c646823d09b62dcc07c829919020a5c63c828b0506309c649846902a2043c2c885dc8507029427c423d852a2dcc14d8c8d0532320414b8c7905162fec19e8c9705d208f40f68560847b0a54145829718f20a64640829b191a2dcc5fd833d192e0ba4269845b01f2110400a81cf03a205e4119872505520a445eb829508822fec00a81d1047a312c141856085d3134c22d80f9003e187403485dd0bce18e419f834105520aac2de800d85d2003219ec295054e16945818b730906110400a8431052e0a6414d81cf03a205e430185ab04e20cf40f5822d184d0cf614d82990c060a546468c81052e31e414587290e4a0cf41548c95090b03e422b848514ce)) (q (ReplayFast.packedGroup 6 0x1bb405d80cb0802041c08280b51a66004c08081030d46013c07b85af016e2e945e181910116037430c828904320312045c1070206022c10086e304520842065c0bb020e041405a8d330dcd02d605a80bb834e004a05ac6fd016a09a435140b58106032c117844308661b7c28380bb0169032e04181030202031602381628173004c0808103020a02e205ac0130206041405a40bb811a004c0808103020a079405ccb35031a2c9a05acbb9031a2f4a046c013020e040c0828bc3031a2e9a041c6790027155c009406b8be609ca027c04f0d46094c373404f84a2099435640138172020c02780b5002609e2027c0b900d6355438785af011a175430a804f051102366aa870f0d4a020c035808c817303cc35240b58e361c3436e80b50922354c38940b58b4601ac06786a4811b0b9c386801304e5020e03586dd020a020c0bd847a81070404082806d811a2db2035c6dd04be1bfa027c6ff0206089410d871701f61c0a009c0c10025012e0bf813e805b1a9c39583dd0e4d00561f083eb07ce231a009c107020a154c125400d801a2a5c1668c4e801b0b0415f8aa28007047c0d9802d088200540e7804b0a4e01ac001800d010608bc5f6400d80d600b4027801300da0032009c04b002610e409b806b052e0a6c18c8cff03561c1438385510e2203dc2d7831f0832194432081951a921c2a027c013005a10e409b86d90d9a33fc363829706321b3c250804b00d60a6c0ca85510da6013c36b402d809608b414b808300d60a540164083850e0a14025806b053602e40dd80b5097e06542a880bb0da61b3c36b80830d8d02ee05c80b51a76012c07d81ab022902d605c81bb00960a6c0ca805305020864025852700d610fc14b80c50006055c14784d51a6a068c0bb8a0517fe02d422240b9843210c40fd409985b22f7a025c0b90132012c05d8776813303fc02581b900d60a5414b81c109e1012e21f8335009612a40ba8098809717fc02540b99aaa012e025844108620354282806b002a02241b6404b81aa012c07f87468097036406a875d0196012c24e84a10eb20bac384404b81aa0a6c14c804b0e82180c3aa85470806038c2ce80b900d6197c321863701a2108c3a940cb81aa1d7414d829900961d04301875501c60364035875707b6032c32c861b03ea1c8a06cc0d5092e110421880d50a0a076a065c5a7082502ee2208431087e10e40d980ba8097036407180d501961ac427584410862012c2828233002a0a5414d80890d52096408540d98196012c35f40cb81b2012c07180cb0efa03d403585a701aa1d740a584150c9e175412b87308197038c02580d901b616a406540db85320a6c2a2854b078e1dd2065c0e30096036406a875d0296032c14b8299053604343a8842906260c9c177871d0f020ecc09e8775093e036c3b5410d81c6012c06c80d50eba052c065810d0f020cc41f6877502de0bac38e416f880e128432f861102dd043620380e30096036406a875d0296032c24e865f0c2204341f6877502df19c4211876a82970f5c1f3810d0ef9036606a80d907ae043422a40d984ba038c2ce85490096035403580d90172125c39185630d1e19fc112853081b30354220843100961414071825d09d608cc14a829b01b2042e13b8c6680970fd46aa804a81b70c2c33840b981c6035414b829b038d012e071806b009602e43b6800d0b4e01ac14a8299066a0c0c35a83d7016e096c30640b980960cd407180b90296152c20185b304660a5414c830307ae16a408585d31a7e196a05cc0b900d6038c06a86b107ba05bc39140b987b2038c2a584030b6601ac06d80b90b4e2c04326865b0936131a06dc3d901c601ac0fc864f0baa0ae2025c0e301aa0a5c14d804b0eb21ddc3b8852107b21d940bc873b00d608842e382510ded012e02581b30dd5012e2a5804b0806121c07180d50eae064c277872c8097121c07180d500d603fc025849d0e8e14841ec80db04422c0432884b90ca9012e24380e301aa0a5c14d804b037a071e28a8517065d06f603583430d61012e24381bd0646152c20180e300d60f64209864d0c9e196c2ea80b901ea095c02541c180d6018427c41bd81fe038c06a806b0e8e148406d851706861aba08fc06b0019038e06a84410862142c06a875b00d60db406cc51f01ab10fc218844101c610e406c806b01c603540b8877b038e16bc10286510c82108c3b481b1034e003c36d871903aa014c08f874f1a921cf2071c0e30412070421180d5037a1d7c03586b3069a1c92104c17101a9070607184230ec5038e06a80e3063a07020dcc31f064a1d32071c0e301aa05c439682250a2a01ac14a82970d6e0c1423c847f0eee06e436b40e381aa0824354806b0b4e0814328867f01aa089407186bb0b66003c263420980d6169c10286590c3606f410483a50e51082603585a7040a193431886510c820f740b782090e0210a439080d1093a1cbc19a81c0841303dc2d3806b052e020c39083190995075614b829903a907e62d38488837b0fcc0de41c1852a0a641fe830281970a5c14d85150195035606a8783088210c4283873100d6089427c800d0382097c13d8c1a83eb098c112886a83b70c7414a829704d5071e14b8299063a0c7c1d4874e80970a5c14d85150a2e012a06ac0d504c6099c37041c1852a0a6c052839c81ab110421885070382) (ReplayFast.packedGroup 6 0x52e0c2817b03062f420a4c071002d051e5aa82c916ad03ce07983d08283115c2e74125824a224209ec13d0642074a09ec883064a2202096c13d0fe206d4449412587860eec442410b8fa206d44174109803e15b44b340f9841e07dc0f18c0c81eb078c0f58bec81e30edc41540ef857a13c2075c27f01260052072c27b048902d60298014812304940858adc810b0bf4631403984461fac1108890800b001401c4081800a03d201bc005006d01de002866880cb001403b4049800a11d2011c0050d01008600284ce803f00142cc4015800a03c2003c00500720ad2002c40f081a00541b78007000a0a7446d8a04800f001c16a8005800a18ec180802113d1005630780050c76007c00a88e9000e0bec16d88f08043001c16a8160803f0b84003401585aa001a002c08101d6242402480810b1e03ac0118571023a0854003802108a203e4002801506b61034414839506aa337c4d989bd13220a340a6801f09b6187c0ff89b6809302042c780eb004615c408e8215000e00840a08015009220a40a9839519be04b4296889103ae0b544cb40498102163c07580230ae2047410a800700420504228801506b6084c0f585cf0bca019461d8293055a13840a5402380460214010801507ae1034205804903da075c04889ae8093001c010802302a202142c780810b0214ec228801506b601246da89f680470214003802108a2020400a835b13662724011814d0c52179c05a8991029e25ca05ac01507ae1034205809189ae0e5a042c0210212021404089c9000e164c2c082fd137613140c7408581ca20a400a80b5114a001c010845106b605440f580911172173c2f180690cde021429584f70ab60522072c0b5114a163c04085810a76008400386971122163c04085810a760e2c003869701ca07b404240e5810203bc07580e5136a26f42f682f702c626da05ac58f0102160429d8021016a001c472890103da36d2010c0210722020407580aa810b284400382fd058a28ba010c0211272051c00a808101d60e540554021816a001c0428021035205ba042c007016a02140b7c8df114a0afc49e408583520e44003844f002a0d6c14f86290ba20a7404083d702360e7c3d78d25114a021415f899a810b020400a835b00ce02140ec81e7139102d601f80b482a7020443e413d827a0fa41ed87a482970d8403281cf055904b600a835b13d2269422e81d7009102d646a8081816a020208cc2a519ee052a05ac11d0ae102060a98081128a02040a980b5114a24f41648006816b054c04080b5002a03ac0968119127104b60a98081128a0b5c46f40818102001a08cc395015102060c9808102320b6c164812d114a0bf44ff411982320bf4510411985be0b140c44081832604640a081530102114400a835b07ae0e640b087af00920b540b74193816a0054414839510ba058416c82d5031306ac47a416190ba103420789e913be0b841b788e88297116c0f285088293103420589ad09ae28e2087c1f30312043c2f185e10cde0c4427a84270d1101260a68d4f0091051e4a7800707ae164c2c485810812102c17e89410ada13144a5855b097623e205ac69f000e054c05a819311de072c05a8193000e05240a3806102ce23fc0c2816111f905261eb830310de052426188d70296252c0bd898a8327001c1eb85890b021a7c17e856d031e25045158185097a156c432418f85fa03bc2618063114a235c0a582c5141d052e2c0858907ae15b4204840b030a156c46e83d70b1216042b6894b097a156c3e540b5800e052c4a780b513ee1a7c17e8a2f14b612ac0c288d6816b053c00a835b029a18a42f380b5030a296a0b0c2d913e5054e075815302c223da0a9cd0902a505e623c847d0f15054e1eb8391002a34b41d04149916e278a00ac0150ae205240a9811d01d602a41c881668293001c07588f7029100560cd8193000e063c00a817910ba06ae4528a04833715c400381470b02163c2a0822f02a5064e00a8409081622a20c8c2271129054e00a8409081606420a4c11d02a6052446f41918f0e1ff41ee87fa802b00546ad819106ca0d744f44191802a13640c789e706e228ca0c7cd5b002b00541eb85890b0215b200ac015031e1ed200ac409081600540c883d907be1f1a0c8c40b081200543e083e50f75063e204840b031e0bcc3d8418f8812102c1f483e3114d05e6204840d07860eec451416f934a078c4a24163881a102c1e283a282af04f4447414b889a11444a7413f87fa1404695413d8f4e0f8c444411f820e040c1148d30822b032c05440398072182a086c48d02e9042e5b781e7168d03fe18b813881f7367417c860281ef16342bf853a81eb11bc239400380060cda079c0030c09038e001821c8053000c01440dd8006066a06dc003070103660018d6881af000c6cc40d58006362a068c0031a2d033e0018686812f000c04b40cb8006338a00bc003002d03160018446817706ac00940b981720f0c1db876681731de41dd8760810710bc041401f86ca007a05bc24d03bd02d60118376812311442fb408d812211da045c51b0bb1020e21b82a0806b041c01a405580aa33d2027c04f1aaa02d2027c083009e05f40bd80b8809f004c041818f020e041405a8d330202040c37386ed080219e402785af011a08dc0238163045208bc37186df01ae1be2041c0830176))) (q (q (ReplayFast.packedGroup 6 0x59c114896c80572f1c09c80cf005606720aac15502e605e416a82e1155505e60b98c8705ae2b1a0bac3871a1d05ce16e82cf05b62ac20b7c1951a0608c200fc095075e15f42c2858d003d05ae3fa81cf011e02a203dc07b0a790596230851118fe0b3464f416387c62312062c4fd0a060312086cbe7021a2f5a069c12501a6012a0acc15903c1026604c83b882bb11f44314015802a073a0adc0af02b614fc056808f02ba048c044415d809e038a0adc15b1aa6372c34e808d015a024c0d0837882b70414071415983220ef429a40f5896603d20aac3a702aa2b2c1688aac82ab0b7c1698c92829b29bc1668b7a81eb01640d2406981ea2bc2033c06700d2301205bcc07162a078c5c94091816e024207ec0fd16d501d600080748297354c005803d046901d600986c1035a1bca00ac075002904fe5798b5903c62fba09bc03d1a6a002a02ac36f12b212bc02a41338b0a15ec29c412982f21f2423f8788805f2a3c017813300a6068207ec0fd03e2077457640fd97ea078c57c4029882200a2064c00101f9022e04580c881df097c077408b84be022a011c1970045020e21e8082819f155c06740b5850202d201ec001007901e61e1882c8097012c13182690f4d012e3e38261111d005603c8014804f009c235804a824f133457a8b6703c62fc208ec1b701b9034e1e180d281ef017c00a401f81ee007a058c0ef0161044e06b86628137026c41940b1816220b2084c67d029a07c4006408181020ef41e0886081df098c0b240e5953e31a416f8c5c81a301941ab40c7817a0362058c83306121e3a035c06b04f50266113821f107d020642983c3109d001604080048007000c00b409784be099c3d5408b84a209943d1404584fe025c00b801500f2085a01cc0ef0072044c63c82c5192500e62af82c3035d00de1118039044e2242019c131002d00a647c83e907b61ef2004c3330c0d000e0658044800300040018d5302a900060238000800f05d42168ce48003354c0004005800a0ada000c08b19d60004014808b0236058c00380df1aea0cac17f8d2b04e6090411f80990272085a000c08b19d600a4045811b02c6000c0aa800902d208640198ce50002001c05880df1aea09cc17f854f1a5604242cd88af0366069c06387a0800f00a404580030b9a33942168175013210ac01b832b000d00de045800319ca10b40ba8099085603ea004c003005204744b68009006e0262045c00302aa059c287811d0012000c014896d039200de0ba8173086a090401b4023920a008a042c05d002900ce0d98158804705d421a80368007000c01980850316004c0148d3506e615fc2c38001001e008c068808b01c900ce04280031a6a0dcc019814b1a5a0262072c275038a039205fc13f017d03e600282b28093012409b40f784aa148c06240dd841e03e41a58b988007037404280f70005026604c817f019903de0ae819f00023392001c085005209ec0938169025234d40c58013001e12b400180f6824f0374042815b024e067a042c0850051058e13d802882c30bf404f4151915a22cc1f487b2829f1f341f287c4829b05345828a6105822c2a0a6c14d05b20afc52f414d94ba0b3457f40dd808e03720a5cbc70272072206ec0dd02d6049e117800e81bb00a469a80858316004c1398241029501b61208272805300a408b802919ca10b4093817519d6053406e806d010a0b44030834e829b05f40c38beb17b60b4416c834f00c22a12093c02919ca0004216804f046a34d40938177002e02f40a5c281019602d207fc0ed00c503ee03180ed04710216042806d01fe0b6407d410d85b22a0204cc5f5021a026453f410d857e0b0454140ff829a31c2006c00d0296311207dc17f179d03765e7817f18e10216552817f14f501b65e4817f18a1011605e8014805300a4042806105fa01140c3816116bd011601482fd00c202143db4029821a03fc6c180fb02a2021402981a30aca00a40b78b6a8053021407f810d00a6068c0008cff096201b46a880fb00521bc46c18587008a15940a8818701ba2e041838b8881ff04340a8808501fe061c5b582d1058a053a07fcb9f05a20b145bc80ff170105460428b65030e2e3a07dc08501f5053e5af80ff16c103ee07d818702a22daa07dca75171e0b7c5cf4045891a0bc402283cb091a346c02282ed048d01b6042816300d903760d887f8808b123468d80fb05e100c60188139070500a62c3804f008a03740148246810b06140c1810d031631c40a7845102f6360c5db846b00a6068c0078527031e339c33084810312130c0428c50831f23040e18aa50aca31620bdc183030a31c40bd8bd1021a065c0cc818918a20bf40c48c5118c60b1462c813905ee33d20c4c2d105b2318c0308aa481ff0bdc07f414b98ae0b6454c410d829604340c48187031e0bf43db418f829606240c38b9f021a29d416f8b8e8313052c5b5810d14d2062417e82d916bd06260a58b6b02a204360a5818902fa061c5a18175086a0d7c0868b9f00c201545c78559058a2e020c4c14b16da05fc59a8175086a0d7c0868b6b00c201545b2855902df0b145b0416382fa061c5a1416196d60b645344153814600520a8cb6505be29a20a5c1850306052c0308c71154a0bf40a6c2d918a1052e0c28183029604341af817518c631c402a843505be0b14552855918b1) (ReplayFast.packedGroup 6 0x24006401d80120074117800f009e001406a802502760d6c0b3803b07f20e3433e80cd0756043c0b24025812200860bd80b2803b08bc00780051b3e002400e400d99ca10ac00680fb058d0036672842b02360cac2bb82b100aa003200ec2191aa6059c6bb82c702120c740008891105620bc416878f1046146423c84f2801f003c0238061000a005a007c00f02b6003c00dc24901c5005e09a8038801f003c0708051002e00d403f80d4802f003c07680e700b6367c07080f900ba0014163400f801e011c13d83fd002d003e007806305fe005e118827b04e6048c00d400f807e0024043800506b604ec117827b04e617342aa83fd0466008403680c1001e040408d8ce519f2005c031802505ea11240008027003a00a416a8a8315aa01345614029821a2b0453c8acb159a0634064401d803a0a7c1868040804f00046a9802700520b845598aaf156a12f4294817f10bd00a622485f1190601345ec4027992604345568c95004e2eea007c03f04f60ff400780290b9a0084036802b02cd01360268498805336141fc838d1a55003e01f82730b9a0084060827b07fa0014007811b19ca10bc02c400f807e09cc2e6802100da021c032827b0a9e08bc004800500c60bd404881670206005c097800f016600a4092403f84e609ec0028d0b007e17cc082811480af015c067400f818a003c24740919aee059a033c06702ea15ca047c0470475023604b809a810704f42d6808b18c101fe082806a80fb124c0f7815c80d3031c00a814a80cf15f42c28d67072615ba02ac0d302c501266bb81a501ea0c3a01fc0a90126020c0b5403384e6090405e823f006615e2002cd53000a00fc0238075008603546a980470156011603a80ca807f00140b080ac805300fc0144005800a021c05282fd00c6035c027810500a205246ba806a807f011402a82cb009100a60af8029007e2e52014c02903ca2a241668bfe80cb09f4083823f01ae008202ac35315ad01265bf8cbb03ca3002022c2c905c200a454381e5157d00fe0f28c08806f354c2f5800a8053053417082c914d900160028d43128d006e2a785b0800b0c040024015808e347c017843502ed0016022804f008e0054002839b046207f4014803f003500a61a380d8803700141cd804f0052011c696801b012200246a9812d006d011613d8047002a00141cd823111c207f401f8345068e01140c0810301b1011608381d1047e044a01fc1710aaa011c696800507360d6c6a9801b006e00fc2d6812519aa2c5c5ca8119181100fe00d80471aa6037410180b9016e00a403340379a5a354c0228125024205b2016c1350239006e083802909ad0056002839b002a013c0218db30052016c0a9801b00ca030a014c34901b1006e02d8002802b001409985b104f500161ca8015000a006c055400580520e5400a80090156024c04a808f01d2037c0578047011a354c684841f006e09ec2b4856700920014016813f028e050c0b68068805b16b40928c3880530e5400a80ab0a0209ec00dc04f01950056016838f07120e546a9801b045e13ec11681950b7234b405d80a3008600fc03f804f00520bf402d82f701de01540018015039a049c07e807d0592315200ac9d315ee00540a2407d82720b6c02580fc807f02ec02180a3003608bc1c785b907120654116802d1aa600fc0918029025a0bf402d82f702e6000c09e807c80530e3c1c48d9d09c600a205dc39500fe013c08a407f8246006a01fc0bb0d9100a61c4839500fe036200dc39501d600b422f850708e20e3c1c48395001234b46a9845f0a0e13742218271043213a414e8111007e010c079801b024a05b40148121891602dc23e82428053054446183bb117a07a445a401b808a054400d8157024211fc6c8401b803600a2088c45f0a0e110c08a402d872a00b4075c0471a86011c4a340b782da11f40944045816e16b4668402d9a5a1404075802d02e20e241ca823102de024c054804302f608c46a981410222041c105820d008a014c26f41119aa60484088880908fe233a0a0c88d036a1fb2094c8bb0776233a075c38f0712153417b83cc805b05c427e8501071e0e241ca835b0059019e1e1817c805b117c6a9802d06ce010c023823102de07f409480eb0b5a049458b8cc9172a302403383610b9606fa075c0eb016e122c12184bd02f104a611881070416083402d804480370c9423c801b0a6503ae075812907860442094c17d022103ae0bf83c3024211fc09483dd100d00b622f8d431a1602a4075808f039e08c409d8ce5005a060c05b8b151726334c03381408307367c0bdc0010b8900b60c1817b005a04520c1cd53040e04520bfc37d0f9105ee22f8ce5000205ea0bec79f07ba09ba0bdcd9f0b8a04420bccb9d163e078c608409784ca025a0a2cb6903c62fca013c145004d043e2ae810e804703840114149820e0522001c27d0005009e25e8026821f114c087415182a21f143e683db0f7d058e0588163012d05460a883e907ba23320b1c2650161039607282db05ba2a8a03ec07d18bd053e62f8163029d05ce67a8315095e0ada0b1cc5d18c214a4632415f8a262b3a09cc325005103e625280f8805700ac4b64059872e058c1ac402b978e00aa02bc5c300ae0164159402b805604e4215815e82c7128c1d0415182c6234a0a7c151029e0f9c1f588d2819f)) (q (ReplayFast.packedGroup 4 0x2c151830108be106c2b9800d01ca053a005c00502a9001e1158003004201b400580a100ee02d4011800702cd0086001800b011201c4037806a8017001404f80a8800b354c0028281004200141408d530016001407480ad00e6000c1178333000300040404021808e002a00dc53f000201f42cb8099187100160308005001f006c0ad4005801e008405180f7014a001402780c70002009c1278024804f017c0018d53046201f401380810b2e0cb404e80310cb9009e0458c68804b354c03a8068800b01b4002402180ba000c03b800f0152354c022400f85fa0ccc001805d00ee011c0078d9f00ae08bc010400f80ee040408a40098006036c06840059aa604da001c0050006018400e40038012354c03a8009004a000c00780d4804b002400180931b3e09fc002814b1aee045c6a982c7000200f4005805d010a15d403681090215003e6a9814b0262002a004c003012608a4053811f01aa04ac0b440038012016c021800f009e009c0018024804f0024023802f0295009600a8672803b011c00b4009801e013c00480e2801b03bc0464009801202540068231076217240a54009801200340078005046208641d580bf01de058c025800101e10036007822f003a046c10c8005001a367c03383ab01de0004004889100f202c2006c219000a) (q (ReplayFast.packedGroup 3 0xc05280011b6634246ad8018800300140038583084201cc00180008013001407f8007800e000c004805b00ed002600380470012000c6a980ab012a024c0058d5b0035002600380a3008e0014001800d0316014c05a8013018e003c116800900720a8c215842d08be347c23181770349003e003800d0316004c05180b5018e014c0238117014a00140018d531aa2005c6ab801504160a8c180803308be106c01680828013062c00980a3016a031c0298047000a002418b8d1b00f605bc024400d811e001a004c55908560dbc2ac8011086a10dc004801e8017001400e8007801e001c0028036800f0014001822f000e) (ReplayFast.packedGroup 1 0x280070b061084039827f0006002402380011b7a05644e182db137100060048047000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18764 : (runProg 6 (evenMask 217) (s18764,get4 s18764 0) p18764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u72 (R u70 Z277 70) 72) 102)
  have u66 := (R u102 (R u72 (R u70 Z286 70) 72) 102)
  have u78 := (R u102 (R u72 (R u70 Z288 70) 72) 102)
  have u86 := (R u102 (R u72 (R u70 Z289 70) 72) 102)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s18764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5299,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1355,Z6580,Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7602 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3566⟩,⟨⟨Z459,(R Z5562 u90 90),Z459,Z459⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6788 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2669,(R Z7743 u108 108),Z2669,Z2669⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6028,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z7131,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,Z3003,(R Z4316 u90 90)⟩,⟨⟨Z1083,Z6318,Z1083,Z1083⟩,⟨Z2155,(R Z7263 u118 118),Z2155,Z2155⟩,(R u127 Z3251 127),Z4728⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5326 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z1401 32),(R Z6636 u108 108),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R Z2505 u80 80) u108 108),(R Z7641 u118 118),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3633⟩,⟨⟨(R u76 Z594 76),Z5836,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u102 Z1755 102),Z6835,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z2826 63),(R Z7768 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3886⟩,⟨⟨Z940,(R Z6162 u118 118),Z940,Z940⟩,⟨(R u36 Z2036 36),(R (R Z7170 u116 116) u118 118),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3056 127),(R Z4392 u90 90)⟩,⟨⟨(R Z1179 u88 88),Z6428,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2188 u108 108),(R Z7291 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u63 Z3267 63),(R Z5099 u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R Z5359 u86 86),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1481,(R (R Z6678 u108 108) u116 116),Z1481,Z1481⟩,⟨(R u113 Z2537 113),(R Z7686 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3719⟩,⟨⟨(R u79 Z660 79),Z5861,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1822 36),(R Z6858 u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u24 Z2875 24),(R (R Z7824 u108 108) u116 116),(R u24 Z2875 24),(R u24 Z2875 24)⟩,(R Z4190 u86 86)⟩,⟨⟨Z974,Z6208,Z974,Z974⟩,⟨Z2108,(R Z7199 u116 116),Z2108,Z2108⟩,(R (R Z3122 u108 108) u116 116),Z4488⟩,⟨⟨Z1260,(R Z6476 u108 108),Z1260,Z1260⟩,⟨(R u36 Z2256 36),(R (R Z7389 u108 108) u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3320,(R Z5186 u78 78)⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R Z5413 u86 86),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u32 Z1512 32),(R Z6745 u116 116),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2576 113),(R Z7715 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3793⟩,⟨⟨(R u79 Z748 79),Z5966,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1838 36),(R Z7048 u108 108),(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u113 Z2947 113),(R (R Z4260 u86 86) u90 90)⟩,⟨⟨Z1010,Z6264,Z1010,Z1010⟩,⟨Z2139,Z7239,Z2139,Z2139⟩,Z3197,Z4678⟩,⟨⟨Z1295,Z6538,Z1295,Z1295⟩,⟨Z2355,(R Z7459 u118 118),Z2355,Z2355⟩,Z3491,(R Z5205 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5307,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1366 u31 31),(R Z6590 u116 116),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7624 u108 108) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3593⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R Z5577 u90 90),(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6813 u108 108),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2719 49),(R Z7752 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3868⟩,⟨⟨Z864,Z6118,Z864,Z864⟩,⟨Z2001,(R Z7140 u108 108),Z2001,Z2001⟩,(R Z3014 u90 90),Z4344⟩,⟨⟨Z1094,(R Z6342 u118 118),Z1094,Z1094⟩,⟨Z2170,(R Z7270 u118 118),Z2170,Z2170⟩,(R u127 Z3255 127),(R Z5070 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5333 u86 86) u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u76 Z1428 76),(R Z6646 u118 118),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2524 49),Z7651,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z5845,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u36 Z1773 36),Z6839,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u127 Z2841 127),(R Z7777 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R (R Z4136 u78 78) u90 90)⟩,⟨⟨Z950,Z6170,Z950,Z950⟩,⟨(R u102 Z2059 102),Z7181,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3085,(R Z4404 u90 90)⟩,⟨⟨(R u24 Z1186 24),(R Z6440 u116 116),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2214,Z7332,Z2214,Z2214⟩,(R u63 (R u32 Z3271 32) 63),(R (R Z5112 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5394 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1497,(R Z6688 u108 108),Z1497,Z1497⟩,⟨Z2541,Z7690,Z2541,Z2541⟩,Z3739⟩,⟨⟨(R Z693 u6 6),Z5866,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u36 Z1826 36),(R Z6867 u118 118),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z7834 u108 108) u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,(R Z4198 u90 90)⟩,⟨⟨Z980,(R Z6224 u116 116),Z980,Z980⟩,⟨Z2116,Z7218,Z2116,Z2116⟩,(R u63 Z3128 63),Z4628⟩,⟨⟨Z1280,Z6492,Z1280,Z1280⟩,⟨Z2326,Z7434,Z2326,Z2326⟩,Z3352,(R Z5190 u78 78)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5418 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1516 32),Z6753,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2597 49),(R (R Z7724 u108 108) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3813⟩,⟨⟨(R u79 Z752 79),Z5992,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1891,Z7098,Z1891,Z1891⟩,Z2965,(R Z4292 u86 86)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6276 u108 108),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2143,Z7244,Z2143,Z2143⟩,Z3216,Z4688⟩,⟨⟨Z1299,(R Z6552 u108 108),Z1299,Z1299⟩,⟨Z2364,(R (R Z7481 u108 108) u118 118),Z2364,Z2364⟩,Z3498,Z5219⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5313 u86 86) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1388,Z6600,Z1388,Z1388⟩,⟨Z2454,(R Z7628 u118 118),Z2454,Z2454⟩,Z3613⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5584 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6826 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,(R Z7759 u108 108),Z2768,Z2768⟩,Z3878⟩,⟨⟨Z887,Z6132,Z887,Z887⟩,⟨Z2010,(R Z7158 u108 108),Z2010,Z2010⟩,(R u63 Z3019 63),Z4356⟩,⟨⟨(R u24 Z1135 24),Z6404,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2180,(R Z7278 u108 108),Z2180,Z2180⟩,(R u127 Z3259 127),(R (R Z5075 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5338 u86 86) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6654 u108 108),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),(R Z7670 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3680⟩,⟨⟨Z618,Z5851,Z618,Z618⟩,⟨(R Z1812 u100 100),(R Z6845 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2850 127),(R Z7782 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z4164 u78 78)⟩,⟨⟨Z960,Z6186,Z960,Z960⟩,⟨(R u102 Z2070 102),(R Z7186 u118 118),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3094,(R Z4420 u90 90)⟩,⟨⟨(R u32 (R u24 Z1193 24) 32),Z6454,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R Z2240 u108 108),Z7343,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3291 127),(R Z5174 u78 78)⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),(R Z5400 u86 86),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u32 Z1502 32),(R (R Z6702 u116 116) u118 118),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2545 49),(R Z7695 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3760⟩,⟨⟨(R Z697 u6 6),Z5870,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u36 Z1830 36),(R Z6879 u118 118),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2912,(R (R Z7843 u108 108) u116 116),Z2912,Z2912⟩,Z4228⟩,⟨⟨Z985,Z6242,Z985,Z985⟩,⟨Z2130,Z7226,Z2130,Z2130⟩,(R u127 Z3163 127),Z4648⟩,⟨⟨(R Z1286 u90 90),(R Z6514 u108 108),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,(R Z7442 u118 118),Z2344,Z2344⟩,Z3420,(R (R Z5194 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z5440,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1525,Z6760,Z1525,Z1525⟩,⟨(R u113 Z2633 113),(R (R Z7730 u116 116) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3830⟩,⟨⟨(R (R u79 Z757 79) u80 80),Z6004,(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨(R Z1923 u69 69),(R Z7113 u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2984,(R Z4301 u86 86)⟩,⟨⟨Z1048,(R Z6286 u118 118),Z1048,Z1048⟩,⟨Z2147,Z7248,Z2147,Z2147⟩,(R Z3227 u118 118),Z4700⟩,⟨⟨Z1305,(R Z6562 u118 118),Z1305,Z1305⟩,⟨(R u102 Z2379 102),(R Z7583 u108 108),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3519,(R Z5234 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5321 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1394,(R Z6620 u116 116),Z1394,Z1394⟩,⟨Z2479,Z7636,Z2479,Z2479⟩,Z3618⟩,⟨⟨(R u79 Z551 79),Z5648,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6830,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2778 u38 38),(R Z7764 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3882⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R Z6152 u108 108),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨Z2028,(R (R Z7165 u108 108) u118 118),Z2028,Z2028⟩,(R u63 Z3037 63),Z4364⟩,⟨⟨Z1168,Z6414,Z1168,Z1168⟩,⟨(R Z2184 u108 108),(R Z7286 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3263 127),(R (R Z5084 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5347 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1470 u31 31),(R Z6668 u118 118),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2532 113),(R (R Z7679 u108 108) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3697⟩,⟨⟨(R u15 Z622 15),Z5855,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,(R Z6851 u108 108),Z1817,Z1817⟩,⟨(R u24 Z2866 24),(R Z7790 u108 108),(R u24 Z2866 24),(R u24 Z2866 24)⟩,(R Z4178 u78 78)⟩,⟨⟨Z969,Z6196,Z969,Z969⟩,⟨Z2084,Z7193,Z2084,Z2084⟩,(R (R Z3118 u108 108) u116 116),Z4456⟩,⟨⟨Z1235,Z6466,Z1235,Z1235⟩,⟨Z2248,Z7352,Z2248,Z2248⟩,(R u127 Z3296 127),(R Z5181 u78 78)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5406 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1507,(R Z6710 u118 118),Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R Z7703 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3764⟩,⟨⟨(R u15 Z732 15),Z5958,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1834 36),(R Z6883 u118 118),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2930 49),(R (R Z7852 u116 116) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4244⟩,⟨⟨(R u24 Z989 24),Z6250,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2135,(R Z7235 u116 116),Z2135,Z2135⟩,Z3191,Z4664⟩,⟨⟨Z1291,(R Z6528 u118 118),Z1291,Z1291⟩,⟨Z2349,(R Z7450 u116 116),Z2349,Z2349⟩,Z3458,(R Z5201 u86 86)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5506,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z6774 u108 108),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u36 Z2664 36),(R Z7736 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6018 u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 (R u70 Z1959 70) 102),(R Z7125 u116 116),(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,Z2992,(R Z4306 u86 86)⟩,⟨⟨(R Z1075 u69 69),Z6306,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2151,(R Z7255 u118 118),Z2151,Z2151⟩,(R u63 (R Z3247 u31 31) 63),Z4714⟩,⟨⟨Z1311,Z6570,Z1311,Z1311⟩,⟨Z2386,Z7587,Z2386,Z2386⟩,Z3551,Z5289⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5300,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1362 u31 31),(R Z6582 u108 108),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7604,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3572⟩,⟨⟨Z478,(R Z5563 u90 90),Z478,Z478⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z6790 u116 116),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2700,(R Z7745 u116 116),Z2700,Z2700⟩,Z3862⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6102,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z7132 u108 108),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,Z3008,Z4318⟩,⟨⟨(R u24 Z1087 24),(R Z6330 u108 108),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2156,Z7264,Z2156,Z2156⟩,(R u127 Z3252 127),Z4732⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5327 u86 86) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1405 32),Z6638,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u49 Z2509 49),Z7642,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3635⟩,⟨⟨(R u76 Z599 76),Z5839,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z6836 u116 116),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u127 Z2834 127),(R Z7771 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R (R Z4126 u78 78) u86 86)⟩,⟨⟨Z941,(R Z6164 u118 118),Z941,Z941⟩,⟨Z2038,(R Z7171 u116 116),Z2038,Z2038⟩,(R u127 Z3061 127),(R Z4396 u90 90)⟩,⟨⟨(R Z1180 u88 88),(R Z6430 u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2191,(R Z7292 u118 118),Z2191,Z2191⟩,(R u63 (R u32 Z3268 32) 63),(R (R Z5103 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),(R Z5360 u86 86),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1490,(R (R Z6680 u108 108) u116 116),Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R Z7687 u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3722⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z5862,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u36 Z1823 36),(R Z6860 u116 116),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u24 Z2878 24),(R (R Z7830 u116 116) u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,(R Z4191 u86 86)⟩,⟨⟨(R u24 Z975 24),(R Z6214 u108 108),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2110,(R Z7200 u118 118),Z2110,Z2110⟩,(R (R Z3123 u108 108) u116 116),Z4492⟩,⟨⟨Z1273,(R Z6482 u116 116),Z1273,Z1273⟩,⟨(R u36 Z2259 36),Z7412,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3322,(R Z5187 u78 78)⟩⟩,⟨⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z5415 u86 86),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R u32 Z1513 32),(R Z6746 u118 118),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2577 113),(R Z7716 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3794⟩,⟨⟨(R u79 Z749 79),Z5968,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1844 36),(R Z7050 u116 116),(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R u113 Z2956 113),(R Z4262 u86 86)⟩,⟨⟨(R Z1017 u88 88),Z6270,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2140,Z7240,Z2140,Z2140⟩,Z3200,Z4680⟩,⟨⟨Z1296,Z6544,Z1296,Z1296⟩,⟨Z2358,(R Z7471 u116 116),Z2358,Z2358⟩,Z3493,(R Z5206 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5308,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1369,(R Z6592 u116 116),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7625 u108 108) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3595⟩,⟨⟨Z512,(R Z5578 u90 90),Z512,Z512⟩,⟨Z1659,(R Z6815 u116 116),Z1659,Z1659⟩,⟨(R u113 Z2739 113),Z7753,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3874⟩,⟨⟨Z881,Z6122,Z881,Z881⟩,⟨Z2002,(R Z7142 u116 116),Z2002,Z2002⟩,(R Z3015 u90 90),Z4348⟩,⟨⟨Z1129,(R Z6344 u118 118),Z1129,Z1129⟩,⟨Z2171,(R Z7273 u108 108),Z2171,Z2171⟩,(R u127 Z3256 127),(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5334 u86 86) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1429,(R Z6648 u118 118),Z1429,Z1429⟩,⟨(R u113 Z2525 113),(R Z7655 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3656⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z5846,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u36 Z1774 36),Z6841,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u127 Z2846 127),(R Z7779 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4140 u78 78)⟩,⟨⟨Z951,Z6172,Z951,Z951⟩,⟨(R u102 (R u72 Z2060 72) 102),(R Z7183 u108 108),(R u102 (R u72 Z2060 72) 102),(R u102 (R u72 Z2060 72) 102)⟩,Z3086,(R Z4406 u90 90)⟩,⟨⟨(R u32 (R u24 Z1187 24) 32),(R Z6442 u118 118),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨(R Z2236 u108 108),(R Z7338 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3272 63),(R (R Z5114 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5395 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1499,(R Z6692 u116 116),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R Z7692 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3756⟩,⟨⟨Z694,Z5867,Z694,Z694⟩,⟨(R u36 Z1827 36),(R (R Z6875 u108 108) u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7835 u108 108) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4200 u90 90)⟩,⟨⟨(R u24 Z981 24),(R Z6228 u118 118),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2121,(R Z7222 u108 108),Z2121,Z2121⟩,(R u63 Z3140 63),Z4636⟩,⟨⟨(R Z1282 u90 90),Z6494,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,Z7437,Z2339,Z2339⟩,Z3412,(R Z5191 u78 78)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z5419 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1517,Z6754,Z1517,Z1517⟩,⟨(R u49 Z2598 49),(R (R Z7725 u108 108) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3816⟩,⟨⟨(R u79 Z753 79),Z5994,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z7102 u108 108),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2977,(R Z4296 u86 86)⟩,⟨⟨(R (R Z1022 u88 88) u116 116),Z6280,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2144,(R Z7245 u116 116),Z2144,Z2144⟩,Z3222,Z4692⟩,⟨⟨Z1302,Z6556,Z1302,Z1302⟩,⟨Z2367,(R (R Z7486 u116 116) u118 118),Z2367,Z2367⟩,Z3500,(R Z5222 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5314 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1390,Z6602,Z1390,Z1390⟩,⟨Z2475,(R (R Z7630 u116 116) u118 118),Z2475,Z2475⟩,Z3614⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5585 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6827 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2774 u38 38),(R (R Z7760 u108 108) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3879⟩,⟨⟨Z888,Z6136,Z888,Z888⟩,⟨Z2024,(R Z7161 u118 118),Z2024,Z2024⟩,(R u63 Z3023 63),Z4358⟩,⟨⟨Z1141,Z6406,Z1141,Z1141⟩,⟨Z2181,(R Z7283 u108 108),Z2181,Z2181⟩,(R u127 Z3260 127),(R (R Z5076 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5339 u86 86) u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1447,(R Z6656 u108 108),Z1447,Z1447⟩,⟨(R u113 Z2529 113),(R Z7671 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3683⟩,⟨⟨(R u15 Z619 15),Z5852,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1813 u100 100),(R Z6846 u118 118),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2852 127),(R Z7787 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4168 u78 78)⟩,⟨⟨Z964,Z6190,Z964,Z964⟩,⟨(R u102 (R u72 Z2071 72) 102),Z7190,(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,Z3095,Z4440⟩,⟨⟨(R u32 (R u24 Z1197 24) 32),Z6456,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2241,Z7346,Z2241,Z2241⟩,(R u127 Z3292 127),(R Z5176 u78 78)⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z5401 u86 86),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u32 Z1503 32),(R (R Z6704 u116 116) u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2546 49),Z7696,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3761⟩,⟨⟨(R u15 Z726 15),Z5871,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1831 36),Z6880,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2920 49),(R (R Z7844 u108 108) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4232⟩,⟨⟨Z986,Z6244,Z986,Z986⟩,⟨Z2131,Z7227,Z2131,Z2131⟩,(R u127 Z3166 127),Z4652⟩,⟨⟨Z1287,Z6518,Z1287,Z1287⟩,⟨Z2345,Z7443,Z2345,Z2345⟩,Z3451,(R Z5195 u86 86)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5485,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R Z6761 u116 116),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2634 113),(R Z7731 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3842⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6010 u108 108),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u102 Z1951 102),(R Z7115 u116 116),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2989,(R Z4302 u86 86)⟩,⟨⟨(R (R Z1070 u69 69) u86 86),Z6290,(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨Z2148,(R Z7252 u108 108),Z2148,Z2148⟩,(R Z3228 u118 118),Z4704⟩,⟨⟨Z1306,(R Z6564 u118 118),Z1306,Z1306⟩,⟨Z2380,Z7584,Z2380,Z2380⟩,Z3525,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5323 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1395 32),(R Z6624 u118 118),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7638 u108 108),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3619⟩,⟨⟨(R u79 Z555 79),Z5702,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6831,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,Z7765,Z2806,Z2806⟩,Z3883⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z6156,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z2029,(R Z7166 u108 108),Z2029,Z2029⟩,(R u127 Z3045 127),Z4366⟩,⟨⟨Z1174,Z6416,Z1174,Z1174⟩,⟨(R Z2185 u108 108),(R Z7287 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3264,(R (R Z5085 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5348 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1471 u31 31),Z6670,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2533 113),(R (R Z7680 u108 108) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3701⟩,⟨⟨(R u15 Z634 15),Z5857,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1819 36),(R Z6853 u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2871,(R Z7795 u116 116),Z2871,Z2871⟩,(R Z4180 u78 78)⟩,⟨⟨Z970,Z6198,Z970,Z970⟩,⟨Z2086,Z7195,Z2086,Z2086⟩,(R Z3119 u116 116),Z4460⟩,⟨⟨Z1236,Z6468,Z1236,Z1236⟩,⟨(R u36 Z2250 36),(R Z7357 u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3298 127),(R Z5183 u78 78)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R Z5409 u86 86),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1508,(R Z6712 u118 118),Z1508,Z1508⟩,⟨(R u49 Z2550 49),(R Z7709 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3765⟩,⟨⟨(R u15 Z735 15),Z5960,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1835 36),Z7040,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u49 Z2932 49),Z4248⟩,⟨⟨Z998,Z6254,Z998,Z998⟩,⟨Z2136,(R Z7236 u118 118),Z2136,Z2136⟩,Z3194,Z4668⟩,⟨⟨Z1292,Z6532,Z1292,Z1292⟩,⟨Z2351,(R Z7451 u118 118),Z2351,Z2351⟩,Z3465,(R Z5202 u86 86)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5507,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),Z6782,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨Z2665,(R Z7738 u116 116),Z2665,Z2665⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6020 u116 116),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1961 102),(R Z7126 u118 118),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2994,(R Z4308 u86 86)⟩,⟨⟨(R u24 Z1077 24),Z6310,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2152,(R Z7260 u108 108),Z2152,Z2152⟩,(R u127 Z3248 127),Z4716⟩,⟨⟨Z1314,Z6572,Z1314,Z1314⟩,⟨(R u102 Z2388 102),(R Z7592 u108 108),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3553,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5301,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1363 u31 31),(R Z6584 u108 108),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7618 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3575⟩,⟨⟨(R Z483 u12 12),(R Z5573 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z6791 u118 118),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u49 Z2706 49),(R Z7749 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3864⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6106,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z7134 u116 116),Z1977,Z1977⟩,Z3012,Z4320⟩,⟨⟨(R u24 Z1089 24),Z6334,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2167,(R Z7267 u108 108),Z2167,Z2167⟩,(R u127 Z3253 127),(R (R Z5057 u78 78) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5328 u86 86) u90 90),Z88,Z88⟩,⟨(R u32 Z1407 32),(R Z6642 u116 116),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u49 Z2515 49),Z7646,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3637⟩,⟨⟨(R u76 Z605 76),Z5840,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1765,(R Z6837 u118 118),Z1765,Z1765⟩,⟨(R u127 Z2837 127),(R Z7773 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4130 u78 78)⟩,⟨⟨Z948,Z6166,Z948,Z948⟩,⟨(R u36 Z2047 36),Z7176,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u127 Z3063 127),(R Z4400 u90 90)⟩,⟨⟨Z1181,(R Z6432 u108 108),Z1181,Z1181⟩,⟨Z2211,Z7296,Z2211,Z2211⟩,(R u63 Z3269 63),(R (R Z5110 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5361 u86 86),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1495,(R (R Z6682 u108 108) u118 118),Z1495,Z1495⟩,⟨(R u113 Z2539 113),Z7688,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3733⟩,⟨⟨Z683,Z5864,Z683,Z683⟩,⟨(R u36 Z1824 36),(R Z6864 u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7831 u116 116),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,(R Z4192 u86 86)⟩,⟨⟨(R u24 Z976 24),(R Z6216 u108 108),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2112,Z7201,Z2112,Z2112⟩,Z3124,Z4500⟩,⟨⟨Z1274,(R Z6488 u118 118),Z1274,Z1274⟩,⟨Z2300,Z7423,Z2300,Z2300⟩,Z3324,(R Z5188 u78 78)⟩⟩,⟨⟨⟨Z406,(R Z5416 u86 86),Z406,Z406⟩,⟨(R u32 Z1514 32),Z6749,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R Z2593 u116 116) u118 118),Z7717,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,Z3810⟩,⟨⟨(R u79 Z750 79),Z5984,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z7052,Z1871,Z1871⟩,(R u113 Z2958 113),(R Z4264 u86 86)⟩,⟨⟨(R (R Z1018 u88 88) u116 116),Z6272,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2141,Z7241,Z2141,Z2141⟩,Z3201,Z4684⟩,⟨⟨Z1297,Z6546,Z1297,Z1297⟩,⟨Z2360,(R Z7472 u118 118),Z2360,Z2360⟩,Z3495,(R Z5207 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5310,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1371,(R Z6594 u118 118),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7626 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3596⟩,⟨⟨(R u15 Z531 15),(R Z5581 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6816 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R Z7754 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3875⟩,⟨⟨Z882,Z6126,Z882,Z882⟩,⟨Z2004,Z7144,Z2004,Z2004⟩,(R Z3016 u90 90),Z4350⟩,⟨⟨(R u24 Z1130 24),Z6346,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2172,(R Z7275 u116 116),Z2172,Z2172⟩,(R u127 Z3257 127),(R (R Z5073 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5336 u86 86) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u76 Z1430 76),Z6650,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2526 113),(R Z7662 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3661⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z5848,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1782,(R Z6843 u108 108),Z1782,Z1782⟩,⟨(R u127 Z2847 127),(R Z7780 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4142 u78 78)⟩,⟨⟨Z952,Z6174,Z952,Z952⟩,⟨(R u72 Z2065 72),Z7184,(R u72 Z2065 72),(R u72 Z2065 72)⟩,Z3091,(R Z4408 u90 90)⟩,⟨⟨(R u24 Z1189 24),(R Z6444 u118 118),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2237 u108 108),(R Z7340 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 (R u32 Z3273 32) 63),(R Z5137 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5397 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1500,(R Z6696 u118 118),Z1500,Z1500⟩,⟨(R u49 Z2543 49),Z7693,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3758⟩,⟨⟨(R Z695 u6 6),Z5868,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u36 Z1828 36),(R (R Z6876 u108 108) u118 118),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7836 u108 108),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z4204⟩,⟨⟨(R u24 Z982 24),Z6230,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2122,(R Z7224 u116 116),Z2122,Z2122⟩,(R u127 Z3153 127),Z4640⟩,⟨⟨(R Z1283 u90 90),Z6500,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,Z7440,Z2342,Z2342⟩,Z3417,(R Z5192 u78 78)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5428 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1519,Z6755,Z1519,Z1519⟩,⟨(R u49 Z2610 49),(R Z7727 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3817⟩,⟨⟨(R u79 Z754 79),Z5996,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R Z7104 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z2978,(R Z4298 u86 86)⟩,⟨⟨Z1045,(R Z6282 u116 116),Z1045,Z1045⟩,⟨Z2145,(R Z7246 u118 118),Z2145,Z2145⟩,(R Z3224 u118 118),Z4696⟩,⟨⟨Z1303,(R Z6558 u116 116),Z1303,Z1303⟩,⟨(R u102 Z2376 102),(R Z7573 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3501,(R Z5231 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5315 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1392,(R Z6610 u108 108),Z1392,Z1392⟩,⟨Z2477,(R Z7631 u116 116),Z2477,Z2477⟩,Z3615⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5636,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6828,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2775,(R (R Z7761 u108 108) u118 118),Z2775,Z2775⟩,Z3880⟩,⟨⟨Z889,Z6146,Z889,Z889⟩,⟨Z2025,(R Z7163 u108 108),Z2025,Z2025⟩,(R u63 Z3024 63),Z4360⟩,⟨⟨Z1142,Z6410,Z1142,Z1142⟩,⟨Z2182,(R (R Z7284 u108 108) u116 116),Z2182,Z2182⟩,(R u127 Z3261 127),(R (R Z5080 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5344 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1452,(R Z6664 u116 116),Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z7673 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3684⟩,⟨⟨(R u15 Z620 15),Z5853,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1814 u100 100),Z6847,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2855,(R (R Z7788 u108 108) u116 116),Z2855,Z2855⟩,(R Z4172 u78 78)⟩,⟨⟨Z966,Z6191,Z966,Z966⟩,⟨(R u102 (R u72 Z2072 72) 102),Z7191,(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,Z3096,Z4444⟩,⟨⟨(R u32 (R u24 Z1200 24) 32),Z6460,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u36 Z2244 36),Z7349,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3293 127),(R Z5177 u78 78)⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5404 u86 86),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u32 Z1504 32),(R Z6706 u116 116),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2547 49),Z7698,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3762⟩,⟨⟨(R u15 Z727 15),Z5872,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1832 36),(R (R Z6881 u116 116) u118 118),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2921 49),(R (R Z7847 u108 108) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4236⟩,⟨⟨(R u24 Z987 24),Z6246,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2133,Z7229,Z2133,Z2133⟩,Z3177,Z4656⟩,⟨⟨Z1289,Z6520,Z1289,Z1289⟩,⟨Z2347,Z7444,Z2347,Z2347⟩,Z3452,(R Z5196 u86 86)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5502,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z6762 u118 118),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2635 113),(R Z7732 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3847⟩,⟨⟨(R u15 Z762 15),(R Z6012 u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R Z7123 u108 108),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,Z2990,(R Z4303 u86 86)⟩,⟨⟨(R (R Z1072 u69 69) u86 86),Z6292,(R (R Z1072 u69 69) u86 86),(R (R Z1072 u69 69) u86 86)⟩,⟨Z2149,Z7253,Z2149,Z2149⟩,(R Z3229 u118 118),Z4708⟩,⟨⟨Z1307,Z6566,Z1307,Z1307⟩,⟨(R u102 Z2382 102),(R Z7585 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3545,Z5245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5324 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1398,Z6630,Z1398,Z1398⟩,⟨(R (R Z2503 u80 80) u108 108),Z7639,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),Z5825,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1712,Z6832,Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R (R Z7766 u116 116) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3884⟩,⟨⟨Z917,(R Z6158 u116 116),Z917,Z917⟩,⟨Z2030,(R Z7167 u116 116),Z2030,Z2030⟩,(R u127 Z3050 127),Z4368⟩,⟨⟨(R Z1176 u88 88),Z6418,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2186 u108 108),(R Z7288 u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3265 63),(R (R Z5087 u78 78) u86 86)⟩⟩,⟨⟨⟨Z139,(R Z5349 u86 86),Z139,Z139⟩,⟨Z1478,(R Z6674 u108 108),Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R Z7681 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3703⟩,⟨⟨(R u79 Z656 79),Z5859,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1820 36),(R Z6854 u118 118),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u24 Z2872 24),(R Z7800 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,(R Z4184 u78 78)⟩,⟨⟨(R u24 Z971 24),Z6200,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2095,(R Z7197 u108 108),Z2095,Z2095⟩,(R Z3120 u108 108),Z4464⟩,⟨⟨Z1256,Z6472,Z1256,Z1256⟩,⟨(R u36 Z2253 36),(R Z7381 u118 118),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3317,(R Z5184 u78 78)⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R Z5411 u86 86),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1510,Z6738,Z1510,Z1510⟩,⟨(R u49 Z2551 49),(R Z7713 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3771⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5962,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u36 Z1836 36),Z7042,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u113 Z2943 113),(R Z4254 u86 86)⟩,⟨⟨Z999,Z6256,Z999,Z999⟩,⟨Z2137,Z7237,Z2137,Z2137⟩,Z3195,Z4672⟩,⟨⟨Z1293,Z6534,Z1293,Z1293⟩,⟨Z2352,(R Z7456 u108 108),Z2352,Z2352⟩,Z3488,(R Z5203 u86 86)⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z5525 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6783,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u36 Z2666 36),(R Z7739 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6024 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u70 Z1963 70) 102),Z7127,(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,Z2997,(R Z4310 u86 86)⟩,⟨⟨(R u24 Z1078 24),Z6314,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2153,Z7261,Z2153,Z2153⟩,(R u127 Z3249 127),Z4720⟩,⟨⟨Z1341,Z6574,Z1341,Z1341⟩,⟨(R u102 Z2391 102),(R Z7595 u118 118),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3559,Z5294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5304,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1364 u31 31),Z6588,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7623 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3579⟩,⟨⟨(R u76 Z489 76),(R Z5574 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z6809,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u49 Z2707 49),(R Z7751 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6110,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,(R Z7135 u118 118),Z1978,Z1978⟩,(R Z3013 u90 90),Z4340⟩,⟨⟨(R u24 Z1091 24),(R Z6338 u116 116),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2169,Z7268,Z2169,Z2169⟩,(R u127 Z3254 127),(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5332 u86 86) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u32 Z1412 32),(R Z6644 u116 116),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2518 49),(R Z7647 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3639⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5843,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u36 Z1770 36),Z6838,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u127 Z2840 127),(R Z7774 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R (R Z4134 u78 78) u90 90)⟩,⟨⟨Z949,Z6168,Z949,Z949⟩,⟨(R u102 Z2058 102),Z7177,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3071,(R Z4402 u90 90)⟩,⟨⟨(R u32 (R u24 Z1184 24) 32),(R Z6438 u116 116),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2212,Z7321,Z2212,Z2212⟩,(R u63 Z3270 63),(R (R Z5111 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),(R Z5393 u86 86),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1496,(R Z6686 u108 108),Z1496,Z1496⟩,⟨(R u113 Z2540 113),Z7689,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3735⟩,⟨⟨(R Z692 u6 6),Z5865,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u36 Z1825 36),(R Z6866 u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z7833 u108 108),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z4196⟩,⟨⟨(R u24 Z977 24),(R Z6222 u116 116),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2113,Z7216,Z2113,Z2113⟩,(R u63 Z3127 63),Z4624⟩,⟨⟨Z1277,Z6490,Z1277,Z1277⟩,⟨Z2318,(R Z7429 u108 108),Z2318,Z2318⟩,Z3326,(R Z5189 u78 78)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5417 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1515 32),Z6752,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2594,Z7722,Z2594,Z2594⟩,Z3811⟩,⟨⟨(R u79 Z751 79),Z5990,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z7096,Z1885,Z1885⟩,Z2961,(R Z4266 u86 86)⟩,⟨⟨(R (R Z1019 u88 88) u116 116),(R Z6274 u108 108),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2142,(R Z7243 u108 108),Z2142,Z2142⟩,Z3210,Z4686⟩,⟨⟨Z1298,Z6548,Z1298,Z1298⟩,⟨Z2361,(R (R Z7480 u108 108) u116 116),Z2361,Z2361⟩,Z3496,Z5218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5311,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1381,(R Z6596 u118 118),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7627 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3602⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5583 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6824 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2750 u118 118),(R Z7757 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3876⟩,⟨⟨Z886,Z6130,Z886,Z886⟩,⟨Z2009,(R Z7147 u108 108),Z2009,Z2009⟩,(R Z3017 u90 90),Z4354⟩,⟨⟨(R u24 Z1133 24),Z6402,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2179,(R Z7276 u118 118),Z2179,Z2179⟩,(R u127 Z3258 127),(R (R (R Z5074 u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5337 u86 86) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u76 Z1440 76),Z6652,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2527 113),(R Z7668 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3665⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z5849,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1783,Z6844,Z1783,Z1783⟩,⟨(R u127 Z2849 127),Z7781,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4160 u78 78)⟩,⟨⟨Z953,Z6182,Z953,Z953⟩,⟨(R u72 Z2066 72),(R Z7185 u116 116),(R u72 Z2066 72),(R u72 Z2066 72)⟩,Z3092,(R Z4412 u90 90)⟩,⟨⟨(R u32 (R u24 Z1191 24) 32),Z6448,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2238 u108 108),(R Z7341 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 (R u32 Z3274 32) 63),(R Z5173 u78 78)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z5399 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u32 Z1501 32),Z6700,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2544 49),(R Z7694 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3759⟩,⟨⟨(R Z696 u6 6),Z5869,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u36 Z1829 36),(R Z6877 u108 108),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7839,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z4224⟩,⟨⟨(R u24 Z983 24),Z6232,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2125,(R Z7225 u118 118),Z2125,Z2125⟩,(R u127 Z3154 127),Z4644⟩,⟨⟨(R Z1285 u90 90),Z6502,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,(R Z7441 u116 116),Z2343,Z2343⟩,Z3418,(R Z5193 u86 86)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z5430 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1520,(R Z6759 u108 108),Z1520,Z1520⟩,⟨(R u113 Z2632 113),(R Z7728 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3823⟩,⟨⟨(R u79 Z755 79),Z6002,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),Z7106,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2981,(R Z4300 u86 86)⟩,⟨⟨Z1046,(R Z6284 u116 116),Z1046,Z1046⟩,⟨Z2146,Z7247,Z2146,Z2146⟩,(R Z3225 u118 118),Z4698⟩,⟨⟨Z1304,(R Z6560 u116 116),Z1304,Z1304⟩,⟨Z2377,(R Z7575 u116 116),Z2377,Z2377⟩,Z3517,(R Z5232 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5320 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1393,(R Z6618 u116 116),Z1393,Z1393⟩,⟨Z2478,Z7633,Z2478,Z2478⟩,Z3616⟩,⟨⟨(R u79 Z550 79),Z5647,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6829,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2776 u38 38),(R Z7762 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3881⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z6150 u108 108),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨Z2027,(R (R Z7164 u108 108) u116 116),Z2027,Z2027⟩,(R u63 Z3025 63),Z4362⟩,⟨⟨Z1167,Z6412,Z1167,Z1167⟩,⟨(R Z2183 u108 108),(R (R Z7285 u108 108) u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3262 127),(R (R Z5082 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5346 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1465,(R Z6666 u118 118),Z1465,Z1465⟩,⟨(R u113 Z2531 113),(R Z7678 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3686⟩,⟨⟨(R u15 Z621 15),Z5854,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1815 u100 100),Z6849,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2859,(R (R Z7789 u108 108) u118 118),Z2859,Z2859⟩,(R Z4176 u78 78)⟩,⟨⟨Z967,Z6194,Z967,Z967⟩,⟨Z2083,Z7192,Z2083,Z2083⟩,Z3097,Z4448⟩,⟨⟨(R u24 (R Z1205 u8 8) 24),Z6464,(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R u36 Z2247 36),(R Z7351 u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u127 Z3295 127),(R Z5179 u78 78)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5405 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1506,(R Z6708 u116 116),Z1506,Z1506⟩,⟨(R u49 Z2548 49),(R Z7702 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3763⟩,⟨⟨(R u15 Z731 15),Z5915,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1833 36),(R Z6882 u116 116),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2927 49),(R Z7850 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4240⟩,⟨⟨(R u24 Z988 24),Z6248,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2134,(R Z7233 u108 108),Z2134,Z2134⟩,Z3185,Z4660⟩,⟨⟨Z1290,(R Z6526 u118 118),Z1290,Z1290⟩,⟨Z2348,(R Z7448 u108 108),Z2348,Z2348⟩,Z3456,(R Z5200 u86 86)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5503,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6768,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z7734,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3848⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6016,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z7124,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,Z2991,(R Z4304 u86 86)⟩,⟨⟨(R (R Z1074 u69 69) u86 86),Z6298,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨Z2150,(R Z7254 u116 116),Z2150,Z2150⟩,(R u63 Z3233 63),Z4712⟩,⟨⟨Z1308,Z6568,Z1308,Z1308⟩,⟨(R u102 Z2385 102),(R Z7586 u118 118),(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3547,Z5255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5325 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z1399 32),(R Z6634 u108 108),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2504 u80 80),(R Z7640 u116 116),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3632⟩,⟨⟨(R u76 Z593 76),Z5835,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1737 u38 38),(R Z6834 u108 108),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2815 63),(R Z7767 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3885⟩,⟨⟨Z935,(R Z6160 u116 116),Z935,Z935⟩,⟨(R u36 Z2035 36),(R Z7168 u118 118),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u127 Z3051 127),(R Z4372 u90 90)⟩,⟨⟨(R Z1177 u88 88),Z6422,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2187,(R (R Z7290 u116 116) u118 118),Z2187,Z2187⟩,(R u63 Z3266 63),(R (R Z5088 u78 78) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5350 u86 86),Z141,Z141⟩,⟨Z1479,(R Z6676 u108 108),Z1479,Z1479⟩,⟨(R u113 Z2535 113),(R (R Z7685 u116 116) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3718⟩,⟨⟨(R u79 Z657 79),Z5860,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1821 36),Z6855,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u24 Z2874 24),(R (R Z7815 u116 116) u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩,(R Z4188 u78 78)⟩,⟨⟨Z973,Z6206,Z973,Z973⟩,⟨Z2107,Z7198,Z2107,Z2107⟩,(R (R Z3121 u108 108) u116 116),Z4468⟩,⟨⟨Z1259,(R Z6474 u108 108),Z1259,Z1259⟩,⟨Z2254,Z7382,Z2254,Z2254⟩,Z3318,(R Z5185 u78 78)⟩⟩,⟨⟨⟨(R u72 Z386 72),(R Z5412 u86 86),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u32 Z1511 32),Z6739,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u113 Z2575 113),Z7714,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3774⟩,⟨⟨(R u79 Z747 79),Z5964,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1837 36),Z7044,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u113 Z2946 113),(R (R Z4258 u86 86) u90 90)⟩,⟨⟨Z1004,Z6260,Z1004,Z1004⟩,⟨Z2138,Z7238,Z2138,Z2138⟩,Z3196,Z4676⟩,⟨⟨Z1294,Z6536,Z1294,Z1294⟩,⟨Z2354,(R Z7458 u116 116),Z2354,Z2354⟩,Z3489,(R Z5204 u86 86)⟩⟩,⟨⟨⟨Z455,(R Z5531 u90 90),Z455,Z455⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6784,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u36 Z2667 36),Z7740,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6026,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 (R u70 Z1965 70) 102),Z7128,(R u102 (R u70 Z1965 70) 102),(R u102 (R u70 Z1965 70) 102)⟩,Z3002,(R Z4314 u90 90)⟩,⟨⟨(R u24 Z1080 24),Z6316,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2154,(R Z7262 u116 116),Z2154,Z2154⟩,(R u127 Z3250 127),Z4724⟩,⟨⟨Z1343,Z6576,Z1343,Z1343⟩,⟨(R Z2397 u78 78),(R Z7600 u108 108),(R Z2397 u78 78),(R Z2397 u78 78)⟩,Z3560,Z5296⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18764 ok18764)
