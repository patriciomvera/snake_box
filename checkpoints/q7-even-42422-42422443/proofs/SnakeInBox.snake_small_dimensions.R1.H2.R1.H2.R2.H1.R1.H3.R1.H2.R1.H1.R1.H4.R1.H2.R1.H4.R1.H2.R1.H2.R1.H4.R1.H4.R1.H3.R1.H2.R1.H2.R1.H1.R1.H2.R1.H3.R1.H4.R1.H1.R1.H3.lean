import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s34417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080959575597105187) (lf 57349) (lf 57349)) (node (lf 31339370061833) (lf 9298140893534214635566) (lf 31339370061833) (lf 31339370061833)) (node (lf 120959836651660) (lf 936857586962661446) (lf 120959836651660) (lf 120959836651660)) (node (lf 1135043461982863588) (lf 9002947938064399990804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1206973497100812292) (lf 8855274904083629555728) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 122608163454984) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002017000365523092) (lf 828755793682972680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007735) (lf 7453331375972059414570) (lf 1007735) (lf 1007735))) (node (node (lf 7748434236364146507923) (lf 131953610063926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 1004417076045676564) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 1098992666072973320) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 1044950569250865200) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 954876381169827868) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 114362027737136) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211047) (lf 8117504218126684389388) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 8560199080687033729084) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 105562780467216) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 119860995244084) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 114362027966544) (lf 1712209) (lf 1712209)) (node (lf 136905775554793) (lf 936839987327270950) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286285) (lf 1117024658647810064) (lf 1286285) (lf 1286285)) (node (lf 11363464596172608782356) (lf 134153237331976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003542139083) (lf 120952453464072) (lf 138003542139083) (lf 138003542139083)) (node (lf 1958079) (lf 828760191729549360) (lf 1958079) (lf 1958079))) (node (node (lf 116558702747780) (lf 14362984526) (lf 116558702747780) (lf 116558702747780)) (node (lf 68723839311925) (lf 882810541465698342) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 8559955859918876213260) (lf 6912794663) (lf 6912794663)) (node (lf 3506479) (lf 7305793456577180106802) (lf 3506479) (lf 3506479))) (node (node (lf 1826959) (lf 8855220874082240544808) (lf 1826959) (lf 1826959)) (node (lf 5436399685) (lf 1004410480989077554) (lf 5436399685) (lf 5436399685)) (node (lf 62129722695761) (lf 765693307761541140) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342691) (lf 8560181070686570725444) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617319431) (lf 9297861653864642740240) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 136353670496320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1522266157645053970) (lf 846753699786227720) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 8255135803) (lf 846767996659007526) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 100066832859176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 882810539720867852) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 909828284765110280) (lf 16980353243) (lf 16980353243)) (node (lf 1157563659344281792) (lf 1098979471933243440) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 12550627475) (lf 16913465468) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 860285396771553322) (lf 16980091037) (lf 16980091037)) (node (lf 132506789404841) (lf 936825693676109836) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522875) (lf 7674692312553558081592) (lf 3522875) (lf 3522875))) (node (node (lf 1384581) (lf 1135023665605214248) (lf 1384581) (lf 1384581)) (node (lf 860241) (lf 122607895412792) (lf 860241) (lf 860241)) (node (lf 140753663492304) (lf 8117369114535909539860) (lf 140753663492304) (lf 140753663492304)) (node (lf 3195253) (lf 8560226107782356140102) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2885787659) (lf 954858788178214928) (lf 2885787659) (lf 2885787659)) (node (lf 35737416572945) (lf 9298239996915272777818) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929206032956583854226) (lf 990873288056143880) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68726792364093) (lf 1044926380263669798) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 936836693155233932) (lf 119858445107246) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136902151184553) (lf 860278798225293332) (lf 136902151184553) (lf 136902151184553)) (node (lf 876647) (lf 891820483057057800) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 107759387836464) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280076) (lf 116558701953052) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 96718788228421268019740704) (lf 105014769844266) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742763) (lf 828739304498331660) (lf 7315742763) (lf 7315742763)) (node (lf 3293509) (lf 9002956965054864048184) (lf 3293509) (lf 3293509))) (node (node (lf 127005875314855) (lf 8043618181331607306286) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 1099000917242314812) (lf 14698504331) (lf 14698504331)) (node (lf 9224480056519836713138) (lf 8560136008302017871892) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539327) (lf 1044950569519480914) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548869) (lf 138546787147828) (lf 548869) (lf 548869)) (node (lf 12416524455) (lf 117659958427700) (lf 12416524455) (lf 12416524455)) (node (lf 12322920481182758551566) (lf 108864469827654) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1135043461982748884) (lf 9003056024455457079316) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 9731940491) (lf 963875883037753360) (lf 9731940491) (lf 9731940491)) (node (lf 133053390676114) (lf 122608834625544) (lf 133053390676114) (lf 133053390676114)) (node (lf 1108007568553951430) (lf 936842186350477320) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 7674728333653995716650) (lf 2105591) (lf 2105591))) (node (node (lf 1243008891726479364) (lf 14362820666) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227824150620029098) (lf 105013293449236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 1044956066809085960) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 120953527566384) (lf 3211559) (lf 3211559))) (node (node (lf 1319063) (lf 136353670201372) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 120959097602096) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 8560235083095773691916) (lf 7449731119) (lf 7449731119)) (node (lf 3318163) (lf 8560226102284798001212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 131951059927056) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 7084387493895012302902) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 122609640243282) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303956283577) (lf 1098969576328527910) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301739535) (lf 95667980976156) (lf 5301739535) (lf 5301739535)) (node (lf 65424767508519) (lf 860278797688422412) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 828760191729549320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067569) (lf 990889780730806320) (lf 8658067569) (lf 8658067569))) (node (node (lf 12282159239) (lf 16107864176) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126696767516) (lf 1004413778718703654) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15638257831) (lf 7231871351402665394188) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 882803390747803698) (lf 3162419) (lf 3162419))) (node (node (lf 4362346525) (lf 837761893560385576) (lf 4362346525) (lf 4362346525)) (node (lf 663623) (lf 1044940128856637490) (lf 663623) (lf 663623)) (node (lf 62129454063665) (lf 846758097833033748) (lf 62129454063665) (lf 62129454063665)) (node (lf 3195245) (lf 8560199085085080240196) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4765048839) (lf 6862945479326081286160) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 9298140903429819285568) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092925651) (lf 936825693675814920) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980598971) (lf 882796793678037030) (lf 16980598971) (lf 16980598971))) (node (node (lf 26939175837705) (lf 14362673192) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 909832137485139980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 1044936275599491080) (lf 14832803997) (lf 14832803997)) (node (lf 3227907) (lf 936852081955274800) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 7084306414808068325404) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 860290894329774122) (lf 516155) (lf 516155)) (node (lf 136904835899561) (lf 1098955282677366796) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 9002857885863061717048) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 837765192095268910) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1004410481660166204) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 7231952420594004721684) (lf 7986896947) (lf 7986896947)) (node (lf 3342709) (lf 9003056051943247773766) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9597722763) (lf 1116988374763552784) (lf 9597722763) (lf 9597722763)) (node (lf 11216124826914795094032) (lf 122604941836296) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510330785941) (lf 765703198936973320) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067245757) (lf 882798990016774186) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3422724115) (lf 12214255668) (lf 3422724115) (lf 3422724115)) (node (lf 136351858475176) (lf 105013292957716) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892581) (lf 107759387836424) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 990900775847247920) (lf 3457297) (lf 3457297))) (node (node (lf 103914654638229) (lf 954863187030097948) (lf 103914654638229) (lf 103914654638229)) (node (lf 1153027620231151800) (lf 105015306240048) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846250187) (lf 846753703007846412) (lf 16846250187) (lf 16846250187)) (node (lf 3260747) (lf 1098979471933669432) (lf 3260747) (lf 3260747))) (node (node (lf 127005338427527) (lf 963875885051019310) (lf 127005338427527) (lf 127005338427527)) (node (lf 14832771275) (lf 1004413780731969604) (lf 14832771275) (lf 14832771275)) (node (lf 13724936101522781798452) (lf 7674728321559367811092) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 11274616867) (lf 1099005860212736104) (lf 11274616867) (lf 11274616867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138552827412515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555698237606) (lf 116560715268148) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967751) (lf 1004418179181199434) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130791) (lf 8560054953404329705510) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 954876380364521488) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864371) (lf 122609505796104) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 97859890708488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 7674737340853250474026) (lf 2056439) (lf 2056439))) (node (node (lf 1243022086335799300) (lf 113262583201856) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1548349) (lf 860280998456541222) (lf 1548349) (lf 1548349)) (node (lf 1908965) (lf 1099005860212703240) (lf 1908965) (lf 1908965)) (node (lf 3424553) (lf 134148204101680) (lf 3424553) (lf 3424553))) (node (node (lf 1269911) (lf 1117012564825030684) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 12818677808) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194287) (lf 1044912086612508684) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 945859283089244220) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1155205) (lf 702640710196887568) (lf 1155205) (lf 1155205)) (node (lf 1548459) (lf 8855301948771138011194) (lf 1548459) (lf 1548459)) (node (lf 7583965201) (lf 127556167499880) (lf 7583965201) (lf 7583965201)) (node (lf 9445854497302812360888) (lf 7453313359374526644262) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9731956871) (lf 14228357148) (lf 9731956871) (lf 9731956871)) (node (lf 93694038668630720082395158) (lf 76970042195980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 945853783786012680) (lf 1810525) (lf 1810525)) (node (lf 8657969217) (lf 846777889042399280) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269787) (lf 16107880560) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 1044940128051331110) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781927) (lf 6789167508031340363788) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 9002947954557074407474) (lf 3424567) (lf 3424567))) (node (node (lf 532513) (lf 7084369471799921393704) (lf 532513) (lf 532513)) (node (lf 581641) (lf 860290895269298232) (lf 581641) (lf 581641)) (node (lf 111225898279994892218925104) (lf 990873288056373268) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3342701) (lf 936856481880997956) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13355901063) (lf 8855193839290336739344) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664227982) (lf 9298239990318203011150) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133604958691475) (lf 747678904554258440) (lf 133604958691475) (lf 133604958691475)) (node (lf 16846250171) (lf 7748569350945473429542) (lf 16846250171) (lf 16846250171))) (node (node (lf 82209907429028706310520840) (lf 138549740404776) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 31339772813353) (lf 1004423672578670604) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827035) (lf 891816085010481160) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 103361341259824) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069845) (lf 783712100559470620) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564859) (lf 891817740988891178) (lf 1564859) (lf 1564859)) (node (lf 1080992019110461608) (lf 8560090967907697573900) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473729) (lf 9002893914660080746552) (lf 3473729) (lf 3473729))) (node (node (lf 88859811120685952419553314) (lf 981880382318608430) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12175256455500754599946) (lf 1004417078730031164) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846332147) (lf 8117396136133673811988) (lf 16846332147) (lf 16846332147)) (node (lf 3219847) (lf 945870278205522000) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624270987) (lf 864770297587728400) (lf 13624270987) (lf 13624270987)) (node (lf 30240126951443) (lf 122606955347976) (lf 30240126951443) (lf 30240126951443)) (node (lf 134705007206597) (lf 882796790993436680) (lf 134705007206597) (lf 134705007206597)) (node (lf 141304224522429) (lf 1044928579018031146) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10403094675) (lf 1753140) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 860288693830090772) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 1044943972181000200) (lf 1925351) (lf 1925351)) (node (lf 3227925) (lf 1044946171204288560) (lf 3227925) (lf 3227925))) (node (node (lf 6936696433977169445004) (lf 8043618171436002656284) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 105015977410608) (lf 581699) (lf 581699)) (node (lf 68727060930667) (lf 7748515293456293724172) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457359) (lf 8560172059089269456956) (lf 3457359) (lf 3457359))) (node (node (lf 1035927981128999046) (lf 9298023799943902789678) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14832722061) (lf 1004423676336767044) (lf 14832722061) (lf 14832722061)) (node (lf 1675407238955302964) (lf 8117459186528457113620) (lf 1675407238955302964) (lf 1675407238955302964)) (lf 1736739)))) (node (node (node (node (lf 1138823) (lf 95667175669776) (lf 1138823) (lf 1138823)) (node (lf 10994736874783047434250) (lf 1080969471201902644) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297862) (lf 1099000918181838922) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880247) (lf 846767993437683750) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187981) (lf 1080980468466057232) (lf 1187981) (lf 1187981)) (node (lf 33538930286613) (lf 127558314950664) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191309338) (lf 108856349163528) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2023663) (lf 8560226092389193351210) (lf 2023663) (lf 2023663))) (node (node (lf 954848892909928580) (lf 131954281152576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064504349) (lf 860288695038050342) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 6936642381429482881036) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 7231970451485188653106) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 6715398561528040243240) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 860288695843356722) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911023) (lf 747678909252026388) (lf 16040911023) (lf 16040911023)) (node (lf 3162467) (lf 9003056046445689634876) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1613957) (lf 963856091828158480) (lf 1613957) (lf 1613957)) (node (lf 12617859212) (lf 9298239979323086733370) (lf 12617859212) (lf 12617859212)) (node (lf 131955422773392) (lf 666609712007053320) (lf 131955422773392) (lf 131955422773392)) (node (lf 1153058410180968632) (lf 7231970444888118886438) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706443) (lf 16644276252) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 1004400582834143244) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369885) (lf 1098976173398310920) (lf 8389369885) (lf 8389369885)) (node (lf 17249050817) (lf 945857082320945200) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537361555) (lf 16644784218) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 1098983323579875366) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454227497) (lf 828739301008605196) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391803) (lf 9003056040948131495986) (lf 3391803) (lf 3391803))) (node (node (lf 105563922071696) (lf 954868685393625128) (lf 105563922071696) (lf 105563922071696)) (node (lf 5436383241) (lf 1004417078461595704) (lf 5436383241) (lf 5436383241)) (node (lf 140753663541480) (lf 6789203541226405904404) (lf 140753663541480) (lf 140753663541480)) (node (lf 3482023) (lf 1044942872938086468) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1140924423) (lf 6715398548333900709904) (lf 1140924423) (lf 1140924423)) (node (lf 62125695688745) (lf 1135026967092887642) (lf 62125695688745) (lf 62125695688745)) (node (lf 133605361344659) (lf 846758097832804360) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926889492573) (lf 9002947947960004640806) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 114908697059469) (lf 105564793733166) (lf 114908697059469) (lf 114908697059469)) (node (lf 1405158271937314856) (lf 105012756578316) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1585337443753263136) (lf 990895278289027080) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3227913) (lf 936856480001851440) (lf 3227913) (lf 3227913))) (node (node (lf 51129237020685) (lf 8855220867485170778140) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222010417) (lf 945860936517435434) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925227) (lf 7453313345080875483148) (lf 1925227) (lf 1925227)) (node (lf 3178821) (lf 9002920936257845018680) (lf 3178821) (lf 3178821))) (node (node (lf 100617059377319) (lf 7084369475098456277038) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698537163) (lf 1044940129527726140) (lf 14698537163) (lf 14698537163)) (node (lf 16577880243) (lf 7453331363877431509012) (lf 16577880243) (lf 16577880243)) (node (lf 3539325) (lf 1044949470007853136) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7453250302387237781643) (lf 7084369458605781860368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 122607492284424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269653364932) (lf 1044926379994693640) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153060609606779068) (lf 8117396148228301717546) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14161207443) (lf 16912449588) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 882810540257738772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925315) (lf 111057922768904) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 990906273405468720) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 954868684588318748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 108864469516336) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868458) (lf 8560181039900245147660) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3227987) (lf 7674737350748855124028) (lf 3227987) (lf 3227987))) (node (node (lf 26940786663433) (lf 1135023666007867438) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832672909) (lf 1098986074036666436) (lf 14832672909) (lf 14832672909)) (node (lf 139104933028069) (lf 9002920916466635718676) (lf 139104933028069) (lf 139104933028069)) (lf 2031683))))) (node (node (node (node (node (lf 90117) (lf 1080959575597277230) (lf 90117) (lf 90117)) (node (lf 57728186064937) (lf 1117024660661076014) (lf 57728186064937) (lf 57728186064937)) (node (lf 120960239304844) (lf 1004417079401119814) (lf 120960239304844) (lf 120960239304844)) (node (lf 1135043461982863572) (lf 990873289130475540) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1206980094371930122) (lf 1116994971833417744) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 102266796662930) (lf 107764957872136) (lf 102266796662930) (lf 102266796662930)) (node (lf 1098999269653250196) (lf 846770192460890120) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 974959) (lf 8560136020396645777450) (lf 974959) (lf 974959))) (node (node (lf 1220629) (lf 16644489270) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 1004418175557320724) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852597349) (lf 1044950569250865160) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 115455969345584) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 117661972529180) (lf 188431) (lf 188431)) (node (lf 15369674949) (lf 122609505796144) (lf 15369674949) (lf 15369674949)) (node (lf 7584211023) (lf 8560226075896518934540) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 909830486070214716) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 14228258832) (lf 872488965) (lf 872488965)) (node (lf 12550758539) (lf 131955623329844) (lf 12550758539) (lf 12550758539)) (node (lf 663631) (lf 122609506025552) (lf 663631) (lf 663631)) (node (lf 136905775554745) (lf 990883183661023270) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1140973579) (lf 9298239956233342550032) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 134155384815624) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 127550328537096) (lf 138003407855819) (lf 138003407855819)) (node (lf 1827007) (lf 846774590507466800) (lf 1827007) (lf 1827007))) (node (node (lf 3691175955) (lf 16644685902) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 1004410480183771174) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 666609717912698892) (lf 16040927463) (lf 16040927463)) (node (lf 3522863) (lf 7674728338052042227762) (lf 3522863) (lf 3522863))) (node (node (lf 8191210140627507527822) (lf 1116988376374165544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581701) (lf 1004411580500721714) (lf 581701) (lf 581701)) (node (lf 62129722695729) (lf 9002776801278559600660) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211625) (lf 891820485607211076) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764803079) (lf 6420223621556246741008) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 1135023667215827008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1522279351784587282) (lf 882782497342062600) (lf 1522279351784587282) (lf 1522279351784587282)) (node (lf 16980599027) (lf 7305793449980110340134) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 1004410478438940684) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 936849882931986440) (lf 14832853149) (lf 14832853149)) (node (lf 3162371) (lf 882808885621522480) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 6420223628153316507676) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898730652) (lf 1004400584847409194) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 136904835915945) (lf 990868890009862156) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178813) (lf 8117414170323392626744) (lf 3178813) (lf 3178813))) (node (node (lf 1876137) (lf 1117024660258422824) (lf 1876137) (lf 1876137)) (node (lf 663561) (lf 1098983324787834936) (lf 663561) (lf 663561)) (node (lf 1990771) (lf 8560090972305744085012) (lf 1990771) (lf 1990771)) (node (lf 3228021) (lf 8560280150977884684358) (lf 3228021) (lf 3228021)))) (node (node (node (lf 5033271307) (lf 963865987432955920) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446953) (lf 1135043460169957466) (lf 62126769446953) (lf 62126769446953)) (node (lf 8929206034056095482002) (lf 1044916484389896200) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 9003056034351061729318) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114359947894926) (lf 131953073193006) (lf 114359947894926) (lf 114359947894926)) (node (lf 105565532897448) (lf 1004393986301149204) (lf 105565532897448) (lf 105565532897448)) (node (lf 942183) (lf 936856480001851400) (lf 942183) (lf 942183)) (node (lf 3260685) (lf 1098986069003108400) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 981870486713958428) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171361) (lf 122606955888682) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181262891) (lf 9002839847275296391180) (lf 7181262891) (lf 7181262891)) (node (lf 3342661) (lf 990893080339775544) (lf 3342661) (lf 3342661))) (node (node (lf 127004935774343) (lf 8855274920576303972398) (lf 127004935774343) (lf 127004935774343)) (node (lf 15772246155) (lf 891820491177246788) (lf 15772246155) (lf 15772246155)) (node (lf 2007157) (lf 846758101054357524) (lf 2007157) (lf 2007157)) (node (lf 783705504496336912) (lf 9003056058540317540434) (lf 783705504496336912) (lf 783705504496336912))))) (node (node (node (node (lf 90119) (lf 116561117970467) (lf 90119) (lf 90119)) (node (lf 15637749927) (lf 1080963973643681844) (lf 15637749927) (lf 15637749927)) (node (lf 12322920481182758518798) (lf 122608834936902) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7986896951) (lf 1098959680724369428) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537246859) (lf 8855301925681393827856) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376620322962) (lf 111063492804616) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 999917328870719638) (lf 990885382684229640) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105583) (lf 8117450191423830261802) (lf 2105583) (lf 2105583))) (node (node (lf 1243022086335799314) (lf 131953878499386) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 9224227824150620029082) (lf 122605479493652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 120953527566344) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 1098999263142838320) (lf 3227943) (lf 3227943))) (node (node (lf 1319055) (lf 1135023664799907868) (lf 1319055) (lf 1319055)) (node (lf 6912860231) (lf 122610311200816) (lf 6912860231) (lf 6912860231)) (node (lf 16175194347) (lf 8560280119092047478796) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 936852083834486844) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 16644177936) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 8855301946572114755638) (lf 129205167055019) (lf 129205167055019)) (node (lf 925777) (lf 1099000918718709842) (lf 925777) (lf 925777)) (node (lf 136905641238713) (lf 8560090982201348735014) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154239499) (lf 10469408796) (lf 3154239499) (lf 3154239499)) (node (lf 65424767508503) (lf 1004393985764278284) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956933029675162) (lf 846774590507466760) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056893) (lf 1044932977064558640) (lf 1056893) (lf 1056893))) (node (node (lf 14429642887) (lf 2031828) (lf 14429642887) (lf 14429642887)) (node (lf 11658900734477227950108) (lf 936853736994242598) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040911047) (lf 8560036924712169029644) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 9002893911361545863218) (lf 3227955) (lf 3227955))) (node (node (lf 270365) (lf 864783491727261736) (lf 270365) (lf 270365)) (node (lf 7047094343) (lf 105015306715186) (lf 7047094343) (lf 7047094343)) (node (lf 111225344864161882050265136) (lf 882786895388868628) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3244397) (lf 7748569367438147846212) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11208351879) (lf 7084306408210998558736) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 1117024661869035584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 118211795902611) (lf 990868890009567240) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315739) (lf 8560181054193896308774) (lf 16846315739) (lf 16846315739))) (node (node (lf 44531361882121) (lf 119858042454056) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 1004413776973873164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053717661) (lf 101162317971464) (lf 139103053717661) (lf 139103053717661)) (node (lf 3285391) (lf 945859281344233520) (lf 3285391) (lf 3285391))) (node (node (lf 8043618171440365453450) (lf 954855490448588828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1004406082405629994) (lf 516151) (lf 516151)) (node (lf 136905372803241) (lf 6789203536828359393292) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375425) (lf 7305793459875714990136) (lf 3375425) (lf 3375425))) (node (node (lf 30239724216359) (lf 864786790262145070) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1004411581171810364) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 7453313349478921994260) (lf 8255332435) (lf 8255332435)) (node (lf 3252619) (lf 936859780415881290) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10403029131) (lf 9297942718657935556624) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333628944) (lf 122605478772744) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 134704470319301) (lf 91262686642184) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067049149) (lf 909820588183650346) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570207763) (lf 12482723892) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261800) (lf 122605479002132) (lf 136352328261800) (lf 136352328261800)) (node (lf 1925349) (lf 1098986069003108360) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 1044943972181000240) (lf 3490065) (lf 3490065))) (node (node (lf 121506572181645) (lf 9297978754052024352796) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151776) (lf 122607492284464) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16846250155) (lf 9002857861673805905932) (lf 16846250155) (lf 16846250155)) (node (lf 3293515) (lf 7305793462074738245692) (lf 3293515) (lf 3293515))) (node (node (lf 819750800968704134) (lf 8043645202929371578414) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027415693) (lf 1004417079266902084) (lf 14027415693) (lf 14027415693)) (node (lf 1675407238955417652) (lf 8560172037099036901396) (lf 1675407238955417652) (lf 1675407238955417652)) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 136355548889123) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 1080966172666970164) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 1004423676739420234) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712130775) (lf 765703203366191142) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940485) (lf 8855364976076177129488) (lf 9731940485) (lf 9731940485)) (node (lf 33538661834773) (lf 122609640030216) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 101158828245000) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 8117459198623085019178) (lf 2056431) (lf 2056431))) (node (node (lf 117108525670547) (lf 14228652096) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026805) (lf 105014500917286) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 134148204101640) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 6936804531906789441586) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 9298239962830412316700) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 14966161456) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040943823) (lf 9003056020057410568204) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 8560280145480326545468) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 6862891436130552741904) (lf 13221601413) (lf 13221601413)) (node (lf 1400973) (lf 9298023806540972556346) (lf 1400973) (lf 1400973)) (node (lf 16174948559) (lf 1099005865245966440) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315284664) (lf 8117396146029278461990) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745239183) (lf 14362574876) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 105012756086796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 990889780730806280) (lf 8389369947) (lf 8389369947)) (node (lf 1056833) (lf 882806686598234160) (lf 1056833) (lf 1056833))) (node (node (lf 3959660571) (lf 2031830) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472891) (lf 1044957720237375526) (lf 139101174472891) (lf 139101174472891)) (node (lf 15503777959) (lf 8560054939110678544396) (lf 15503777959) (lf 15503777959)) (node (lf 3178809) (lf 8560235103986494619698) (lf 3178809) (lf 3178809))) (node (node (lf 10805813393) (lf 8855256902879259574312) (lf 10805813393) (lf 10805813393)) (node (lf 7047012361) (lf 1004406083345154104) (lf 7047012361) (lf 7047012361)) (node (lf 132507192074449) (lf 1044916484390125588) (lf 132507192074449) (lf 132507192074449)) (node (lf 3285391) (lf 9002947964452679057476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 1116985076228620304) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 119861130461274) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 81367081844744) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 8117504232420335550502) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429036952849072140) (lf 11677368366) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 35737953558569) (lf 1044912086343737356) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827031) (lf 909830483788398600) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 1098981670956531760) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 7084333436405832597532) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 1004413778987139114) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425576) (lf 9002812825677532119052) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506497) (lf 8560181064089500958776) (lf 3506497) (lf 3506497))) (node (node (lf 88859811084653856798556166) (lf 1080959575597154350) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328513094792527882) (lf 945860937725395004) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662547) (lf 828743702544842772) (lf 16443662547) (lf 16443662547)) (node (lf 3375485) (lf 8560280156475442823248) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11476885643) (lf 116557896646672) (lf 11476885643) (lf 11476885643)) (node (lf 32439150206995) (lf 12818186248) (lf 32439150206995) (lf 32439150206995)) (node (lf 121510330671253) (lf 909818389160312840) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664395965) (lf 93465736511530) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013707411) (lf 14630469684) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232299) (lf 1004403881905946644) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 108858899480584) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 111057922768944) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 8855274910680699322396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 614467) (lf 122608163455024) (lf 614467) (lf 614467)) (node (lf 68727060930661) (lf 8560172032700990390284) (lf 68727060930661) (lf 68727060930661)) (node (lf 3490127) (lf 882808888305942588) (lf 3490127) (lf 3490127))) (node (node (lf 1035927981531652230) (lf 1117005968963125294) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832771269) (lf 1044942878508122180) (lf 14832771269) (lf 14832771269)) (node (lf 139104933028083) (lf 8560181044298291658772) (lf 139104933028083) (lf 139104933028083)) (lf 1736771)))) (node (node (node (node (lf 1204359) (lf 9664102416) (lf 1204359) (lf 1204359)) (node (lf 10994736881380117200906) (lf 1135012667535654964) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125297806) (lf 990906280049344592) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781975) (lf 882796790993518630) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537246853) (lf 1135023663994601488) (lf 10537246853) (lf 10537246853)) (node (lf 64325524332597) (lf 7248273416) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 111055640854536) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023647) (lf 936842188229836842) (lf 2023647) (lf 2023647))) (node (node (lf 116558702747794) (lf 16644571200) (lf 116558702747794) (lf 116558702747794)) (node (lf 68723570860085) (lf 1004403883113906214) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274567) (lf 7231790286609372577804) (lf 7047274567) (lf 7047274567)) (node (lf 3326251) (lf 8560136024794692288562) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 6862972514117985091624) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 860290894866645042) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 9002758786880050085908) (lf 16040714415) (lf 16040714415)) (node (lf 3228003) (lf 7453376426261984362564) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1105927) (lf 8043483056850111528976) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1135043458022473786) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 747674506507681800) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 7305757421183091310630) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 138548935098396) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 860288693293219852) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 846777889042399240) (lf 14832853205) (lf 14832853205)) (node (lf 17249018097) (lf 990893079265738800) (lf 17249018097) (lf 17249018097))) (node (node (lf 10537361547) (lf 138553095848026) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 1099000915765919782) (lf 12953559197) (lf 12953559197)) (node (lf 7584161833) (lf 846753699786522636) (lf 7584161833) (lf 7584161833)) (node (lf 3440955) (lf 1098976173398786098) (lf 3440955) (lf 3440955))) (node (node (lf 319523) (lf 8855301938875533361192) (lf 319523) (lf 319523)) (node (lf 860229) (lf 1004418177973239864) (lf 860229) (lf 860229)) (node (lf 132507124957392) (lf 6936777493816350752788) (lf 132507124957392) (lf 132507124957392)) (node (lf 3506545) (lf 9003056050843736145988) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2751602697) (lf 6862972500923845558288) (lf 2751602697) (lf 2751602697)) (node (lf 35737416622097) (lf 136355549708400) (lf 35737416622097) (lf 35737416622097)) (node (lf 8929206034056162730178) (lf 882786895388639240) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329366109) (lf 8560235097389424853030) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 114909770817677) (lf 113261375242286) (lf 114909770817677) (lf 114909770817677)) (node (lf 106115288719529) (lf 122604942622732) (lf 106115288719529) (lf 106115288719529)) (node (lf 843877) (lf 1044938474622779400) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 945863679390810160) (lf 3293449) (lf 3293449))) (node (node (lf 51131384569877) (lf 9297942725255005323292) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221944865) (lf 1004423674591936554) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976939) (lf 7674674273965792755724) (lf 7449976939) (lf 7449976939)) (node (lf 3195205) (lf 7748569360841078079544) (lf 3195205) (lf 3195205))) (node (node (lf 96218610196615) (lf 8855256906177794457646) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772278987) (lf 105015977803836) (lf 15772278987) (lf 15772278987)) (node (lf 16846315731) (lf 7674692292762348781588) (lf 16846315731) (lf 16846315731)) (node (lf 3359103) (lf 9003056057440805912656) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1155085) (lf 8855256889685120040976) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 105015708942344) (lf 102816619585683) (lf 102816619585683)) (node (lf 990909030104334484) (lf 91266713174024) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1139548161054572732) (lf 9002839863767970807850) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 1004410478975811604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 990906273405468680) (lf 1990851) (lf 1990851)) (node (lf 3473693) (lf 1044949469739221040) (lf 3473693) (lf 3473693))) (node (node (lf 8117414157133615890572) (lf 8043645193033766928412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663171) (lf 111063492804656) (lf 1663171) (lf 1663171)) (node (lf 1639378441399517284) (lf 891789699281633292) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277139) (lf 8560181066288524214332) (lf 3277139) (lf 3277139))) (node (node (lf 57727649128487) (lf 1080981569990950958) (lf 57727649128487) (lf 57727649128487)) (node (lf 120960239354052) (lf 1099000917779185732) (lf 120960239354052) (lf 120960239354052)) (node (lf 139104933028053) (lf 8117504222524730900500) (lf 139104933028053) (lf 139104933028053)) (lf 2031811))))) (node (node (node (node (node (lf 155653) (lf 14227505187) (lf 155653) (lf 155653)) (node (lf 57727649128457) (lf 9298239972726016966702) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 1004423676470984774) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498644) (lf 9003001981259928535060) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1206980094170578948) (lf 7600923328666862616592) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133053390700723) (lf 122608700391432) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804116164807) (lf 882798990016725000) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093889000144529899582) (lf 846770195682263082) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 29139004465171) (lf 105565599039546) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260109995) (lf 1004423673115541524) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 115455969345544) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 1098993765584617520) (lf 3522847) (lf 3522847))) (node (node (lf 10551816850932691550222) (lf 981901277469032476) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 14295801989) (lf 115461539381296) (lf 14295801989) (lf 14295801989)) (node (lf 7584210991) (lf 936825695555420172) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 7748569363040101335100) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 14362476560) (lf 1409359877) (lf 1409359877)) (node (lf 15772115115) (lf 138552693194804) (lf 15772115115) (lf 15772115115)) (node (lf 7583965263) (lf 1099000918584492112) (lf 7583965263) (lf 7583965263)) (node (lf 136905775456441) (lf 1044926379994775590) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140973575) (lf 1135043455203901456) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796967) (lf 860268902083624972) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 7248150536) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445859000902036996286) (lf 882803388063301680) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 1753300) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 1004411579695415334) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 9002677717688710758412) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 7748515314347014651954) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 9297942731852075089960) (lf 1318945) (lf 1318945)) (node (lf 7047012421) (lf 936853737799548978) (lf 7047012421) (lf 7047012421)) (node (lf 70926084186193) (lf 801722100888240148) (lf 70926084186193) (lf 70926084186193)) (node (lf 3228009) (lf 9002902928456405270596) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2617368583) (lf 756683905725431824) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943849737030778894) (lf 1080981571198910528) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12470512453668770955282) (lf 891789696731021320) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16980599019) (lf 7674728331454972461094) (lf 16980599019) (lf 16980599019))) (node (node (lf 9346855575561) (lf 105564391079976) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 891817738975625228) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 945857082320945160) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 891816085010481200) (lf 3195139) (lf 3195139))) (node (node (lf 12550627467) (lf 756690502795198492) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 860288695306485802) (lf 1564735) (lf 1564735)) (node (lf 136905372803301) (lf 1044912086343614476) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244349) (lf 8560136028093227171896) (lf 3244349) (lf 3244349))) (node (node (lf 1876101) (lf 9298239969427482083368) (lf 1876101) (lf 1876101)) (node (lf 7047094281) (lf 1099000916973879352) (lf 7047094281) (lf 7047094281)) (node (lf 7852679251) (lf 9002812830075578630164) (lf 7852679251) (lf 7852679251)) (node (lf 3277173) (lf 990900776921169990) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033385995) (lf 8043564121643404345360) (lf 5033385995) (lf 5033385995)) (node (lf 62125695639569) (lf 1135043461646352496) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510330785989) (lf 81371108376584) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672121417788) (lf 828755793683021866) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 114359947894924) (lf 16644423726) (lf 114359947894924) (lf 114359947894924)) (node (lf 1116998273120780456) (lf 860280997248581652) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 942187) (lf 990899676335603720) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 909835981346619440) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 1080949679992504348) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197728441) (lf 1098983323848310826) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943819) (lf 7674692288364302270476) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 9003002001051137835064) (lf 3162443) (lf 3162443))) (node (node (lf 100617059360903) (lf 1116994973846683694) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1004411581708681284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329415221) (lf 9002857866071852417044) (lf 68727329415221) (lf 68727329415221)) (node (lf 10469269532) (lf 1044956067077619804) (lf 10469269532) (lf 10469269532))))) (node (node (node (node (lf 155655) (lf 116561117995072) (lf 155655) (lf 155655)) (node (lf 128105521160359) (lf 1135007169977434164) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912858300615) (lf 1099000917913403462) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986798647) (lf 765703199339659302) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537246859) (lf 1116998270368350224) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286643) (lf 122609103093768) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951382) (lf 1044928579017981960) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105567) (lf 8560172049193664806954) (lf 2105567) (lf 2105567))) (node (node (lf 1243022085866012676) (lf 16644522042) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9224227824150619963546) (lf 1098983322371915796) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16443580645) (lf 1098999263142838280) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 127550597431344) (lf 3309863) (lf 3309863))) (node (node (lf 1564833) (lf 136353804419100) (lf 1564833) (lf 1564833)) (node (lf 5302181895) (lf 127556167467056) (lf 5302181895) (lf 5302181895)) (node (lf 16175194343) (lf 990868891083964428) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 9002947960054632546364) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630683653) (lf 138548129792016) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022219) (lf 136353670414390) (lf 129205167022219) (lf 129205167022219)) (node (lf 663569) (lf 122610311331932) (lf 663569) (lf 663569)) (node (lf 141303956185273) (lf 9002812839971183280166) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5301985295) (lf 100066027552796) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 860280996711710732) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 882803388063301640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067521) (lf 97863783039024) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429905047) (lf 16913170556) (lf 14429905047) (lf 14429905047)) (node (lf 11658900736126696718364) (lf 990896932522786854) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911015) (lf 747674511205515276) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 8560181060790966075442) (lf 3309875) (lf 3309875))) (node (node (lf 4362346513) (lf 1080956277062271016) (lf 4362346513) (lf 4362346513)) (node (lf 5436399625) (lf 122607492759602) (lf 5436399625) (lf 5436399625)) (node (lf 111225898279995991998988336) (lf 909808493555744788) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3260781) (lf 8117504248913009967172) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13355835527) (lf 7600815242275805528080) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 9298239982621621616704) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605361361107) (lf 1044912086343319560) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315707) (lf 8560199068592405823526) (lf 16846315707) (lf 16846315707))) (node (node (lf 44533509398541) (lf 131952670539816) (lf 44533509398541) (lf 44533509398541)) (node (lf 1515577) (lf 1004417075508805644) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 1098979471933243400) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 990895278289027120) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 8855193845887406506012) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 882810541734133802) (lf 516143) (lf 516143)) (node (lf 1117024664621465828) (lf 7231925394598193938444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408193) (lf 7674728341350577111096) (lf 3408193) (lf 3408193))) (node (node (lf 56628540203047) (lf 927837185984856110) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081278475) (lf 1004413780195098684) (lf 50033081278475) (lf 50033081278475)) (node (lf 7718199347) (lf 7674674278363839266836) (lf 7718199347) (lf 7718199347)) (node (lf 3449251) (lf 8560280153176907939914) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476770955) (lf 819734300642934800) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 105014500835336) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 828753594659684360) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304224719069) (lf 936842186350526506) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5570453523) (lf 12885426228) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 860285395295158292) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 936857579513495560) (lf 1990885) (lf 1990885)) (node (lf 3522833) (lf 108858899480624) (lf 3522833) (lf 3522833))) (node (node (lf 121508719730837) (lf 7084387479601361141788) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231119008) (lf 105015708942384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772246187) (lf 7305793435686459179020) (lf 15772246187) (lf 15772246187)) (node (lf 3342667) (lf 7453367414664683094076) (lf 3342667) (lf 3342667))) (node (node (lf 1035927981531660455) (lf 8855301942174068244526) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14832722117) (lf 945863686705791044) (lf 14832722117) (lf 14832722117)) (node (lf 1675403390463279156) (lf 882786898073387028) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 12885426211)))) (node (node (node (node (lf 1138821) (lf 85771570872336) (lf 1138821) (lf 1138821)) (node (lf 10994520702000933650442) (lf 1135009369000722484) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 1044946177043005514) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130743) (lf 801731996492890150) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537279629) (lf 1117005966949859344) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299827) (lf 122610311200776) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 103358119936008) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 8560181056392919564330) (lf 2056415) (lf 2056415))) (node (node (lf 117108525670533) (lf 14362869824) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738222026781) (lf 860285396503117862) (lf 35738222026781) (lf 35738222026781)) (node (lf 2007269) (lf 666609713886167052) (lf 2007269) (lf 2007269)) (node (lf 3195179) (lf 7231952437086679138354) (lf 3195179) (lf 3195179))) (node (node (lf 1564827) (lf 1135043456009207836) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 134153237332016) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943791) (lf 7231871355800711905300) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 990895279363031100) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 7084252365015470014480) (lf 1220741) (lf 1220741)) (node (lf 12684976269) (lf 136353670447162) (lf 12684976269) (lf 12684976269)) (node (lf 14027448465) (lf 134153237332076) (lf 14027448465) (lf 14027448465)) (node (lf 1121531563521933496) (lf 8560118003799113007142) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892722831) (lf 119857237147676) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 122604942131212) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 1044932977064558600) (lf 6241869853) (lf 6241869853)) (node (lf 17249050873) (lf 909828284765110320) (lf 17249050873) (lf 17249050873))) (node (node (lf 6107144219) (lf 16913186940) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 105014501408806) (lf 12685107357) (lf 12685107357)) (node (lf 9076870068535266164902) (lf 765688909715030028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326265) (lf 990889781804892210) (lf 3326265) (lf 3326265))) (node (node (lf 12953329821) (lf 7084387486198430908456) (lf 12953329821) (lf 12953329821)) (node (lf 663621) (lf 882810542673657912) (lf 663621) (lf 663621)) (node (lf 141303419314385) (lf 81371108605972) (lf 141303419314385) (lf 141303419314385)) (node (lf 3375473) (lf 8560280149878373056580) (lf 3375473) (lf 3375473)))) (node (node (node (lf 891803995751956615) (lf 9297915697060171284496) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 35737416622121) (lf 131955758366832) (lf 35737416622121) (lf 35737416622121)) (node (lf 120410953375891) (lf 801722100888010760) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298289549712696230074) (lf 8560226090190170095654) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429036952849072136) (lf 100067235512366) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 35737953542185) (lf 1044940126306500620) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 936852081955274760) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 891820483057057840) (lf 3178761) (lf 3178761))) (node (node (lf 51129505521685) (lf 963865988238262300) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564847) (lf 936853737262678058) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465768) (lf 6936804511016068513804) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3522881) (lf 9002902921859335503928) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120682653817520134) (lf 1135002771930906670) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328519691862294538) (lf 1004418178241675324) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 9002839851673342902292) (lf 16443662515) (lf 16443662515)) (node (lf 3391869) (lf 990906274479308880) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624369291) (lf 1080943082922737680) (lf 13624369291) (lf 13624369291)) (node (lf 92484965266054652776169490) (lf 14965669896) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 134705007206549) (lf 936839987327189000) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153060609606975708) (lf 1098971775351783466) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161191059) (lf 16107044916) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 860290892853379092) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 1098987168514752520) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 1098989367538040880) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939732) (lf 1116994972638724124) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 680003) (lf 107764957872176) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 882782500026875916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539279) (lf 9002893916859104002108) (lf 3539279) (lf 3539279))) (node (node (lf 1384489) (lf 981901278676992046) (lf 1384489) (lf 1384489)) (node (lf 14027366541) (lf 107764958199876) (lf 14027366541) (lf 14027366541)) (node (lf 136905641320661) (lf 891794097328144404) (lf 136905641320661) (lf 136905641320661)) (lf 1736899)))) (node (node (node (node (lf 1204363) (lf 100065222246416) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 116562057609268) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092566125265038) (lf 1004423677142073424) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781943) (lf 891803990382477350) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246853) (lf 1080981567977685008) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 12818677768) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 114354578391048) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023615) (lf 990885383758381098) (lf 2023615) (lf 2023615))) (node (node (lf 116558232961156) (lf 138551351017536) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570860061) (lf 860290894061338662) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274535) (lf 7674512144379207122956) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 846774593728774194) (lf 3359023) (lf 3359023))) (node (node (lf 1826967) (lf 7084333443002902364200) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 1004406082942500914) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855513644349823500462) (lf 765693303735009300) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260771) (lf 7674737355146901635140) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1006706695) (lf 8855139796094808195088) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 954876383585747008) (lf 26941189349415) (lf 26941189349415)) (node (lf 63228026183699) (lf 76969035268104) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615707) (lf 7674692302657953431590) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 95668786282536) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 1004403881369075724) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 882806686598234120) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018049) (lf 1044936275599491120) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550643867) (lf 16644964464) (lf 12550643867) (lf 12550643867)) (node (lf 16980123837) (lf 105014769352746) (lf 16980123837) (lf 16980123837)) (node (lf 13282160193960349040680) (lf 882782497342357516) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473723) (lf 7231970454783723536440) (lf 3473723) (lf 3473723))) (node (node (lf 352291) (lf 9298023796645367906344) (lf 352291) (lf 352291)) (node (lf 565257) (lf 1004423675531460664) (lf 565257) (lf 565257)) (node (lf 140753663541456) (lf 7231925398996240449556) (lf 140753663541456) (lf 140753663541456)) (node (lf 3539313) (lf 1098986069003436100) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9740061023700435124228) (lf 7084333429808762830864) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62126769446959) (lf 136354073329754) (lf 62126769446959) (lf 62126769446959)) (node (lf 8043744303020015894674) (lf 891794094777597960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329366077) (lf 8560280133385698639910) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87970662170764) (lf 14228504622) (lf 87970662170764) (lf 87970662170764)) (node (lf 136902151184567) (lf 1098983321835044876) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 103361341259784) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 990899676335603760) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569869) (lf 837755296490618908) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1044940128319766570) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255283307) (lf 8117396131735627300876) (lf 8255283307) (lf 8255283307)) (node (lf 3227973) (lf 8560226100085774745656) (lf 3227973) (lf 3227973))) (node (node (lf 127005338443943) (lf 7084387489496965791790) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893197963) (lf 122608163848252) (lf 13893197963) (lf 13893197963)) (node (lf 16846315699) (lf 7748479269057321205780) (lf 16846315699) (lf 16846315699)) (node (lf 3383707) (lf 1098992666073202768) (lf 3383707) (lf 3383707)))) (node (node (node (lf 15944059559941) (lf 7084387473004291375120) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 122607894986760) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653364884) (lf 1098969576328445960) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153060609204125884) (lf 7231970447087142141994) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14161240211) (lf 14228570166) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 1004411578487455764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1089999768121016514) (lf 1044949469739221000) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3490077) (lf 114356457701424) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 8855301932278463594524) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 122609103093808) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868452) (lf 8560199054298754662412) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3293523) (lf 891816087560699964) (lf 3293523) (lf 3293523))) (node (node (lf 31338833174537) (lf 1135024765519495214) (lf 31338833174537) (lf 31338833174537)) (node (lf 114362766885004) (lf 909835989198389318) (lf 114362766885004) (lf 114362766885004)) (node (lf 136905641205973) (lf 8560226080294565445652) (lf 136905641205973) (lf 136905641205973)) (lf 116558701813788))))) (node (node (node (node (node (lf 286725) (lf 14227628084) (lf 286725) (lf 286725)) (node (lf 10920940896786848227336) (lf 864791188308672564) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 44535523139655) (lf 1044943978019749958) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135041812513980628) (lf 1044916484659019796) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1206980094371930116) (lf 954868683783012368) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 133053122240658) (lf 108864469516296) (lf 133053122240658) (lf 133053122240658)) (node (lf 118211661586583) (lf 891806189405683720) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105595) (lf 7305793452179133595690) (lf 2105595) (lf 2105595))) (node (node (lf 29139004465157) (lf 14228602938) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010609527555859234970) (lf 1044940126843371540) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 1098993765584617480) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 1044956066809086000) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 1080980469271363612) (lf 1319067) (lf 1319067)) (node (lf 1026937276495052932) (lf 122609640030256) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927727) (lf 9002947933666353479692) (lf 7449927727) (lf 7449927727)) (node (lf 3539291) (lf 8117504244514963456060) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630585349) (lf 119856431841296) (lf 4630585349) (lf 4630585349)) (node (lf 15771984011) (lf 1135039055815114804) (lf 15771984011) (lf 15771984011)) (node (lf 5436465169) (lf 1004423677276291154) (lf 5436465169) (lf 5436465169)) (node (lf 141303956283625) (lf 91266713255974) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3154255887) (lf 92369446043676) (lf 3154255887) (lf 3154255887)) (node (lf 31339772698647) (lf 1004384090159480844) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 134148203610120) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 936846584397054000) (lf 2105473) (lf 2105473))) (node (node (lf 14429642899) (lf 14631469146) (lf 14429642899) (lf 14429642899)) (node (lf 11658630518499585720348) (lf 909832139229970470) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15638257863) (lf 747674507178983436) (lf 15638257863) (lf 15638257863)) (node (lf 3309873) (lf 8560172053591711318066) (lf 3309873) (lf 3309873))) (node (node (lf 2214830097) (lf 819747494782468136) (lf 2214830097) (lf 2214830097)) (node (lf 4765294601) (lf 1004423675128807474) (lf 4765294601) (lf 4765294601)) (node (lf 62129722499121) (lf 828743699055116308) (lf 62129722499121) (lf 62129722499121)) (node (lf 3178861) (lf 7674755369545411149892) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2617434119) (lf 6715371526736136437776) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 8855419045659984740416) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 909804095508938760) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599003) (lf 8560172046994641551398) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143082815497) (lf 14228455464) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 1004411577950584844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353237) (lf 990893079265738760) (lf 16980353237) (lf 16980353237)) (node (lf 3219847) (lf 909830483788398640) (lf 3219847) (lf 3219847))) (node (node (lf 14698111115) (lf 6862945485923151052828) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 1004403883382341674) (lf 532543) (lf 532543)) (node (lf 132506789388457) (lf 76973062094860) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326269) (lf 846777892263657528) (lf 3326269) (lf 3326269))) (node (node (lf 15302197380) (lf 819750793317351470) (lf 15302197380) (lf 15302197380)) (node (lf 860169) (lf 882810542942093372) (lf 860169) (lf 860169)) (node (lf 7852679219) (lf 6936804515414115024916) (lf 7852679219) (lf 7852679219)) (node (lf 3309941) (lf 1044943972449714246) (lf 3309941) (lf 3309941)))) (node (node (node (lf 5033517067) (lf 8855220860888101011472) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446929) (lf 105012755791880) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007206611) (lf 1098959680723648520) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067245789) (lf 846770192460939306) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1204243) (lf 138550143057966) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 1004396185324437524) (lf 136352328261814) (lf 136352328261814)) (node (lf 106994141370981130044981282) (lf 1044942872669356040) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 936857579513495600) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 1134992876326256668) (lf 88521223348365) (lf 88521223348365)) (node (lf 869299194305118368) (lf 1099000916034355242) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040943787) (lf 8560136003903971360780) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 1044936275868319800) (lf 3244363) (lf 3244363))) (node (node (lf 127005875364007) (lf 954868685796278318) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027415749) (lf 909834889686761540) (lf 14027415749) (lf 14027415749)) (node (lf 1675407238955417700) (lf 7305793440084505690132) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 10469531676) (lf 9003056064037875679324) (lf 10469531676) (lf 10469531676))))) (node (node (node (node (lf 155659) (lf 131955623329827) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 864793387331960884) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967755) (lf 1004417079669555274) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130803) (lf 7674611237864660615206) (lf 16712130803) (lf 16712130803))) (node (node (lf 1155211) (lf 9298023783451228373008) (lf 1155211) (lf 1155211)) (node (lf 31339638579221) (lf 114362027737096) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553853078) (lf 93465736462344) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105535) (lf 882798992701292586) (lf 2105535) (lf 2105535))) (node (node (lf 10182836931262867980292) (lf 138550948364346) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9224227823600260169882) (lf 1099000914557960212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 127550597431304) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 1099005860212703280) (lf 3326247) (lf 3326247))) (node (node (lf 1826977) (lf 8855419025868775440412) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 127558314950704) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 9003001976861882023948) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 8560235109484052758588) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 6420169578360718196752) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422538) (lf 954868686601584698) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7583965201) (lf 1099000919389798492) (lf 7583965201) (lf 7583965201)) (node (lf 1153058410315284712) (lf 7231952430489609371686) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956875) (lf 105563585773596) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 1004396184787566604) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 891810587452260360) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056881) (lf 1098976173398310960) (lf 1056881) (lf 1056881))) (node (node (lf 963870385950048390) (lf 14631485530) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559227) (lf 1004423674323501094) (lf 12953559227) (lf 12953559227)) (node (lf 16577781959) (lf 765688905688498188) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 9002920932959310135346) (lf 3424565) (lf 3424565))) (node (node (lf 270353) (lf 1134999473396023336) (lf 270353) (lf 270353)) (node (lf 860231) (lf 1099000916571226162) (lf 860231) (lf 860231)) (node (lf 111225898279995991730552880) (lf 936830091722620948) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3309933) (lf 8560226106682844512324) (lf 3309933) (lf 3309933)))) (node (node (node (lf 11208417415) (lf 954855489643282448) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 1117024662808559694) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410819158163) (lf 76973061799944) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846250203) (lf 909818391442309158) (lf 16846250203) (lf 16846250203))) (node (node (lf 44533509398537) (lf 16644374568) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558581) (lf 1004418175020449804) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135028616763703452) (lf 882808885621522440) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3318163) (lf 1044938474622779440) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 9297915703657241051164) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581247) (lf 1004410480452206634) (lf 1581247) (lf 1581247)) (node (lf 9150666052579048063144) (lf 8117369110137863028748) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440961) (lf 8560172056890246201400) (lf 3440961) (lf 3440961))) (node (node (lf 88858040197222780681601030) (lf 116559909912622) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175328519692063694914) (lf 936853738470637628) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577896691) (lf 7748461254658811691028) (lf 16577896691) (lf 16577896691)) (node (lf 3187075) (lf 1044946171472969802) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476787339) (lf 837748699420852240) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 122606686879752) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 846767993437601800) (lf 134704470319253) (lf 134704470319253)) (node (lf 141304224719037) (lf 990885382684278826) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10134659219) (lf 1736756) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487979) (lf 1004400583371014164) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 990900775847247880) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 990902974870536240) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730829) (lf 954865386053386268) (lf 121508719730829) (lf 121508719730829)) (node (lf 565315) (lf 122607894986800) (lf 565315) (lf 565315)) (node (lf 1126030764498567338) (lf 7674728317161321299980) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3359055) (lf 7674728343549600366652) (lf 3359055) (lf 3359055))) (node (node (lf 1035923583082487942) (lf 1116998272381616174) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13624713357) (lf 1004418178778546244) (lf 13624713357) (lf 13624713357)) (node (lf 13724936101522781798452) (lf 9002893894868871446548) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 12885450816)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (node (lf 10994736881380318601250) (lf 116561117970484) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532684431) (lf 122609103372362) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 828753594659766310) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537279629) (lf 9298086833846011674640) (lf 10537279629) (lf 10537279629)) (node (lf 64324987412501) (lf 127556167467016) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696388745191374874) (lf 107756703318024) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056383) (lf 8560199070791429079082) (lf 2056383) (lf 2056383))) (node (node (lf 85771907383428) (lf 119859653066816) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311931) (lf 1004400584578973734) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876165) (lf 6789068428839538032652) (lf 1876165) (lf 1876165)) (node (lf 3244331) (lf 9002839868166017318962) (lf 3244331) (lf 3244331))) (node (node (lf 1826971) (lf 783718697629237288) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 134155384815664) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911055) (lf 8560036929110215540756) (lf 16040911055) (lf 16040911055)) (node (lf 3539297) (lf 1044938474891575356) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 954848892573417488) (lf 13221666949) (lf 13221666949)) (node (lf 1548429) (lf 1135023666813173818) (lf 1548429) (lf 1548429)) (node (lf 16174948497) (lf 134155384815724) (lf 16174948497) (lf 16174948497)) (node (lf 1153058410315186360) (lf 828753598149492774) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222795) (lf 131951865233436) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 860285394758287372) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 97863783038984) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 936849882931986480) (lf 17249050865) (lf 17249050865))) (node (node (lf 6107389979) (lf 131956025983066) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 122606687453222) (lf 16980091067) (lf 16980091067)) (node (lf 1908841) (lf 801717702841729036) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 9003001997752602951730) (lf 3359035) (lf 3359035))) (node (node (lf 12953329809) (lf 8855274917277769089064) (lf 12953329809) (lf 12953329809)) (node (lf 7047094341) (lf 1004411580903374904) (lf 7047094341) (lf 7047094341)) (node (lf 1153054011731804368) (lf 1098959680723877908) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3457393) (lf 990899677409542212) (lf 3457393) (lf 3457393)))) (node (node (node (lf 22541129293831) (lf 783705503489703952) (lf 22541129293831) (lf 22541129293831)) (node (lf 26941189333009) (lf 138552828133500) (lf 26941189333009) (lf 26941189333009)) (node (lf 133605092909203) (lf 828743699054886920) (lf 133605092909203) (lf 133605092909203)) (node (lf 2072701) (lf 936839989206581286) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849055752) (lf 102266258800686) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1405154423445291048) (lf 1044957718492545036) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 761937) (lf 945859281344233480) (lf 761937) (lf 761937)) (node (lf 3211529) (lf 909834881834975280) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 8043564128240474112028) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 1004417077522071594) (lf 1581121) (lf 1581121)) (node (lf 1117024664621449384) (lf 7231952416195958210572) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3547567) (lf 909828287046959160) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952352403462) (lf 6863008546213539004462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1004423675799896124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 7231970434992514236436) (lf 16577880275) (lf 16577880275)) (node (lf 3416479) (lf 9003002014245277368400) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624500363) (lf 1134986279256490000) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 105015306240008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704470204565) (lf 990883183660941320) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153060609606975676) (lf 9002812842170206535722) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12013723795) (lf 2031668) (lf 12013723795) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 1004406080929234964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 1044946171204288520) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 945870276460675120) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939724) (lf 9297996768450533867548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1614019) (lf 122608700391472) (lf 1614019) (lf 1614019)) (node (lf 1639371844329750628) (lf 8117459182130410602508) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162451) (lf 7453376421863937851452) (lf 3162451) (lf 3162451))) (node (node (lf 31339370061863) (lf 1080980470479323182) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832771213) (lf 122608700719172) (lf 14832771213) (lf 14832771213)) (node (lf 139104664576213) (lf 9002902902068126203924) (lf 139104664576213) (lf 139104664576213)) (lf 1753283)))) (node (node (node (node (lf 873778601320824964) (lf 102264245534736) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11745452171) (lf 1080977167783411764) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 1044949475577888848) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 909818389160394790) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155205) (lf 9298140877041540218896) (lf 1155205) (lf 1155205)) (node (lf 64325524299797) (lf 14966161416) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 115454224236552) (lf 121510733439131) (lf 121510733439131)) (node (lf 1958111) (lf 1044928579286925354) (lf 1958111) (lf 1958111))) (node (node (lf 954848892909928580) (lf 14228766798) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738221977629) (lf 1004406082137194534) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986798631) (lf 8117234002149041668108) (lf 7986798631) (lf 7986798631)) (node (lf 3457327) (lf 9002857882564526833714) (lf 3457327) (lf 3457327))) (node (node (lf 1564815) (lf 954858789788827688) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 882810542271004722) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 7231889370199221420052) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 8117459212916736180292) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1543577607) (lf 1116978479158755344) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 1080980471687282752) (lf 61026049810471) (lf 61026049810471)) (node (lf 1522279352254488642) (lf 828739301008310280) (lf 1522279352254488642) (lf 1522279352254488642)) (node (lf 8389615675) (lf 8560136018197622521894) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 11274715176) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 1004406080392364044) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733455517) (lf 891813885987192840) (lf 121510733455517) (lf 121510733455517)) (node (lf 17248952513) (lf 101162317971504) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698127515) (lf 138554572243056) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 122606955397162) (lf 139101174472861) (lf 139101174472861)) (node (lf 136905372803303) (lf 909804095509233676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 7305757431078695960632) (lf 3506491) (lf 3506491))) (node (node (lf 417827) (lf 1080980470076669992) (lf 417827) (lf 417827)) (node (lf 7046995977) (lf 105015709368376) (lf 7046995977) (lf 7046995977)) (node (lf 1153054011731804368) (lf 7674647256766074994708) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3178869) (lf 8117504250012521594950) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1138699) (lf 7600842263873569800208) (lf 1138699) (lf 1138699)) (node (lf 62125695688721) (lf 1135039061855010928) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929188018558074372242) (lf 936830091722391560) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329235005) (lf 990883184735125542) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 114358941237388) (lf 14362722350) (lf 114358941237388) (lf 114358941237388)) (node (lf 136901614297257) (lf 1099000914021089292) (lf 136901614297257) (lf 136901614297257)) (node (lf 942181) (lf 1098981670956531720) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 1044942872669356080) (lf 3195149) (lf 3195149))) (node (node (lf 85837127663781805736280084) (lf 864776894657495068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288176160) (lf 1044957720505810986) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7315742795) (lf 8560117989505461846028) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 936849884811231288) (lf 3260741) (lf 3260741))) (node (node (lf 100616656707719) (lf 954865387261345838) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772377291) (lf 1098983325056270396) (lf 15772377291) (lf 15772377291)) (node (lf 16309182643) (lf 8117414150532183326740) (lf 16309182643) (lf 16309182643)) (node (lf 3506559) (lf 990907373990936658) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9887580933094851559428) (lf 954865385248079888) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 105015977410568) (lf 133602945163411) (lf 133602945163411)) (node (lf 1098995421161226388) (lf 93461709930504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1056879) (lf 7305757423382114566186) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 14362787894) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 1004413777510744084) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 114356457701384) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 1098992666072973360) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 9298023790048298139676) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 114354578513968) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 909804097791148044) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 9002902924058358759484) (lf 3342675) (lf 3342675))) (node (node (lf 57727112241161) (lf 8855419035764380090414) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960239353996) (lf 1004413780866187334) (lf 120960239353996) (lf 120960239353996)) (node (lf 139104664461525) (lf 936830093601931284) (lf 139104664461525) (lf 139104664461525)) (lf 116558702075932))))))
set_option maxRecDepth 524288 in
private def p34417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4042257c4d1095d12ae26884aa8953134425444ad89a212b2895c3792255440e1be9102a293145485550bf836a42fa827c4d3209d415e1a99056a28f143430050b181d209dc858810ea28b1efc2f6514381ea047a37ac7890dea04328a0c50d0a9e44fe27986008e231f3438847318f9a1cc289ec5910b7144ee10e8306a27304f40b8513782ae313a89ac1eb03da44ce00984e9038d44c63b087c6a25f06d41b5512da18a1f1a895c0530a660e7a894c0bb016e007a893cdb11d9a055c6a14ff9828a3fe222fc37d08bd44961aa80b32085448e099815ea24306ac3cb815f0dff1d5c37f511f8c920c2288ec5290aa5446e2c6858b09f9446666d8c4d02ae318a88ad115187344640ad815d1871446663081571895445e294854ea22b3164620815919b1444e27e854f212e41ea888c6890d2219d222fc5df08bd443e35b867688bf03fc22f510d92360c54486510b86f615b427e430b86a20c2a884c56100c2139c10c87a10e371d2438d51079206233c169891aa20b03d4230510389a2134c22d4a418a6214b43524a35843a0c2213bc1bf04ed27be12f89ee9313262451a831514814406324830aa1ff15840de9066a0f71adc83d50fd86fa117a36dc7890db543ee35a90970ced40de1bc852707351c7629481ec8b9340dc38e451f814e090a157c51f0b920abc27381d50da61e82186c351061943e61a88649061943de09e817684a30d5412850f5869e06d41b350e7a1ce43b210ac1bd00c20852879c8431096097442850f1849a43be2cc859509f943b60de8061043543ae10482c703e543a61f2840f0805439e81986dca1cb439464980cb1a71439606680cf187d438e80688f6a1c300d408b50df8d221a1c31b50dd840a07e469550db98f632940fd8d0ea1b31aa433150d786a217442ea830ea05b0dcc2b1902d21a1435601590cca1a70d442e885d5061143460de80670435433e30185d308f543362848380a19714242b0836f037a0184015821b0e260e023b0c7890ec1432628b8039038d431e28a8600a18b1e2437a50138ec61bde3a486f68e2f13c427986548dd314cc80941318d7219e2091c431035e1abc2c2834d014e0bb43c587910fba1ee4380871d0fb61ba43db90c30486034c06a85ad0b5e084c28e804100c2008c2b0850104361c6438b87890f961b343cd870b0022139c0ea81230c16061434281310c760c32861c585069a097c0538240a18302cc07050bf867e42f635c836aa1771ab41ae50b98d5e10c426c50b7836e0daa85acd3d046e3b0a835c06120d51e8e28387a2a167171c074810d04ee42c607286eea15f425c35a86a4a15b189431686a48e53019c10c40e58f9e1ca206fc0e50316037a855c035038d42a612c826310b9429e07f84628eb71b5c3ad50a5804e008c6b7507f868e41fa851c379009a02fc1cf50a1803e406413f82c6a13f1d2c84ec7dd0e39426e3c690998fae1be284bc6450c8613f284ac5650b390db61a786bd05ba0db2849c34f06d94246286862b0a9d423e0db80e4a11b161412c85ae8837135405f841aa117192c22684aaa11302cc06f5087836241fc842c4d90ea61e4e3ca8792a1071af432185f321030cf433b507f83620d8283ec641026e0bea83dc58b0d4941e626883510ca61a9283bc1c7007200d424150758bbe03fc1435073816641c60db80dc82f7173c27e86110c0905e60bc818702f5419e27390670af51b5e3e886d68c7316442de46358c721a2431a506f8d6e19d2836c65b0af541ae01180cb010141a627390678f4e1f3c3cc50658b4615da831c5a120c3157c2bb505f8ac215da82ec65d0af1416e2bd90598eba1eae3e587aaa0ab19742f74713a0aa1c4a365c6cb0f8a17ba82bc61f025a0b1a82ac7cf0eb1414e285802d07014146075810ea09f187c096848c8de71ecc37947658eca1f3c36e504d8c42189c352504b82b2021a824c433208f163c2de50458316062412886990591410e2c882508243191c255411b8242005c08d50418a52083415dc2bb0afb013c0f845798afa13742bc45c1a076045a2ddc5bb0d16170281fc55f0af540f627e859d0ba21a9281dc0f101de068a20dc59b0835093e1aa824e8cfb13542cd841e8cf719ec343867c8e1f135420d46d38da61c3a81cc6850b5e1f6c81bc7dd0f6940d63e787648003001c000851d03a540ce3e78712a05f158481747a38cba15ea39ac6d30e691dee365877a8d8f1b1c3d150318ece1f2c3bc502f8f4e15ea816c3d320571b3c38c50298af6409e3b287cf0f4d1dae1fa8ec88e131f44384424b86aa092a367c6cf0ed51cce38487d10e291c1e3e78706870f1c1c3e7873286ef0ddc1c350258f961c5a811c0d720431e4480fc7b90dd140760d9809102e5406e093812b003d40660948125003d0dae1a7836aa02f191c09f84aaa02b029c12d80d4a027014c0f8501189a210cc1ec841aa01f1cdc3ee87d286bf0d1c1af460981e60a1a301c60909da180a806c91b20170b3c48150099aba032466350078b52169c7b3500581e6400e2ea8286a00306240c881769fff062c0c981769ffb0ad41734ffb89e609f40f94ff98d1e1a1c111830c9fef1a3c343813d0615216e12e826710b53fd67fa85a70b423b3a7faced10b523e5a7f9c04b009e068a7f8c25d04ce21a27f7c68d0d0e05242554fed805e047a7f5c1b106b9) (ReplayFast.packedGroup 6 0x1bee06a86fb02bd483616d909324071a243459202a4171bf439f520983de0b2237cc4b90df1481e10f824ea3330764126824b0d324662902c3e9095d480e0ec8251233306641644fef829246647f75201888e413a8ffc53300a60e728fec3c70b5d468e19791a2a29f02fc8a751fb810247e63738762840f016c29d8206a3ef1b3438c51f58ece1b228f9c231049d47c60e48537042147be34b8678a3db1944112830ca38b0d448e251eb88ee0dda8afc1b122bd47a6079811ca3cf13ac27b8604a3af088c8eb47838f061e328f2c35f02c21bf43a951e38152034a8f0c6b70c71477e08f814101e644028eec511041e42aa8d1d1a3043a0dac0c3818b233d476e3499180a3b3062c1b551d784f6007a8eac5110aa5474e35f90b6a33b04cc8ce51d1827204ec00f519d863a467285ec1b72179421e29d805b210d473e34486910cf1473637387b0a397082c8a451c98c2e1a928e3c58908114716326830b2387176435251c18d7e0daa8dfc589048146f60da90f6a3770eec76151b98d1609428dbc02b010946d62b5822ea367194418651b1888e12ac348848ca35f1e2c84e90c3235b084c11c51ab82660c540b051a986461ab41af4587863a161a8d3c5470b71469625c86ab09b1468e10e86870d160c340c99180a3431e443db901f0f16427413280a70b0a423428f81ff01a9048e12f8122a33f4604349830ca33b18fc17e519b895e466683a830aa32f144c1bb51958d7e16fa8bac13f22e9027604e811502e5464e80c82c8a32302b4205518f8126022400f518da31a09322c3c63f02660d2425c86ab03561e2c3c6873721321ecc17e82fb02be05843328663205a01842b085c701d215dc3d3903301ca1e6410c82770c1a161c3ce518d83b2438a8c5c43104ce457a8aec58322b94626054840b076616ba8c3c35f22d6034a8c2c64d02820a0418747d98b0a09743ec51838166460610e824e8fb345bc8ac85ac8dff1bfc3ec517f83de0b2a884d10909b145f629481eea2f7149c20c5179827e12b28bbc63d093145d61ec84aca2c706ac8b1517387ba01e233fc1490ca612b22d8c09901c116ae2d8867f0b5545c60d584d8a2df06a48b6c6b106bd45ae3758752a2d302cc12751678d660d7a8b2c1591b65458e85c909b02c145860599150a2bf1acc842835ea2bb02a4204515b8f6e16ba8acc7550f79455e26c91558f261eea8a9c0b3043a45462c8824ea29f166c127508781aa421c2d746fba03e1bea8a6c511223945163bb9144a27718f424b51098cca43c63d9878ca1d742e481080d4a1d31c6c38250cd806a42ee28881c6a1673afc7328eb3219634e2854c113003d42863668702a04710c481190b88f3f06143cf50878dda1ef283dc0a901a941b62c8824ca0971d043cb504581fe177c144502d8cc6141c332412386a2048a80ac1bd22113fae1bd90e8946b43ac0f747e186a64282157c1bb055d1f7e1aa90f08fbb06fc85947db804a04323ebc02920951f56283906c868f0d1c84347d186a244ea3e7c64520f51f36033902c8a3f0d3428f47cb86aa28d23e2c26521511ee61a390ba8f2b0dbc86647298ac61ca23c4c6bf0b791e160c6904484eb06fc13a4361868e0d82120c34d0481085e0de8216843706f410d4219837a08621ebc37307ad0f4e0d6901483ab06ec0ea41d1837607420e9c1bb03a5073e0dd81ce83af06ec0eb4243869a090a1a5c37307a50ace1a582b285630d2c15842f986920be2122c34d048909e60df82788eaf0d1c7f5435d868e0d721c0c36f0701110e1ba8442887f0dd421f444186ea1102380c7570e011d563ab87548e831d5c3a047238eae1c8a376c7570dd906163ca81848dfb1e5437e47738f2a1dca3a4c7950f091bae3ca86ea80231d2400847478e921d1a373c7490dcd1b363c486cc8dcb1e24372477d8f121df23dbc7b90f6d1dc63dc87708e3f1ee438f472f8f9a1cba3d9c7d70fa91e0e3eb87828e731f5c39c479d8fba1e72368c7dd0da11e063ee87808edf1f743b747378fba1cda3d0c7b30f891d9e3e587668e8b1f2c3a246e18f961b82392c7d10e491e663e787988d871f3c36147778f9e1dda342c7e10d091e7e3ef86848f3b1f6c34244e78f3a139a3cdc79b09cd1e663cc84e68e0b1e8427347038f3e139a0c2c70303091c0638281848da31c040c240118da20042366c6cd00211b2636480108d8b1b1400846c38d86004237cc1ab09b21e343eb86f90266057c3ea863f0cc61e2c3ee8737052e0bea8a5c3e5223f103420142f786920bda17dc34905f50bf61a482fc87a30dcc1e843d586e60f521e7c373079d11161ba8444a20b0d4488f412189a20482880c351220143461be9104a17306bc85c507f8d6641fa860c56321a1429e0db90c0a117177c853505386de414a83ec34920f9410e268908aa02f0d5482144c5898a405a126c3550499094e1aa8252883f135420f44a789a2129a1f2c37b07c9106626a8418883b135420e42c586a60b12164c35305910b2e1a982ca88b70df422d430f86a20c3a184c35106110c1e1a8830688c70df4231445d86fa11721cec379073912462698490891f134c247448d89a61232161c35305850b1e1a982c6873f0de41cf439b86f20e6a1cbc379072d0e661bc839888c30df4230448989a61222245c4d309150da61a7836886cf0d3c1b350118b1e)) (q (ReplayFast.packedGroup 6 0x4c00d811c85cb0d4c1a782e485170d441a9835503d607b400d828aa5530d441a98355050a0a0c27992a7803607ca952c35106a62fe44b58b9ea54701b411752a180c2020294fcb350a362a1a94ec35106aa4a562b68077045d4a3e2b08798a4e7431408751eb8ac60d2a3edc20921550a2e279828a8bdb03a414b85ed225a1f6a2f6c503052e171c2f64b3586a60d54598c53300a607ca596c0670ac60f52595c06301092c860b883f902e92c761a88353163303fc2ef828a962b00e4589c51706ed2b8601c83769553043489685ec94db10dc07042179626085c350819f0d1e0634536802700462c8455483f51656038c2de8b350b4e033c414421786a21a84347834f042e2b8459a8b15163a2cb458991eb16322cc42dc928f0b4628645098095062a259258ccb13042e2b8458a8b1d165a49cc107929516314a3e589821715c22c5458e8b2d166a1a843478355069e2cc42dc928ea52b0d3c1ac88ec962b085c11b8b1523d72aa458991eb25294a5e50c825b13a54a560cf818d01ba206a58acaa916262cd457092730d42067c347818d162a2c641078a6d01ba2cc42dc80c90b4620a259cc50120c92c561a88353051e0a7458a4b2d86a20d4c14f8293162b2ce458a896b8baa0a1210bcb35165a085c59c835306a2487458a86970d1e0d3c4b58b1d0cee0a5432e8a1b12ce2c4618a8a1492d7085c59c8507165a0d4c1a8921d162a0d3c1a1865712d608dc5888b1315521584030857b0f5e1b9404091eb819229b2596cb3506a60d4490e8b15042e25ac588814d167215848f5823702da2aa459680610faa49e68e68084a3d72ce434b83510d1e2c7433b82950cba0bbc50a496b967249cc34b86a10d1e0d541a7823116262cd433b8b1d052a197450d89d506b2097458c8a27041e16e210bc35106aa25ac10b811b029a47ac58882331552021402f8063252947ae0a68b2701422aa2593c0610109085e59a896b08ee2c8428487950eb21d7481987ab042e08dc1188aa9162201842b0927892d72cd48f586e70f621b748198217963a0d4c1a8921d162a0d3c4b58aa904662c4c58882ef0ac2430410b8b27252e4a745968661146609742bc529d88ea4a6e0b5811aa52f1a5c34783f10cf125ae58e835306a2487458a896b165a4a5c58884750236133401a851506a20d5430384f7045e4a6600e811ca52f0bbc876c56121d925ae03d869706a21a3c0c6819506a612c40ae866102ee19e44b5897704de259a8f5c0350a2a08c458886dd206608dc5548061166a158410c86e70f624a5c2bb850923d62c8294bcb13033e06341a7825d04be03744105295964e15b4117527b806e49ea949c50f06ed4a4628686049fdb05ac7f6528f8b4628644e9825b10e925764af895d062e259a946c5772517138429e52898a4e0e72943c5cd01da110a942c46f250703d408e528191e612cc47c527b8a2647aa93cc351069e15ec04292758cae05341a15273a4ea0d4c1aa834f24e649bc58a90c9164249d459c927915c24a04016927b0b8e09dc37a872ca4f749bc14b8b14a4f32ce41a88353069e487401a927b162a071c148851116320b9693c82e4a4ef00dc1bb5273a4ee281c4d39273138d49d61a9834f05c649d2940c35106a6039c0748283162949d693a834f24fe2c62868c5d321a149fe45f82d311d949f61a9834f05c549ee01a81c70a2223dc93cc68f06a61a741a782e30c6149d61a9834f24de2c5493b8b39052249d293bd26f162a0d4c1a7914915c20a3c93ac2e3163149ce12a8b12a4e314540e3526f86a20d4c142828309da49b600b81c6a4d70c843dc479d869218fc3ce51878d6206b41339186a4d313cc1cd84570921499e35d854b0b71470e2ee91c2a4cb18fc3325207803e44a490352638bee17fc8775261849e094411081dd09f9497e2c2842f04be16ba92ec18b0e1d471e05691c6a4b71a2434c85b8a1e312cc31e86ab0356469419290f0a4b3025c0d98176a4af052432984aaa4ab1ad42fd8632a4a702bc058801ea4a345ac1b0524f826618fc17d524d866e43e2925c61d0595492635584b309b1491e19d836aa3c706bc21391e2a48b06dc921c2e1247d490625c8160a47f1af484942fd83560bf291ec12d092103f625988ba81f303f407c81a2a477111c24450a98a8e16ea046c4c9013a05dc0ba808d215148e609e830ca46f04fc3c3c3df095904de31e86b3026e12643c387810eaa1d043e9875720fa0a443314a4f928212cc49c41398992027409c801e912b22544508427149d22562188425112948d62cd80bf083945ce05c91728e9b05a481d47398e721d328b3c1b122cd48ce2168423112948c62668678a41704f488046418baa18122abc1ad21861ac484e874b06c10bf60998641096a0bf490581608aab15542748556a0430f9420040d3a042034a917c0bb03ca09427f7c6871fdd48b6223848ca44f489c0a18282a45701040ea52158b364852913d075244e0a12914d20b02bd489e2ee84aaa44b049416147718ee21e42911c0a1066a43da09cc139022605ca910c26f20f9487e13782faa43b03cc141521b825a123a878d0f10cc527ce05480a713e544263559108a43309440ed81e505d1485e8948250a427484c223869109550dee1be837b0951485605f8250a427111c254848d07c2406a908c3e1028e12b2907c01b022d) (q (ReplayFast.packedGroup 6 0x1abc5c7826504b2098c41288df122a42dc8c1890895af456c3a84909867623c4188833d121222cc37c893495332e3c34f81a109a6082459982511532237c956823d15ae08cc5af52ad80f60684269818f01ba032441252a9847a074a952c4d309a2170c2e28acf253f03d4231445d89a6134422e529d81e64382881c5d32205117607a845ca5170df48455273877e29a291ec98b096626128f2c65302920c325a8c55f116b14245a840fd81fa22d2862c6bb0c6d415602481d2a05314a45fe4c3589ca11122e5c5cb0b9a0bea619c6f30dc5308632384a6983f4a2c2ba4c1b880a301a604c0630101301e031855f06952b1614f8ac502ae1f1c862905097fb0ad40f84be38c9219da5efc51d24552f4e38486c497870ad41434b798abe42825b2c6f702192d8630f923c96b3018c2af902906952d561118145060d2b761a8834f02da2b725a4c2a515752cd635984d88da31b443a54b0d83524792572c2a5177d2ab60768aac95bb19cc1a14a8b8a4e2a2a556c5cd088909e60078278954b15842bd4aa18f421eb23a1c27901ca1d0a545c40d072d299e08786f30ebe0e02506c4950889138e271827690132cd43d7857a839b085c1a8835306aa2a5c5648283050a49bc00e84f7045e07345568b0d15ba2d9411b8bdf172a08f42f48bc3041e2a841df8c328bd30d541a7829916f107361a8835305060a1427b8355003a08bc2e180e715162b2454b8b5514ce2a940e682370bd22b020e6ca9715922a2c1a98351050a13dc1aa8283003a08bc5338aa50b86039c5aa8b1d0d2e1a3c33b81cd169a2d645b08b48839b0a742b081cd0cba2f1c2f4c02d053a2aa20e6c21703760d4c1aa89d5141a20240e687990f7e17a2552c2170d2e1a3c1aa8aa515ca08dc33b8af515d20a6c5e94a6786a20d4c141828509ee0d5400e822f24de2a2c5648a97042e1a5c350868f14ce2a945788ae5046e083c33b8af515d22c1c2dc865d047a168c5024a6786a20d4c141828509ee0d5400e822f01ce49bc5458ac916aa2c7410b86970d1e299c5608b4d046e19dc5e38bfd16e92f4e32e823d13a9299e10b86970d1e0d5453382370cee2f8c5c28bd316b22ff611e829f0cba2752533ca6715752f8e34b868f0cee2d845d8820f14fe0efc5ec4b61805a0d441a7829f0cba2b1450a8a1b0f8e0c549394ad9966a1f1a545cac9186a2a5c5fa8b0915b22ff45df829d042e0d441a98355069e0a1427b8a8b046e2d845ed8be317212ff6937820f153a0efc6184a67841e299c1df8ad497c708f45bcc35913952d565aa850b0a0e2fd25aac35106a62ab4284896b18692d461c08577a0b215da59ac76120a52b261a8835312d52b162e29054955b09b49524a9786a20d4c90e4a8b86a20d549514a878ac21f52203c063092a0f52145c085096e40fa10bd2bd15160a2c10b8ad500462a5a10bca8b0516085c59a840700462b12203c217166a0ebc543428b95164af410b8b350516009c956428b95920a2c95e819f031a2fcc1fa80e3080e2e32145cac9257a085c59a86a1033e1a3c0c68b5117c62a1c1fa85b70516038c5bc8aad18352d4610b8b3525620ecc1d583f5151d0a2e0cf818d01c62e04556828b04662d52564ca8b15922d425d2cba5004e008c5604ba5950600ac5334b5195b2008c54e4ac9a57a085c59a8ac907ea308461883ab18112b26564802715392b2610b92bd17f92a2e95e8217257e2e945458ac917222d445fed2b317e52d4610b92bd0d42067c347818d07ea16dc61080e318622a742d480cf253d2b2695e8217166a2b249618b8c95932a2c5d292bf257a085c59a819f031a2ab407183f525622fca556caad080f4af45f9840707de3052556c2170d421a3c95e85b9166a168c94f92b307ea0ebc60080cf150d101e3508217166a067c1e4841f0d1e4af42dc8bf3180e2a5c1fa8c1f0b4e101c067889295172e9495f92bd042e2cd45458c0707622a5a545c6a10d1e4af42dc819f031a03745fe8b510ac2157c5568a8b167a4a745bd4a8b8b462a2a556caad253a2b22545c217253e03240668a83151e0f9c545529f84120d4c1a7888b10f64aa495a8875059e2e625fec217166a30241d98a9c96a32d442808217166a0ebc8328b7896a3085c59a87af0dca2b1494f92c3075e085c59a8a8716a2032494e808100c62ff294fc7a90d8e1ebc3728217166a0184040929f25872de41d98a72a53f14040fa85a301924a7c29e50f3a39a40fa562ca6707662b1260dc0cf21e52f3e38c86e5164d2e9610b835506a644d2145c21705164af459a86a10d1e026411b85b9174a2a1c5418a7714fe0fd41f782ef151e2a2c20387cc974b2f3c5cf8b6907ea43cc0678ba4979f0d445e78b7517ea2f1c10285a305de26da5e7c69706a21a3c1fa83f90cf24b0c96380cf18422f3c60d85a325894b1e34786970cf20d445c08b9116e22e242d092c585de198451c52c386a243cc5c08b9116e2168496150f386aa0d3c10290f2a5870bbc44052bfa57a085c59a92bf25594b0612f826711b14afe95e8217166a0efc1d38c06a57b085c1a9835504161c7295dc65b207d4ae61a790e2a56f01840318b4d253a2f9a874c56321d2430295ac35106a621d4440826f10f54ace59a92b197c60ecc541411982da046293fc26704be279a4d3d27f134d4abe27b8600a55b2a5c1d28a86a557) (ReplayFast.packedGroup 6 0x2b1c4ff89088aeb06f4280928e83a3001c48486950d1a134c0cb84d514ca278432b86750cf24524118823703ea49341a08aaf15b62ad497885610a02168c55c85750f4e1c1c9648abd03a22aac8958ac713ff0ecc53441d18a3a08f415281d093c3299400389090d3e1a540d0868d032e134451c8a61162608dc11985b9049e0c3452f8b050a2a4bc43ed89ff185a2cdc5c98bdd16c62eb411e82ef096627824ffc1970d2a0c340d0869f049e27fc5c58ba717ae2d6c59785a305de08f44f149ff83421a7c12784d10cc22dcc58f89ff16952c4e484869f03421a342688ad115b6196c3308adf157e145411887db049e2abc2dc8ab5155627fe11e85a3096627fa585c0a102352c1661b8c2f0cc22f82530c68d031e298428a909316162c1455e8bc1177a08dc3308bb296171a3434d8636960b067434d86010baa4ad2530ca5f15be30dc6178661046e2f8252fca5f0cb6197c56d823717b9297e5688c2d0cba08dc5eb4a5b850e0c3a51cca65000e242434f86950d1a063c0cb85b9160a297c52d8ad1185a08dc11985a306d62f5c1868a4d14720c4c5134a5f8d3e0684346818f09a229842d18adb046e08cc1b5824f25c2292252dcb0509a6134452f85a30b522b6c52d8c23046e08cc1f58bdd16c6305c58581bd06e60df484592e325e62eb45fb85c305de14148744a5f89a6297a582c4d1156a2e4c5c58237046614045b98b3f16262df41f580a1160a2e0a589c561207e019c3d39033206a43041ea82ef092a2dac9678b869617305c24a8c28960b1684407c80f132529965828b0b000e2a9c484869f0d2a0684346818f046e08cc04c8af70cf22bac12785b906d619842d18a4d140a096c4514a5588ce440a003cbff14aa29940034b018cb6179a532ca6512120eec96692f695ff0dbc543905921a9299693d8aff08e6299461783e709ae3092532caff00f61a6c93d868d0c5e1a54239867512121a7c2dc83e70342063c26a80e1112a30745c1865b0b46299252ac90914aa001a54fc1f52191296e26984d50a3a146c9764a55a59a0ebc605480f896a29822bbc56120c90a2e0a68084801303cc08b400785162c042bb89090d3e1a342dc80230056008422e880f1526296c280802b0012001c2698be916ee4bf42af85a320ca1e9c3cc85c517f611d452a4a5b88e60084589480f97ee11cc589457785162c04484869f0d1a1a6c2bb880f0bc62e4c2dc862f07762fdc23983f314b616a4611480f8d3e1a342dc880e90270e048fc8084901f0a2c580857712122e4c61b8475101e16a461183f317ee0efc54f480f972601ec0d0818f153e0374407457796020a2c484869f0d1a16e42bb881308e611d460c8b9717f6168c5a84813902616842d18b8307e60eec5bb481389a62952407c0c9113115de34f868d0b722424280828b160211742bb881318222ca45be83750b8a168c60783f317d20e0440787590eba1e643d585610af22d4c32e82311799303e5be807b0342063c60780e1019a2262409c45d10262bfe01b8b129027157c1b9869f0d1a16e4484850125ea2fbc97e8b770b8a168c83287a7101e1e622bbc90905162c0423985770abe2bfa2bbc28b160211cc484850108ba204c6088b7d17d20dd42d1857721a9204e34d85e30d1a0a2c580862f08e61a7c2dc890908ba0dcc1dd850117de4bf45bb85c520ca168c3d388130f311bee0d386faa5f7147402081ff03a54be62e2865d21fd4bb6605912b166d4b6e0b684d108ea4b6a22ec46908b92c06145890914d62c041df8afa96030fcc580428b85162ffe48483c714d52c0658083c514d50a2e14592ed25f62ffc484868d0d3618bc97192f9092a0f1c5494bff92120f1c5464b2989a6135428e851b165244ac5ff52fd89a6135428e851b164644ac5f252fba5da0a2c484868d09a61a6c26a862f25ea2fa497c849517de0ebc9798be509e60e5a97cc4d309a2297297bc3af17c94bd61dd8908a5e7134c268929ea5db2424581c3c715292b86597912b18090a2e1458ae095ff2fa41df8a8c95c301ec200851315c10a2e9768b0515fe0a2c5854aad892a2ab2145c063121214042af92f3160611ac57d802b07021d643b1875d206a1b9c3d5828b07a94bce2af8909080e40d43d3855f0a02419457552ed88ee4bb2978c5d525df03cc144428b80c60a2a976c07b08014bae59391f90f294ba633085610a1215ea828c5c5225a4142973c6c90ece301a972c36b05d50f3e2af8495079d1b2e365875ea5c711b422e4b6596ca1d8a970c25d14014b7e26884d525bb01dc2b683e4a5b719cc26752d98baa0a22809c02901d60dd480990d4a5af247c2128928a5ab12cc48b52d3831e065c0508176a5a3032440a52bf89a24afa967c4d309a24a2a966c4d309a21354965c397073213c400c83e4a593046c34a819d0d1a1a6c870867501e614542fd833d0fb64b1e16582e6a58b1a543468678a5870434896d12d0bdd03f607e893b896a12e449d52bf924e12d445852bda126403295ac2c721c54ace0b9823702e9242626989090d1a46fe34d8637126502b605691bea5630b2414252ad81ba10e254cca9909b1404e8098108a2b703ac2e290a0a2ab1b8436c4b8f95ae0d825afc6af086242e454cd1550b5d24863ca91f918112426269869f0d1a24242dc89309213134c54c88c909aa248434f868d084a)))) (q (q (ReplayFast.packedGroup 6 0x29040f9538788f6120c2e98600a70b11e407a8116a707483423f5381825a4834165537f8976129a807d00f24c94df682282c6a6f712ec92b53798ba64d529acc4bf26b14c3e295930ea6ef06a418f835ca6eb13cc27b859ca6e708241655371831212329b7c2c7058a04a40f753058d261a2c982536d812e037a9b5c43701bd4da6224848ca6cf061c1b553658d261a2c9185363805e045a9b0c4c902f14d7e291854ea6bb493c18e813324514d6e291854c97a3165c5e85359889a43a29abc44926ab1234244812b07350df61be8379091148361be85df09f91e1616d920d03b21e129a9c05105954d4680d848ea69f174c302534d8ce6180a9a5c2d524d54d2606081a2a68f18f409a86630dff1bfc0af53458792471a9a1cc0f1c8d4d0609682caa243448426c533f85ba18c299ec1b317fd43f625684a7028643f2842c6b3210a1d5a99dc6610cba3d9282ac23d20aa1ccc3945339829205042304fe181d63f8299bc23d1cad4cd609682c8a667343c7dc83a71f8d415629090549d233a2474883a719114cc61d88fc08f7306a419187b89f473e8c67983a319d13e8e1de83b11f454cbe1de8f72a1b7436c703532d8d561be2995d12b2146092a994c39b0176092a971d32100a64b8a803ca1f084e21d27afd0071ebe168c7ae4e359c6a33240fd8c6c9c6b08140fc8e34a64f41141655325898219d2991c149061d4c8602981ee80db02dc036531f99ea34441d28ceaa63b168c7d84dff9bfe16a42d38e069bff37fc2d18dfca63710e4608531987ea038a98bc6db0e31416682c8794a62b1ccc0e95313847a4052988c2cb05c54c3e2088053073501b6036824aa61b364c69082971aa14c2e0cc80dca6130ecc1df8fa2a60f06dc8495305898e19d286dcc65077e37b2043c20521b5020e0438003010524860158920a6070ee47c453018366025c06e52ff9cc607e468852fd8166092a97cc2490b394bde0c3819301b94bb60d98170a5c7166c72552e1886a1672966c4111c954b260d980dc84ef03a413b49ff856a27fc5fe52b59f660efc6804be9885e2fa2930d0ef24c104de1908136a43302ec90c4feb8aca3faa3f0c4fb0fc12c062838b00958b141c5625241835649023ecc6b10fb11be618d86f88fbb0a5c3ee40d3835e034a5a9c4b516a54a96284903ea0c71404831455784ce155a04ec4c90139462e0d7918aa51f1afc8494c19825230625efc1ff17bd493e18e924ea46f130c91b51a9835246a28d2c1ab234945d62619174a1ab0dbc86a4729837a1ca23abc6b30ead001e0818006a1a311bc86844c589a21312599cacf166549ce03092698ac2086208cc0350231491e81d811ea437187c90d51ab8a4614943525189836a491a87fc4bf21fd440e28882108ee308748f2440b89b21dc420550ff888e43a609f84aa88a7192c229508b80a20e62833c191031205ca229c13f08a6130c25550658036049c93450518aca0f92449c42d0856108c44950238992130c2304e4b8a560e6a61ac6a10d32134c095848f185f01340d14c1983be0b2260bc1b30162068a608cc2f182230641d98c16982330bc6088ce30756339a617cc35183230bc60b4c3598223382617cc19078a3e7260bcc171f5d30661dc8c18985314740e94c19877e0e9c7e04c17878a0eb47d04c11982233f41d28cec98230edc1d08cf0981f0efc1d38e4a85cb4524855851105c9302e8e1828897ff135405a81a297df0de429990968fef1fdc27e4be98b0602a43a987510dd61dcc3db918901a92f5e19e90bc97a3164c27e40d384be029c21880d321710d1e3598346977b02a4214858308152e2e34586930ce92d6e35a862e8b6310d405a81b70b612d4e09a8b3783560582597c1a9235509de2e38276941b03ac5064b298ba6118a592c5d50c012c1628a8b04962714540188b058412071a56dc495186a101a567c3af14c12b2e27681c695570a7c5554ac7853a23da557c0eb021927fe00d828693c3147428d8a5f13fe4bf428c89e114ca2c92555c15b0cbe4142532c209219127fe28d851d077e27fa530c3c713fd297e34d85370d1a18dc504c4d3126527fe26984d5151244ac53749e189a613541cb4895837a08f43944811856a0a120e8cbff000f242400381d11022140428283f917ed20460e8800702d6046c0e8845d121211cc40883bb17dd20460e8800707ee11cc4848811112a300c1db8be4912b0dd434f868d07ee16dc34d84750c5e0684269818f09aa0e5c28c82370466038c44a8c23184a2f4497c8b5690230ebc484400783a2001c4848aa713fe27844848a09158e146c56d8501102228b60b6811a90232b6c56f8a2d254a117456783750d2a1a34269867721fe2abc96f8acb0abe204483349e193c22b6c484869f03421a34269818f0a2a11d496d87db14bd282656d89090d3e068434684d3031e135489589ff14122b7c96d8a5f86d62ad42dc825101ba168c51f889904b627ea504c4d509a644ac55589ff0a0211745678375254a28243df85e7145b134432b865d099e05b455f4a098a3a06ec2808a5e93c324240ce868d0d362af44f082c91556282431889ff1459297e3cc85750abe2abc96f8aca945b282456f8035145a0a9455c80f3023e23dc0b6829b157d282626992db200a2afc55c828d054a282251cc1af204527fe23992731585278626a84d32256) (ReplayFast.packedGroup 6 0x641cc49fb9d7e196c760499d948a27ea425c84b04ce0974421484b933a097c4255461a3fe09442cd93b29653120c594847aa8bf0c6c1908a2ea8bb06b41af4be9835a1ac45f4835ea8b713cc30252918a1a15342799290a8b3149c2a6545789e64e2aa2ac39728a70e74026870ea8a33b741df8ca0a89f0d0433d544d8d261a1c2dc544b8d261a1c08885b8a893131c33d5327825a486c8279213264d511e0508178a88b0824175544380f608e2a20c1cb1c3150fe7fa8ec8a87b50e42dc543b8d261a1c2de54398a8a14fc84b5437815a471c567c7730e4104462a08547212d042e5678908800b0444002810aa86b149c2a849439286253412e8948a86705640ae8da8a2cb45946a2437986f250ca9b4c6af0d5629329acc53b0b552b160148ac4a5f3159c97c53358c2e4da28c8c5892321419630b9064a643192c9ac52378c3e4cd2909c5332641482e327923686730ce4905437b86f6484a843c42f210d4b8e29692e2a86714ac27e54318a46143c2a8449f893e052a9c0d381209d50be291859ca85b064425549f784aa098c4fb4e179d7a324c70b81ff119d50ae05980dca85314b40f654279b3a0bbc6d251578d5e455c2d65425919a231412e88bca5f314b497c542399263af40ff8e16a843148ca0fc5110aa1507661e83bd1a79506e29584110b3945668ac916ca8333af475983bf1925505e62283a518994fee1df83a71f9145668ac93faa3d7019c8f5499f933e26e412e89bea82b0fe433a54138a5a07ba658c5c50b8e32c2a08c5c50bdd503ea0783c3076a325aa07cc9d077a3b62a06c25911b1502ea058c9d1df60efc76c540ba8160edc1e28c96a817328c1dc8ede961b0c545864a998d5e2a62a04cf4d19860efc7ae53039bd60ee46315095a12a336c66783b719a9425684a83c5077e3dba84ad3031ee1105620a9094a7db177c9f65407a80e3bac1d18edea80f0ebc1dd8ed4a80b328c1de8ede95af1ac456b916e961b04cc58654038d3214ac9aa93b2a8031ac41b053fb8d6216b29fac3a71af14fbe8ac916ca7bb03fc23f5379843a04f419a830c8dff18f409a84b7092d199637f8664a68b03d42f0504ba34a412c8ce523390f24e6419293ee90f34fd41338878897b12f433a4ff1a7f620f261ac73f019a1bf459b4a2b8ee64d12205c40b0d1646247f8440b9456163c2c686930d32102c7f889e903864fdc30293791265292e12d895093e7356c0648cc28df3223c192887088173fc4a0089410d5606bc3458a2b0b1e162c5258c350afe23dc3fd89f3246622e449186f909722434205832f07120da41b582090472061c0c4818b044607040e1911b00aa4f72a00cc3510554ffe8228b60a7fb0d049b253fba7e620d2807d00f233928ae61a93e490b328ac42c53a186320c6c4bf5297a6ea4e84302527fa4fe4a5c51f53f590f2096c502529784b627da8cdc88711320974430497b896625ea5a9c13d066a0c2a44ec89d111d28ae5158267252d292e9fa807b186a1a4c41593e511ca292c2c793f912462d4c9fd894096a71a2c8c488b911ee1a4c35583250df24694486878b0f1a0cbc3b7909906d20dac8e38b5305b6061c1e4919b12714fee19e85bb07ee04c29fcc4210b754fde19e84c702614fd6345820f1fe208dc1b453f384ba20ba9f6c0ff08c128ae9f68a2aa7e34e2c24853ef92fa21ee12f895290f3293412f89f090b321e442c887aa7db097c4ec53eb8d56102a9f4c33d02614f9e9f38321064620c29f3c841063e21da94bc25b13b5216612e885893f727ec42b508187220152522d29704ce097c4e549fb90ea097443849e98d261a2c840489d90d60974451486393d2227443149e993d2097c12d8a4493d327a413389fa913b222412e889c9fe330d44158a4b923627be12d88e4911b22344f78a4b04b6280a4f7cff113dd223644688a0a7cb24f447293e384be20aa960d3e32582208412e8818a7c72464414825b11c522367f8888ca7c3131c30253dd84721a4c9df93dd27454f7e849818905914f76140801ea7b7174c86353d992824cb448653d7859a4c1c87153d5844601e29e9cf470b463d129e8c6b106b94f3e295839ea79b3e2c2d18f88a7974f2c2d485a319fd4f2e67e85a71a1d284e5098a1914620c644be53c9816201529e3d29d066a4bba9e2c44b091930d661a93a4a78706c40d588ae986b026461a53c1a7820eec1e38ccea7833dc41de8cdaa77f159c1174c35a6161a6461a93bd891e24ca61ad2f726d614ac208839b072e30d40db93a8a777486c49953b98a1a4d6a9dbc50f26b54ed62468932a76714ac1cb530b83124c2a9d8c0b1025201529d4d3a912794e8627493a0a75f006400981df203201529d6c2931e2d4eae7a48dc7052e3c4a9d4c91b04ba23929d3c8ed115e0c9448e4a4992fe12d452447e198321f829a8c37d26a125de189831f064225da9c1c5d527054e9604c80dea74708e4185822ea73b03cc9ce536b81324daa9d0c4eb0b394e769ce9252a73f17fc5c5539d89f60a1a9cdc95106462752509d39b12ca0c54509539b863e0c4c4b9539993264e5e12e9395863e0c844ad4993863e0c844c953898d421a4c34f868b27114e4e1878342a7233f0c1d38fb4a71f3fac200406b8baa431a034c06b00d2068a9c6c013002a0302426c42310990c0607d830105054e2e026839aa713)) (q (ReplayFast.packedGroup 6 0xacc481478789621fec2c886b7289616e433c86750a82151c1a0892b117217dc25a84fd0f0e24e211ac8f7046a20ac90a8923084e164412682210426094405d806f0342062c0c983570ff60b9c3fa868112811fd63fd904b117224ac05081388d0316441aa86b7289616e435285410a8e186427e4235a24a458405981c903b2084c48182b3123606dc11a80dc856709bc18981b10d66402ca38835d0d021d3c39882b28fe7468c48d826304c224f48a9882a8fe3438c842477d836a52da3a0c35711ee438c935473b8b8a03ac55444998286113c2544349a07604720bec3390616193430340d79cca3a841778eb081a303440be80d6834f13643c18498820f0d2446381a7125224ac35e810710462fd4458834f0fea412448f84270efa470438f873b031e23bc3a085450a7e18ac02d87f1064a43ec49647f18a7e15143128cd519b216cc85690af294e133a3a0c92b034e24a408388230d7a412448f84270efa1c7c47782dd11fa0d244638bf511621fd43a0913d0b7224b446e9429064a095ca2047418d7a50f4841910f0bf22a0a1a4c1a7125224ac35e854b05c20da49fc877c834f2fd445881071046069c218877d0e761d04a4a807b235e237447791a3120e2fd44588107104610c4996892d06321df449586bd06d20d2416e826f11f91df65fa88b1067a0cbc49688ef265a241a3a0c107104610c45fa88b1034e1ceca4a80d30f1a237484c91a3120e04cc59b831911dd1cee49586bd17ea22c425c873b12591cf61ef90fc8e7712c425a89270c8e19e238fc6bf06d11a0e2c493ea88871924098434997ea22c40838823048a12c425a81310c8e249a122c1332172458c3c5807b0e6e08e410982f683970cf4a4c4107820e24aa0c1d48d2435041e12292450d7a06dc85b832f06da424c48382cd11fa23bc1378bf511620c94099863f05f61cec39b87d30e5e1d041a481cb0306030c3f987f10b62026448f868312521aa486c858324ca40b42f286850ae218343cc870321921b743ac877d0542414c08381052542110c6a690751ae11a0e04c8437211d060e0c181b706da24aa0c1c183048b2f5c496418391fa06dc5fa88b112561af492290b72126231c477832f059a241c8ce826f0e761cf4398871f0306026446e90a70842412a0e5cbf5097222c20c1c1cb05620acc0c1868304892fd64958bf38d7a46225f8c4e909e6181a5f6c09528552f9e349869f0d1646ac8484bd385ba185431b4bc789e213dc144936e976b150c2a484fc974b0df424681a301ea494a5cfd1f901052dd628485050a163fa25a6c4f109d6153a581d04f0dd12b1690d9213246d2b0630a82c69507446c2dc49db97a6074a4ebc21706a20d4c1aa8b75158a2d345818ba5158207345cf89db150607e411b8bc705de275c4cd82a5041e2ed24edcba5039a2e7c5ba8ac516062fd41a886a10d1e0d4c1aa8bf30b72168c4f189db04de274a5d2cac5169a2fd45ba8b0324e61c6437292b700f62a0c5d28b1981920202562c23315822dd456280c915052be6014815701092b161aa8351252a2f9c5fa82331582157c1188bc7158a2e7c5d28bf118122fe437387b10f452b161a8835316322b2454b8bed17f22b1457c4bf186aa0d4494a8be717ea08cc56092b706e6085c0dd8a83174a010460486dd206a1b0c1ea80ed01d2124c5f690d115f12e9e00e8015022d2c0e10b823d16992b86a198d1502b634ea568d1cd164d1b163628b031212533c1d48c048d8b1b1460e4a95837a018436146c58d8a53345f846c58d8a2424a678c0507622a52362ca9507ea2b4429b81d10052532c616850113c20f9c609855f00c60dcc26984d109aa2b841d98c0514c206ec1cb83990d8a0044279801b0e121c142318bdf184e0a8c2e68287174d533e26984d529555336a668a9495c3134c26a804100862b82a66c4d309aa0efc1d3890929563012a65c0eb01d22e9c9678c26a9931a7c34685b8a98f17ec5ad54c5903a207c137881aa987171422254c18286040298ad315043152fe35f85b8a97b484c05f948ca977184c24454b98bfa17d427e54ab8a4e0e5a0a3c147295552de19d91c0a96b06dc1b354b388d61232a58c18b251d52be0a48653061552b63299174a957050c00f537f87be4dfaa54c3d90e1d529e325864f09f952962c7870ea947149430b84fca9431adc2de549f806e11b41bb549d84762cc2a4dc6bb28d9513e266944ea9331ae41b443d58abe0f52a4bc4b90646462aa4ac6af09b142160d89084a92717cc2fc8bd0a9230d4c30a86a4a91b014ca46548f8a8a14fc27e4ff39fe607ca743ce871d1a0ecc642548d8a660e6aa45c05b1035522630d848ea90f13c42758552a90b470c142548387463262a40ccaf074632b2914c13324524672a3fc5db0bae1a92a3ed0370a4e4e2c0299016a8f714a40f854798ba2173c3525477841a4472a3ac5150c0d51ce0898115225151c6167826f0eae1ce417c546f8d7618e28e9c6110c1e13f211ad1d3046a4582928c1ad24a151b6309862e8ecb30243b28c06a4a3494406a540184ce5002a35c6bd260d50f634986b9287951a635a8674a4ff15e48e68082a10f184c24749bb8b0a029c84349a180664a4a428c01b0735212e42589a110a2096c4dd519ba4fe466aa02d405078e0eec64b5467872e4ecca32c52f0d49518e8d5854c948b) (q (ReplayFast.packedGroup 6 0x8ac0bf82b31056099c132891b119e42fc8d1878503960cf445c890d120623dc142836b063209bc78e818b0b4609441068f1a856708ac070893d011a1fec05982b3217a246c13188cf0386498217bc26f1e250ace0468bd7048a02cc128808d01c224f417c88cf03b2240c188824f0426246c35891830682243447b90e3117209bc9bb81330e720bda0bfc0e1127a0234122817e8457038449e808d048a08ac0bfc6b91236099c131882b119e02cc8c1825102fe093a115c08d0c86038449e824506aa0acc415826712360cf41b5822b0ced0ace12280b304a207241aa808d0c8613b427980e10a9a0acc33b8245016647ca17cc263067a246a159c10b28f10ac626991c881c30234070833d0562063c8e040e181c2233c04691e11236098421b882a85630ac4070808d0d6e44f412283550ff60cf40e591c105d2062c1288529057a144488942b181c2023435b913d046b13cc27685528457063ca3c40e1811a1adc89e824501c209441279181041a084c48681cb11ee0acc48d40e1811a062c070891b067a4702070c08d0d6e44f40d081930ff6512c1ab80e1046a0c441158679099a22e211ad1e108421e1c842422b848a443410e840881c30384110868121c50386166919921c502361228941011a246c070882b04c2233c11588b909720c8c11a80bf1246109c609918d210908d6122824f085a304a115c08d123603844158261119e091411a818b045508d6046891b01c220ac13088cf04ce24f40d889410d560ac40cc80bf1246109c05082f909b21e5c3aa823503b21d0217cc1930ff612c40b99473125508d647b8321048a1fec126821304420874486863f046a51c448182c92406186430e833e85630914115c251049e46040bfc21302fd0386046891b048a02cc128824f0426038449e8263119e460c0bfc90d056623da070c0e1117202cc0d9809714d903860bf893d086e03820bfc941011a246c19184b9048a02cc12782130d56460c609890d0b4e403a070c0e103122504046891b06460914059824f042609443fd82b103ba037c03d82f902fe24e417e890d215208ac27e8933266a24aa17cc91b06460914059825103b212e43f842b19282023448d832309720914059824f042606c435588cf2306304c486863f233a04cc914873f0e6e1bf43a4874b0fa62cbc9a5902d0cc600a439d8497127205fe2119011124503864a0808d12360c8c12280b3049e084c070821d121903868ce813320961cfc21086fd01c201ec920408d811a20ac0bf8941048a02cc127821311ee06dc8c1890d06364c0445c84b9234a467409984210e7e038437e807b166d05fe046882b01662fd43c58737048a023441580b3049e084c4a0919d23462432046c9410d5606bc8d1890d0c7e02343c5878d0e6e42643d9817f117212e418e8133249e057c331829711ed05fe8d1890d0c7e09143be833b21ea24f416688f704ca0c6c4678785120609bc0bf408d848a0ac445c877d127a23dc132808d119e1e1448142b1928212e48d290b908421e2449e408d9282468c48682f9048a1fec18d826f056222e43be81b521ea24f490c90b9149e24ac09f808c85f30c4419d88f7117209bc158c4b9234a04cc61a924e82ff1e3c3c587310e6e0bec17c817f04260ac40e4824c8b5b111c9bd44098416093219fd1a709f909162c8893d0b36248c349857f0d5e1094122833f1282183430584b10972293c45c813f22f249641e4882b015210243ba876f0dda1ed48f185ad00f619840bb8c05036a246a306c33f128209142c8893d0b36248c212868b0622301448d832f2312243430688b88c17164449e859b12461094357868b0c1613643c88797203e1d543f9879d12351fce19f8941048a164449e869322da46a418b88b926f224323cec33f128209142c8893d0b36248c212868b231242dc45c882b1826510c8f1460b835606c445c912f12350cfe30588b926ca182c45c824506220cfc602891a8c1706ac1228591127a166c49184250d5e2aa426c87970eaa182c48d916d063e23da305c7fb0fea27a2122c60b12822aa4122460b8b2224f42cd8923084a2fe445c860b1056099c48d91a30f39182e5fc88b90b2224f42cd8923084a182c46787f30f3b2434306d32d11ed182e2c8893d0b36248c2128bf91172304c97e91a50f2e1d543c687b321321e2c0d586af0afe08ec3fc81d91206182c48691a30e82246a305c737097218fc099919d063a1e74932902d2482182c30690149827084c10e904b12192fe62c8893d0b36248c21286af0d261a2c8c49379123624340d8826317f20c5c31f84d9119e42143c5878d0f2e0b3439b87b30eaa436447b87410522466410982f8848b09149fe88b8848b166c4918591127a109435781ab09b21e2c3cb87370eaa304c415826704ca246c46791a30f0a0cf4486890311ee09bc18c82449827164449e869917ae246c47b8263063e4f4480688cf059a07648cc82c504260874136890d02660bda5fcc591127a099c41580b304c6233c3498bf925fa076c6098aa91281304e25887fb0cae12e452788b91256484409f80a1036604e2602c59b1246164449e84250d26457c5548941149e12e445c892b21fe24ca5fcc2130b36248c2c8893d084a099c415821d155224344a0904b17eb4c0445c4aa989621fec5c587f5a4c624aa159c1c903b2) (ReplayFast.packedGroup 6 0x182ca469236a9af1a643458630a9ab0d040bc54d3806e03d4236811ca9a314a42868627209a51e42b584fca8cb175428a92d9050a005c0ec81c6986b14aca32437d86fa30d28cec37d2339485e1be92168e930df43a4478786fa1e1a5dac37d176952e61be94b8a94f0df4a5354a386fa528a541c37d1505051e1be8146a3a30df48e8411186fa0442a1cc37d2871474e1be91d2a3270df48c9549386fa524aa47c37d291d475e1be91d6a75f0df49d74bd186fa2f42931c37d24c5481e1be9206a4a70df4929526186fa498209cc37d027143be1be90eea31f0df48c7511b86fa446a3efc37d0fbd42be1be90ae82f70df40bd509786fa425a81ec37d207940661be9018a0370df480d401f86fa007a27ec37d09f9488e2649222a99b0c6c91054cb8c2a4c9aa5bc5a716a112762ed849d08c551ce1be904d0ad652e2a38c65b0af1512e2e28aa1950e2a845805443866a045aa20c121068550cea1983fc8b7f1a4c2df5365832a4d929c1c4ed27052fa61338be889df1614277497786ae25da5f3c6a117cd12f632384bca6af183c9ab51a98d7a46a2a1ec6bf0c7150060d69400a6d31acc9b4512986fa44a270bc2111c2d4e0e27993828fc318643f0535789e64d5a09bc4b3026d4e8618993a0a657453c99554338806130c1f2542b816a1c3a9ffc1890595427e8b3909f04854ff60158b26a7f30b8497d51d98d1647629f5c24b0d16062c84944b78972457a0afc4b702bd4726183818723920c229eac61505c5160e0d884250b062e3a893c43110e5429e34c868b0c5d3fa630885349a0f062c0c9809b02e5304e7f48c13076a0e8c6764cb186fa1934328948e8b9b32c465c85cd1a0d3efe85383b107863efa853ccfb075233ba7f4cc1319c20ea46714c1387620f0c1de8f9c95c32b84893484b863a286a3e2c7c51095226644c8321063e262a44cca2506462582427c8991826429c4274b8f8d622e3a78ecf1d1fd14f469e88ccf07663dc29e8c3a7074a336a9e6c1db27914f161be85f50bfa49829a1c25f1925390e35d913c8fa346040c987d0981f4d0c60783b31c854e067a58f4f076632f29bdccbf074a33229bcc3a7077e3d4a9b8d03523d53a561df8e94a6cf1aec2a5913ca68f1ccc86051238c2a0b22672cce519de0e94684508d8d6e16e25f6c1b317d91fee26383fa8fef14ec215908c89f70c7489144f9896a06ac355934681c31ae407044f584c60d1a277c6b104ba16ba1bec4ef06fa1fea277c4fb09de13e427a87f682bf06a409a815e8cc718f43568662a6cb065c352534b8c2a0b129a4c13d060d0f5e008876d07ad4d0636e931da06a101a588c6bd216d25de58889768247048c21891a0a5f71af41b452b7841607c2957c475080149ae34886870c65499634886769fef0cc47fb5241985a48a68c486bd05d148460da9242a3f71a6412651f99ffe09428f1c43907f54726343836aa203062c8a84587a34a4cb42c34d8f8d720ccc9b391009a1b363c68680c91e150df6309837ca3830c749324f9f87663e7a33ec0bf0cf93fde7fb912ea35f4b6482280fb024146a616e8368a34f0b7430a82c703120db28cec4e909e614fc541518d8dd248528bcc6bb0d7e0baa588c323045525de1158977162145ae219948ca2c7191ca638460a2c348547258250a2a751fc2305139a52a1002892c335227144860a293d4a22706ac25a9120a21312e40d591088947128c240510d935626b412e899686f712ec1bd406980d24d2287fc9ab108a096c4cb50fd917a097c40b4aa995520daa86cc61f270128fe86c8a3e9e3b3c741328263104143ee2e98606947f286451f8874a1b3436443882651355436613182671089433e45182611499429e13188869fd33fa446650838c2a40ee35a8636a02b13ac9575011907a096c4ac500f8fe203fc827500b83161a2c1274c27889611ea480cc2712013fa6414826112313c7640b88c504ce2332789c12714d935c630993c49a9b1a643458636986b17cc2fc84fc985b0cec87a45a9985a16a498e4c2d9f5e169c7dc4bd38d7a2f4a614c91d06362412613c8f5059e246260ec3db0e1d28fe13089ac937f1ba41284899913226fc1308a3e9827099413389b894670c945194c059fea4f324d1c44b08fd214e4d1825f10a52fe61a1823897c71ae45f14bcf847a1584614800b04312cde86a802b23f52cbe066815701052c0e263848294db184c24649f793ee279c12c8a3e90c3218412b8255110d21864f3826110c1293e23a8a2c8f0f13dc3c347c58f8a29b45274aa983160942536c25704aa222a527c86704c227b24f4c6b70b7d25b6344937092bb1644205490d820e244a13cc2ef04f2086a447d04520ad1fe60598250892f18f409a84968feb09945af47f3835612d426c47f18c3e4d023e9c49b27d91e765e790ec8f1f0894328830e8f0f08843ef4785960644aa134c7150e4a09a23c1c40d29191d262a291d28e8313cc276854c8e7707c438e804b049d1ce611e89da8e6310341cd400d801a0422340d02707a918368b580d082c304cc18e81608c174ffc82b4497835612d4a4a8783092d10de27584f70c0d10261338872867f0cfc42a826713790cfe1318265111d0bf6867860085f311dc08d42b3847a49ca122c471162908ae4ae8977274225b20bfc23d25f5038619e836a811b038449e808d048a))))) (q (q (q (ReplayFast.packedGroup 6 0x140c4f092df179a018c5298bc914ca2ccc5ee8a81037601045bc4a5381da074414f8a8101da4b4a0cec007173a0a7c57740ed8a220e8410781c70026300c86480ed053e2a445e440ed8a220e8410781c70026300ca7a90c915f5038e03081bd00822ae2003c0e302ea1b140d084d309aa03b414a8293000e0674579847522920744499811b0a964c045dc4007961e294c003419d83a218ac1888a5e81db038c0768297033a2ecc5f08a81258a18ac52fc20f0d1a063c972419d833a0e8652f83a1121129f695b8a6b8026071a1d0c0e314fa533c1d88bb6833b03b40ce83a1121229ac553c3c729fd29ae0ba82450d890e860ce8909052e09b455183a103ea082459d8b97046e2b7c064823116ce30dc22ec23d0b4609a21d0c19d12120a5c8648838833b0a5c136869f0342144410782312192071c127801318062bf40ba86c5033a1a6c339862b0c020ba4279917e81db038c1d080ed15e606fe0e8869f0342063c107823114d608dc571824f15ce2a9c57580dd047a07e4064884281db06fc07181750d8a117400394f517760dd407694f914fa08dc1188bc116362af45a38b6f0082008c0308ab9a3ee0aca52bc013241d294e8ee8bc48743038c5d98af723ba0742071c1750d8a2c5c0718a7507422dac2ea881d15d60a645b9867328ea11c4444c3bd16ed207601a847523d10e860718b1702ea1b14147828d15d64b6c5b940e38d1a063c16690930342067434d83a115722c7c06e80e3058e294c5358aa711120324167881c94a70674166869b058e0a3c5298a7901921a8e40e82cf1041038e58b92bd0a221a8c34f869503421a340718a410416071c009801703de460496c40e3962e17540c792bd03420e8455c8b1f01ba0674166868d2126144434d84d50592403414380170036071c601854b14ae038a58fcb17257a14441668695033a065c34d8031046e08cc0e38af7061a082c14782c912d62e7255cc3a1162e4af428882cd0d2a06740cb869b06220a64146835915de175444480310466071c186820b25612226535818f059a1a3484981a109a62a9c06e80c911110e86346818f059a424c58b92bd02ea1b140d0803508ea47a458f828d06b229e41d080dd1572032444343a1806a05d4362847523d20fe47f6801b07ee300c1d08ba2963f00d48e581750d8a11d48f481a10d3e0944166869b033a0b2496d91490d1a063c8498b1f173a0a948f9950307ee16f442c51f395021a340c782cd2126068406e8abf10b203242a5882a962f063c0ce82cd0d362c5c0e482c90d1a424c319900c95fb2a8c5fd83a718192bee57d8a6b074e2bf258bd2bd02ea1b148f9829d05220a6c57194f9162e2c7c079816d21c12b8e288869f03422b8c57b820b0a5208c40e3824f002607ba8f9d2bd0a221a7c0d08b3b29f2082c2948b0f038e0a640098be123e607ba95ec10b059a1a6c0ce81c905921a340c78637257946fe1cc8a8894a72e7411b8ab882eb294c0ba868d09a646fa56dd0350eee2b6a4b1c4b90966258aa7cc511041642aa979d2f3005a009c53552f395f600945424c0389a6135460152b78a524ada601c527073d294e0ba8c030d1a1a6c9798a090c66152c52984b109a613448a494f89807533c26a95030872038e44980e30762300aa81c1a1031e026406e4bb98872224c5dc52f38a1a4bcaa80c3b107462a12979ca53096213b428792f2a9ef14a42a854c3856a0ba2962c3c712112fae4848bcb8c5624ca548ca81074e2f2a1d0c3a117d60e9c5484bf797ee168c5bb500789aa401a1d0c3a1075a2a12956c36b133930961ea800f29852b362f784e50f4520e61df8bfa82eb53dc10781d102ea001c41c8a530962120a41cc9090342063c26a94c91072038c1fa92ac81c706840c784d501c6224c548483989621a540d0868d031e135441c83f501c619d44498c251706308c32d85a3127d20e625881a109a6063c0cb84d502e6037421c8893159a2e0c0ac80c9107105d6a7b820f000e12c40c7819709a205d411b8173258a03f2a7fc3bb150920ee42084b310754b1652985fb141105d696294f7031e083c00384b1032e05d426880fca9fb0e647f452c589624b12a7dc505005a0e025b2d053005a2d92a7bd4f723ba144452984b109a61344a7cd0c9038e005c59454f7800e294c25884d309a243242418b290a2a49b295fc62b0aa9294e52992bea5a70efc4844a5789aa152c21c4a5389a6134452984b325a6134c52b52d386824b4aa7ad1dd000d4b4e25892d2a9e709748ac4c37975a0a5c61b52f389064bcc23c54f18082010c53054ef8d32499a251c4c70bf64442250c4a1094542a6854911b0b7953b68779216a50f484c90d42798b8e141c32e85610bde1efc81980e504f145161489145250d1b2e285865b0d961e52a6fd4df024e122aa73c50d0c562c92354c7510f6e1aa42c2843129ce16baa75c647264953a63098632a3fb1abc2d747b58fe20e7a376c1af014e097c35785850eea1dbc37687b523fa0352813caa5204e2cb2a73c25f035e029c3a986eb078e0352325c64b08b243a2a72c50d0c0d30be0288c2ea2e31abc8b854e38366025c26491d102e529060e48a410a52042aa70c0bd003d024604892ec834f04d40d581a6a1d710c40d790eaa9bf122490d8617050d09a61349272a9bb14a42938055003d536ea6b85b8a9b3) (ReplayFast.packedGroup 6 0x2bf680d848a95f71a74347863295ef184c9aa4af3a972094a577d2a1152a1b72575c42308562942573c69b050d287e211842b143d2b8e2b483e4894b12949b24adf8cc215e256cc4a30a9d001603181590052021461980049587529c2564abf86a232c41d0479ba08a19fc94544e78a0e157c1b984950b8a1e6c27387670ef6309255ec3a10cea0d441a14ab98202494a55ac145154f050400f484d885a2132551d46f22392a4e0118b18952309844d788f704ce096c513936713a92a3616f9198951302e40578438950b163c21991949503111c9bf4229845205148cf4a7985fe411253ac04f0096068a538d24b024a118a13bc29704ed29be2468127023929a6167875694c301cc0d14a5f8c2a4cfa52ac1b5027a0cc40b84a53834647442684a2d9e1a282677083bf1949001e0038c2e93f3001ca6849f5800e30d24f3c00728e52786003948480d3001c03449df800e454a1a4c007069127360038ba49213001c6054889800e518a41cc00728fd1f3e00394788e9b001ca334739800e3fca382c00729211b1600392468d4b001c60b469f800e46aa34dc00723851a56003874c81f3001c07c468d800e47122e0c0070f9d15d600390ac8a9f001c85744d5800e4132269c0072079134600385c08743001c35241a3800e068a129d1d30c6507fe0038c2f0735068611a8600833b0c8c842418f89e613b42a84175921a24b418b890682df04d4889413789da153a003c16f000e1a34269869b0c6624ca003c137000e23ba09bc1750d8a11c409b416f82de083c97a819d03fe05bc107890917261a3434f85b9000e05d436281a1031e0fe406e83f31706168480341ff82de083ca64825303fe05bc0d0869f04120944003868d031e08cc11880dd255906fe07581be84a71a340b7820f0d3e16e41048b33047a06841288909000e05d436284d5139a274c2d1842507e6308a0ffc16f041e242434f868d0b722d8c2d1800702ea1b140d0818f07f20fcc06e900716ad06fe1b981bb00ce1ce20cec16f16ee068434f820904a2083c5998909000e1a340ce85b917ee274c11e8233169d06760b7820f150a2b0c48480070d3e0684346818f01ba2ddc2dc8bf7019221d20cbc5c50ae905be8648137aa020672003c3a1026e001c076c20f2191001e00383a101da1a7c0d081370462083c288824f038e004c8be8a6f077a2c8a09bc3a1000e065c346869b121218bc5998a6104120ba415a81fe800f04dc53a8137074203b418894f5037e06ec01280411112065c5cb84d109a6001c5b5928b170e17141d080ed062253d40df80eb06ea432411b8231041e2ad45c98b3f12120184280856113c2428209bc1c903421a7c12883a1032e1a3434d813702de4324107862f141105be0fc92c5074253d40cb80ed000e08c410788c7117a11fc11e92cf168504de0b78137074203b418894f5037e065c00381750d8a134c2688aa314f2094c542850b2516171423f84cf0cae2b642f3416f8742065c34684d30d364324107862f126504de0e481a10d3e094407681750d8a05bc53480ed026e08c45384137847a0e84076831129ea06fc01481750d8a05bc0a6818f09a213242668b2713ea27e436e833b224a40cc4f389df0e5204da129c4d309a229e49458a9283ff001c1d98a7883a311cc516419d954e2424a678a89077a2f920cbc1750d8a09141d084d3154e2faa085c20d205103b600381750d8a03b40858a55259e2eba085c0ed074253d400381750d8a1a54346818f032e042c5d78b9d0616145453c819d12120efc5d08b2107e616ec5d6836b16d6168c509419d8742001c10790c9038e2e840098c03074e2e8a085c0ed074253d434a819703fe042c186819d041e144486481c725e6004c00b803118064b646068b0f18562b7c5b38aa317f60dc402180eb02ae2a5436e93fc833b1a540cb810b061a03b40ba86c5033a0fe411c419d9212067441c8aa2833b0e8434f81a10d1a175428a92d910220a1400b8253038e0b6c16f819d2809042e0ff83a129ea0684346818f032e08cc0b8870512120dac06e81d1156a29a408583bf1585042e08581c903421a7c12881750d8a0fcc52f41d1821606840c7823301ba06ec0e892df09a613540148a5315262a341ba80eb00c62be436e86c3007601248df4a5f8b764b02529c10b0392068434f82511212074496f94f114be294c5be4a5f83a2055c34f868d019220bc41a825d0b7220f2529c06306e600a40dd8b8701d61b0c36e8af88e0b03b41d0868d031e083c28890c9038e004c1b58c0315fa0e8431582ea83ff03b41d094f509a62f5457b8be106ea03ac5e5870504662afc96f8bcd00c60e84a7a8af71502009434f81a10d1a134c0c7890902162784a7881ff0376276c11d85b916e60dac06e88628e0b03b45f085150baa0e8434f869503421a340cb830d25b22044142801704a6071c10782db05be2dcc0cec5b9275103b607681d1053e294c55f8233169606f426884d3074253d40ce928b01da074414f8a53157e2f5407585c506ea242428189e114be1c14540802529e20efc0088bc900ce0fbc5e64a5389a2134c1d094f5033a4a2c07681d1053e2f5407585c506ea242428189e10052294c5a581bd00c2297c38186cd29e22a0252fc56117b9294e26884d3074253d40ce928b01da0744014829f17aa03ac2e283751212)) (q (ReplayFast.packedGroup 6 0x4da226c44d168d54fe24e85748b0714ec2c1553d92de262c18b8978938706340b848539386214aa9dc25f133154e6a9c825904ca21aaa9cc8a304ae28124e1c9c304b2099443449c39406095c450485390a6270aa9bd0ef04a154d669e80291b5554ce4a1825512b154c64a1825912a554be0f384fcaa5b18648c9552ba42614cc99555298e5240ac596550d964e02140318e6aa7bf0b749ef550b831205c255fc6bb157d069e25a81a684f30a5413c46a984ce1aa28b1c64322c51bb621886ec8f0f13ac3c352eb80564baa9c1c4f727052b2e01a8aca95035434a85464f8c9e2a02114c0b704514576214915c9ae3049c6b84a41839229021ebc37307ad276e0dd89daa2c71a448b1417d827a05f2993c61f264d26ee13289baaa4f007c140c141050154968f2928aaa470ff41f295218976100aa64c5d52991547e8be80132175547680c82c6aa37444c1a14acb95964bbaa8cca43064a25e2a8bc61905915456257846515853d2e1d88f4aaa2720e4246539384624e4aa88c223061d2ee62a58bb885030a04186550f81f6068a53fca7f13ad543610b81fd03ee29caa85c21716da07e453d5509981247348305507828203625c1cb83038d296e00e814514b5508e7a28eb1040a32ea71ace35284554161708342aa0708f41344a7f877a29fa9d0c54b23390a0611282810615212e4258a0e94674e845195501a0361232a7fd11b2579467635b919d0b72162c1be90a6a9eb01cc117449d893a120a07cc0f913bd53c667d8fad077e3f4aa6fc11107412ee635b8bd524b646745dc85c106f90ac615883a0a9b750e42ba54d18d764672a63d1d3298d533e35b8678a993174c08054c194ea07baa4dc303121152463498678a3571a448d5548599b60ebc668536587864d92a3fc3b11ef151e62ea911aa8e707240f68a41842e2902a36d08b28d94d4e909852726a60e72a36d21324960e5a943d2870fe1519e73483bf18fd518e13e82e2a82f51b42358a6ca813064403c9018a7fb0c340a08ae70611263e352898ea7eb249c259892c99330f1c64c52ad91ee0b5448d461b8c3614d222cc1272559048622c8120a7a30d440d1539d86fa19da9bfd40926fe0f141dc8f4ea6ff32f41db8cc8a6cb0ea4668533f806e0ddc23983fe9c77010c0208e3aa66f24cc8e18552a6673b0c1de8c94a6131aec317869d0d7618bca4d9308a6473dcc66e83bf1f2d4c26348874ca5eb52341cb908b2495060e0c187f0a5e724cc9dd948d0fe146ee8dd8ece893b127423f52e58a062aaa96fd48903e54b6e92992c89b7f4b6c148829d1b7d4b6e700828f1e614b4e30c82c6a08306648208250a59f186416552c5836a4a3a95ec56f09f94ab6225848aa1231a7c84848898a1a19a44444c37861e193461b52478a1a1f3c300520f8f9e20e423f51f38ba62bda4c7c0af0271203e40784b90966263a8e2c6990d1618ca8e1c527291146fe34e819b091d46ae2b794a2a33f467c67483b519fd467e1de83c31f614656326830ea2a7454c8bfccbd076a330a8a9c3bd07863d32896c691225945168e9862e92f712e44bd512d8ade1862889c653264543ee82b91fea1cf0f743875029a0522b9a857c6bb29b542b60c6819f01b916fe34385be911f223c82750a18f9e431a52fc6bd14bd4136003839ca07b29d40f55031836605ca814c2c105720842806c69106060b2a619c0352739036e3358c3281b3036c06c81a2a00f012c0f84ff38946531a6b5cd6b282e0efc9fa4fed800e0e627eec6b50e093a5612382ca9d0f16441aa86bb23a60e826f9ca4103e135ae6b68d730766310a679d07529bd32c6080801e85630ac430d84fc990f0df4a6b4c378ca213f261ac6b529d5130696e84c1080530ce33883a0985f131c2004c2b93ea0e6a30ec61d1bd6318c1d38df28c3b18741df83a518b9187662d83b31bcd186630e861909f930962cc85952972429a611c5690741305e1c2801e981b0fdc2404c0b8c4618a41d04c038b8e45125fdc3c7075e31125d1c10122511a5634a816902ca2e8a5fbd38b04a12fae14e8d6a97cb52345d04be1822219e25eeccbb077a3cf25eac68f0d4216e25e6d12d021d2f26999930919d20e9467943ad9d0e0eb474a8c86875b0e941d38c8c87570eb466d83ab19a90eb65e48f7b075a3e225e4cbc907570eac1e28cd097973d1465d83c51e812e869e88ba11ed52f261d98f78978b0d9c1b4818b23712f061f985ba97774bdc9764bb7976e35925dcd4d724cd2ede06680c919a92ece14d88f6975f1ad433b4bad83e2474480c81a2910b108c4424ba58d221a1c3184ba3825e068a5d0cf7b077e3342140c28109f92e768e9854e972f1ae45544b93a0622ab25c3c7cf09f92e0e00b8ae696fb1c7c1b486bd0a992de6079801e96ef196c3308ed296e7144c23590fa96df4cdc77e4b6ba1ce4a825b3d2d9050a049458f4b63a12e19d25abd4a715c508b613d822d003d01d603a81a2828f051c2554b4f832a06340b94b4b844a15ba5a3d4a7094d2d0e34486990b792cfe17690449677056c3308966966715343c490e29647050ca60904303324982590c14b03452c7e89182c90a4a1532548c6610cbe3f7250dc8771522286a58dc25704c2272a58ccebb02b234e258bc23d02b6256a222c4e50ab2111424983e4888340d43bb83d5001e1102587c54b1125) (q (ReplayFast.packedGroup 6 0x32520fec1fd040207dc637558b802e0a2282cd0590af1298621686f880df01bc53053818d1a5622832c0f31211052e83281ff073600640a546a38d46206a9bdd37b189a0eec621537b877a0f1c6b95379a7024de49bd5583822241baabfc6112b153cf679e957999760efc7a24c878b161634643533ba6763da432f8f62aac30c14acc55598d762afc4844e199da63b4432d8ecc83fb38640fe8c94a10304ac84055138dca020a474c2a511d152c66a283bf1879528e63d823d191d521e68a80cb1b5d51e611e8856a10302f484046f9a7ce1be441a5409a42a4b729ecc0c92a054cde01588b4a3e7158445a5181833250228a9c713218136e614a829f1b712f760d781ab10292b16467956111ed0b469b582d10422152c4999237158a246c8718bdd046241b4acd89ef10552f7616882110a9624ac5ee86b70222131c33c4bdd85a208442a58ac5126648dc87188f712362f741908940958b1afc16891030422152c4958933251e062499a911b0b7a1084962871f067a0cbc168854b11ee4f6445c48ff91e20b3c47f47998322064c02a42d1a3020b4492d90c51e9624cc5628531227a1afc8a98798a3030b4454051538b2252f4374848723024df27a5c2d124b643147a58933296255627a5c2d124b6431471a88ce9c5f17dc2ff84fc978f026c045919295032a047a783c719792a061dd83bd19911d269a589a68e77470c27e94a32a25116e41c845a85a7089427e42d185a2534439d8e2f05a21aec3a485b3150243241694a81a4d618cc3828613119255e447842d385a238bc3a485b30842188455f82d3119222fc91b88c1039630b425242d385a21d242d98621157e38bc2a294d10d76167c54089e709aa53942a790bb20da529c5798013002e00842ac8bc705a630b494781891e960ef48a98467091a0e7445a8fa2a2a722d407e8d0a9e973d2c0fb820118e13d2e64b81fd1c351d2616885450d762d0c2de90470c663d2c9d990c918251cee8a985b30e761d228a9c54529a21aeca378b430b7a1c749b794790c651d2635d926b0c661c143a495a303d91cee2d981c9042e1aec31089f90f9e2afc39d948f2b0645440cc9465158138be8648e2e9e97534435d85bd208e47cc88d4e2fa2a642ec0098e2f1c6355fc7a58cbc9c5f10cc81b42d19c5e4ab4168871e9c5f453428885530a4e149485d8021002a08d488d90c9290e167c49588cf12664cdcacf8e2f247606645a88e3107ca10cc20e55a98866422aad3c031217556960899206ab47088439d4e319d6a38c40fc8cc0ab43164490b559f999638dc0fc8ebe9c5f3acc65e81f91c5d56762879276934f0b4c4d35453a8a652aaac3c01b2b0d566e64983bd1d65560623a958109a9269e46089a6ab3315ac32a559794825302acad36b0aa9422ea46908aab27543c1435591878e3382957c477255d4136293904c93cf279ca72558fa4d651a2872c4952a5127ce87289f31d6d563634f84fca11748dc1cb908b0a5e0b22ac5c613073956268d984fc8e7714a439d54b1a46e405ca589106a67f4cfc1fe449f8032006c24f8006ab0f00640a58a74858b186416255858a1e53da89dd36f0e3917c6013802d18ad17ae2b3856b09a9137e2f884df0bd51e6690d91068bcb17943cc48fb89664924875878b03021e0489d42d391f623b416988e8ab0745f400d8bc6a9cb189c310854f0f9e5392ac0c5d10cce53922bed1ff0a63413c3748489091614c42be557f877a0e8c65f4ac5958a07ac90981ed02565222168c933119e23dcaac82d112064eec82b904f246e523453c914eaafb331c32d8ccaaaf7143ca1a557985a223faabbd50f051155d614390751e25556649988cf11ee2b14ab04a3b86320c9451d551997a2106224dc47f0936120a44cc8992a32285aa9ed2572ab1225e44b953d14860c745174897aa7a0c8c18a8a36884f109c2128431112d55ce890801e898313041fe53cf8b364f3aab8d4af099d542e0c8950aaadf529c255489b8b4236d243fc89b062e21faab6c69d0d1e18ba896c699225944fe274913e94a31a241b448a385124dd448444279146109c52854259b523b4c14b8ea2a81b5094a0688e304aa2462a87c0f72a1d55ae2c68534a81b098ca0648c191820b3c46246318d3a1a3c318510d91f222ac82588ea894b129445349d393a64432ab4d5312971559e19d8178894b22fc461932d11a103e625280f8aacb36cc78782971d55558e80185d527a303ec07b93d1050955861688902aabf369c76082971d4155765958dac96430d3c1b1832f1641556e9758e64aab343a41a148fb85aa0b4447d4bc584622f124e9c9d304c609644e555578d6a18c287ed0fd119955562ea8606aaa752e41be84ceaaa34dd43e74c238aca308a4c3c987086220daaa7c29f1e1d09fe13f82caaa9b2b8c8288704aa6b54d4016802b1a29552e2b08b6aa7bb43241fe5125836644924e9ca1904aa274a956d2ad119d37ce3828df2935b03cc9ee4997aa6626b4422825f132d54cea99825704ca274aa99c87504b2215a9efc6bd0c2a4f7aa98c56b0ace302a91ac2d5121946fe8df82b0a31b463491a4943aa6654c41318942aa5f0884a97527f8cc2057493f49f789e213ac2a8499f93ee267aaa4c13d29e9551e34886870c5d551622484fcaa6754cc4be55438d321a4c2f08bd0aa8315b4200413789e6) (ReplayFast.packedGroup 6 0x4bdc839903c9ef7463c9854e15a632037252ed485078e0ec47bd498d94ba12d44c64e0d836257d24dbcee31cd23a9413c8ee0933738547138e2904f23832424c9b71336097c4244b1b96364d3224fc49f073d292601881c692f725ec524562998fe325465382791921589e74780611ae9515ea2b820503f631dab12c01d08965402679d21b19e5588e0ec92149a6f34546a482971a6d57d60d7882095cf57d457356219b623aa414b8f0aac3f059408b51bfa2a2401c1264f9b86de0dc47cd45dba7f6176c8df50d7a1ae0d0ab0ec62b2281585eadd90869b0f34046c380c91dfd580e7508eb10526369aae6c3af1d89570e00e8281045d474634495c2996347446584b5599b607e471f4aa7860e2d54553499984b62662a8ad0091d75526eae682e6a1ff492c1734b1b963643fa9a6c84510e2095442b4d1d819234726c0cd812c2e580a92ed5bb0915271613d89c4a37b46048914bcf83f62f3a3fbc68724b9050e35787f68243050c0904331866246f230dc5970c354c7e2b6931ea4df11d49a65125812a44925f1c33317c5048e3578122a0531a248144b678baa2d9a8d5c69923552e0e9378b82a73b529ca8a48898cde2222071c02301c54976349949a94c71ad49ce499194c626542598990a0170da4805836692e70da41b3868b24b920ce419843112e556ee0c881992b75177e07f85df2c25586e6aa815d02b6345ab0cd1d102ed371e08a8113003d298e25c84b514c535566e38f4302b23552b0bc0cf019a312ab0ac287050a03ec87c5613a2525836877824e90fb097c43e53fb8d124feab05c117003a54729d5d60d2c151a3634693aa8d8b00d436256119d623b0414a8ea0ac1f0784164560dac1a36dc14c8ed2ac1b0a6c14e8da8ac173ac4760829f1b4d5826a878282ac0f24fc45b8323123158161e083c319b504ee09d807890f7099c43d41eb8dd219f40f550cfa9c22f4438749c59ff2007a19fc33f219e2712b01cca10196350ab00d4bb15ee0e4487355ffab6a0b9aaf1c1db2bc5481e0ed9206abfb523420d95d683e7481c0f955fb802e2ff65e184f317f925c618d8325096625c22edc5db091157e615c8303074157dea70841c90eb10ac2168874abeb0d4414155db843e5792a9cc0fd2109541e99a839ca1cf007ca7090e6a447487400481b524453fb65ff8feca96352c469e548386a2541aa36d29d09014ad69b1822a9dab0d9436049cf84ba273a657d329166126964d283bd2905269664b83b11da90e961d28cae90ab54e44d289c504be21527bfc7f128d93dd64eb83bd14e5243e7ba8f7f074e337a44ed2b5121e0edc1dc8d1090f321e444e5461abb605e2994d14f265102eea3080bb017e0e62af9c7df230a57926fec1b521ed317e6f48dfd077e317aaf8cca7052a3242af7c38f1265253618d8325129a20caa28d4511e0d515e68481f91cb94ca6a2b948d09d24ca28ecc24b23b2093269dc97511ed17262e490c2976f2edc69d55eda4a655caaf5d5e71745030602680c0aa4f13248004883a52a01dca9347b594ae4bbc3da483f907e22949968882abd320c421889649bc305640ae8de0abcf1f7c22895e5a252092aaf1c249240d25d651d8995063625d24a6c265129931f60fd820518f9347e68f8db0aa77515c90949b3aa7626ca6c0cef91b02032467d494d92b2095c4a655e1a146094268fcc610192347aaefc9291046099c48655dd890611e4a7ac0f521c148ce4ce92330df143de0bb90f729e929c6279928b14e1576e08e80f102ed4b6e97b92db25d9569608a95a48813288c2048a16abb31a4c8b45363805e4d8c00480f1060d575e8ff904f1661251e1898946945f285c517831912f1515e8a7948d0fbe515c12555d5806a1f6c9a255d3806a47a2ae8c3d90e2d573630c95bfa53a438407782caa59f07cc16f81eea3f7405496782e69747092c0c98199174505c60c9818b02e109fe8fd827ea5b7044c08a92daa68b09343ef824b0d321a4c89480f3268950a694c811d203203cc165427f8fbe092c0cc827f225130a61de83b11e4128ceadf8a3307760f1c6714a33ab7e3ebc1de8cfc92ef0c94ae6490f99d60f147dd484b98520c4c190890e8457212c1158977146507ae90981eb2852012c20f484b92ee212c11555cfa00a41d423d55cd8636251aae5c38f243557264a084b91171232e46884b31195538605c94e0ab8f4414926814120054ad695a8fdaab8b014499a55c38d1614d230dc38f0c3557069fd848cab7f0f0c1da83c119cd56f64fa859ca533005494c55bb80f2406a2eed21d0c12177491c55b9a0320b2aadbc1571b15517e51284b31441290ea2f8a43062628da158c689056156d68278932ab6723ac47c831711d94ce68f293ed06120c1c2ed9338ab6304fc25442b18d221a641585593ab2656be142937513c1564e18693fd03264dd4ac953fb8d221a6434e82b0a7a34f44143531f80ee0c1411749a99352251418a89aa981f303c63c4fa5a63e4fec7d283b31f7556b6a5384ae9d0315842af8e8088a7482c22984fcab5703243b255a38d6605ba6ddceb1197603246aa468d8d1a0a741488dba8d1b1a346f2538180364a22346c28f1e3d0b4e34682d327013df61d38f7cab3f00b40138c58ab37425c33b4b6581d22d92accc007034607fc05c801e976f2edc06680cf188134ee69d8ec90196)))) (q (q (ReplayFast.packedGroup 6 0x30ba265c4cb252159c62f98bb4a4cb1a24932566f8c8a08ba7bfc3411efd270e0ca89c2acdb0d04050944f22923dfaac6c66d0cce1f3cac64be18d6e0d0405084cd289e3dfc5f09148a21f50ec887566b99d207e4724500d841e4032b34d11d05a1599e2f98a82a8b750e4a264b87a8b614545c356658cf619e4a2d8515212d597e17393af05d5594633a96510c8a190c5da555b9d7e34e4aad8eb2aca32e9433a5641964e4734552563f8d7e44f2afcccb71956197465c55f5a91e551aab0c3532ada0b9a4ffc4ed09d227fa913d07524ae489a0cbc375032d53f690a947c979b171c0748bcca923174ca014bbd87662ef29facd75077a313a9f7cb11119d086e2b0821a8e931d24956539d84ba4fbc277538ba776438a024c52100914c563459490972f0cf45cb47318a4e1cc296dc62d0b6a1552806c20b05a13f2690a84389eff13340bc4cf5877a0e8c678445988b20ebc1e38cf498673ee41de8d0e810f021cb204b5596aa08140fd8c6e88b33f241d88d1088ab484c7bf417588aa47740ba417781e62b9a0bac09901be40342578099262a4bdc22a845925b64b2416f8c332616082492281770ce205d20bbd00d036612bc04c92f702ee0fcc9e05315899a19ea806c45523ba026406f843508b2115408d8a5721c235c41cc8099253a0824257924526164bdc08d94490ce208ac52e44af88aa47742574feda3222b3c05644af88b211547f6816d01320c4492282cd274a4c04a27898f084202bc0588035003e4a0c789954721d24fd42574fed88aa477422c845502363fcc22c924508aa046c9d2843501324bdc52b83430412070c870929d04624e4c6b88c370d2653f24c7d30b25ee06cc4c792c888b311549ce84590236462401a8689250629bc499445981324e7498592f708aa4c5401a90e108b242dc344900c88b3115404c939d036e4bdc9859315038643841b280f51fda11644994fed81ba02d49858fed2cbe4e2a9cec09908aa037c21a803505ce4e748f492f2a73b1154173809901be10d498592f7262a4a7497953158d4a4c040578dc6a5db44b416552c7a65e337222ac20f08a943fe1fc867a9fdf32bca03452b8cfe105629584149dd70ad49e84c999dd60ebc64c4b7788fa0fcc23f4455813211524d6c65f16ee3c422cecf090cba3c2a22ac9ad007211542ce8fef036e490c1b580dd0d12494c806d62512653fbe4d68517007211542ce92db01be4c2c97b8209047251241f983e71fde08ac23e82250ce241d43cd91d7241a0e5490d4fef81be0f9c1f994490a2e4b6c98592f7041211f47f780fd1f260f1c66c4fefa73a111c256879b2a8e43fa69dc69b2ac20e8255ed63f1b5526b62ce8455135a06dc92182db06d61a1ca24847f20ea4f0497b830b25b634ea4d6c4550906115425d859d289211fc96d930b25ee08240e181c104724f041158223044a19c44d6928b241a007c1ca8cf28ce30c2c3489547258d167622a92f70b3a1324818459d88aa4c2c97b82090ce200e411892fd0b3a06dc92182db06ca41c47f79253089624ca2cec45525ee167416f8abd01be0fcc3384abd88fa551c83a94692725012611e804926291676104867104624bf422a930b25ee037c9b580c305ce10d41f983e72cca0b2c23e879b208a480490d82ed066e403436089f5157a1674205855925da57d44c88d42abeb45145b552ed81fa39ba965c495204d4516011802918a5268e28385011e1d19c622a8671036e03740db92430382494c4d189329fdf06dc5ff936b03820cbc92995af02012b8e5718c2e8ce3115423f92f70ce20b7caa3907516064e4a338c45508fe120c98592f704124dac173867116060d0c0e181c104624034af395f9061d115622a82cd25ee40c425892ed0622037c2109085121912be842891488ab4b2c98592f7228a06dc92182db20e642f41b580dd17fe1a1c06f8b1525ee070411c925308aa100494a8fef25b9115626783e9095e11544995145a596082449582df214e1fe458a81c30472551c5d780df25ee57d421a8401252a4b742b68fef228957d626783e9095e41d4a57822b27814b2e49582df248a070c118954701be2c5498592f7018659441a1939305da41d45369205099e10d420092cb2be9594685395470d6a51a4b28914495c753ac5718674abf357e42059404accb1a4415c91112725598e3749160a87f1a2c3498676980b3014a1f56618c6a40ec303565f89e25702925c7f124960e7a338c6711da9597610482330495596e3248baea2670e648998396acb315844044a2389e24e8a4e7ca17139e288ab2bc42b14455956029801eaca7008c02e4b7596ea14042838fbaaca30fa42b7545b89d2516a902c653240a495ab27d3fb092159362ea9614ac970a5c7cc56499a1e07ec63d5629ac523292b23cb752c8e3eec2838fb8ac8f14042818fbcac8b09e465a56439a260a7c632563dac7a37b2b20cf0d1a1e07e473051ef8d1e47baae3d5c721a61802b1fcdb3077e314ab1ec29f1f7920262838808ac7728cc9448c12ac7317eca245637934a4a24a025635a59a501a3adc02707021d6c02e5633886a0e5ab18c26312bd58be2519254ac5b494c838562b8d121a448e784750ced3fb685692f71fd957d66b5861d2a7f00a41d68d6b2a962f22a42c62b2a7d510692b9440a69b140c2f34eeb99460ec4775503d869e) (ReplayFast.packedGroup 6 0x22c30484e9219243348a48069046608dc9b1811b14ae07c4a2482bb23762d5415e84ff23b2265c424878504de57e478d83bf1e311e164d9884689ff0b8c4d38f48857b21548ec89af11820b8c7a442bb823651249b192b523b20aec42a82bc85770aec15ed629136e0efc75542bb932e25344bb408b949213fc86490cd229201a4119823705463cfc8d482bb23b2022c94e82bd10a658a44db899b004e0e043ac870717be3aaa15ec237219243349e0408b846608dc017808b225e40643448687059648e456542bb814208dc79f8233235229242748f4729860af415d84eb2192433403482e5005e43845d38a5701ea28d48a791e306d6062c12786930f09478e11982e5046e3cfc8d48a4909d23d1ca6182bd0576295c51a8687229e438407a8ba709d643248668069005e1e168f183f70f0a30428f1d0c9028e0f948f14f47985a0da4805929d0d124dba79fd0c9219a45241198237005e3cfc7a392ad244a028494e960aa44b49940508f49a56a3cf27a3cf3f219a452431a4f3fa29208dc1758b0b1e8e512479f4f4785d6185405095be9e7f43248668233046e028487092b51ae254ac5d04eab9d563c3473882791e1d3cce050822a9e4b58443d6c28d05361b622e6c6bb0c6501a605082370b9a1c7c600823305ca438452b80ef01e21eb4792906d244a438c79981b900d13cce08d90e1046e1c7c119802f0b1e10cca508b430b764ad486682d10a820fbcb129453084d3c9687080ef046653e492d82c7195e4ef23d6d0e101e203bc52b82370b9a1c7c11982e50d7641240dc806920da53e472145cd9802167c119823705ca47742dd925b014210cc1fa90e10236295c07780f501e23cfca5f858d0b164b349de82e1297242ac27f8ba1075a3e945e4865d04f241743d687a10bce17142e68f25077e3cca79fc233037201a48368e43288938b617382eb041250a2600c0f3170302848704b0f8e82431a4bec97d10f620d253fd0e105ce03bc976442799760ec479f42e5846e38b453f8355069e109c9d48afb2ada083c172442780f6109c0e68233161e2da45b88b3d04f22e42587ca7f17292a3e17789c8884f109c0cf818d2631109e7168355069e2a3c3e28a7f07de2e5434b86a1033e1a3ca0a83f507f22e445c0870f1712196c2134a8f9e8e29fc0cd86a1033e1a3c0c6869d29a618bc53683f50a860fbc70a94530e1e2c3c54783b118013d1e495819b0d3a11b49da4e2d8d421a3c2dc8e2d005e42ea716c6a10d1e38b253fc6a10d1e452453f85b91c5b16f41fa900c94ff49ec53f8355069e4b047ba4a7fa4f608cc11b8351069e38b404a847514fe47bc11548ff91fe24527a1d33b1e923d0c32d8f46aaaf087c12486990382464a049d5b90596024c98546c586a2061c0c9813d0d89204e0158812aa1f056c533c02d14cd4ba611b82331d6239949748ebea88733cc22f53859d4a36ac14b8ee2a5ff0284a195279a2be221a8edd06100c649e22eec13d0bba0c1a8c0c0f12c3d44b60ba82eaa0d3142c2f74f3ba70a2c0a79cc56120d2417a79bc0f32886487203ad50f00ea55ccabb4075aa1e0afc03a801e9e632ad487c4f2fa19214446a94f2b8d120ae45734f1f867606d408a8dc7011658623e5d1db0f953c5ea1182030402336a158c2b109113abe8c0912d059139de04c82389c5b046c04a82389b8b082ca7b420d841a56126a9d6690aa932e620283ce93e3415c1ce47278c2a555a36cc6d9046e08c479d8d531d5e39dc2b08cb90046032495086dd0dce40cc3d882b324e62ce4716823b2ce63ce236ccf1f2b363c5c36c8d53006208cc79d8eaf1cee0d643938f390a22569c1058e2d047a4bfc6e28f2f1e560fe479b867b0cc227c2797cf1f0db2354c01882330e4e3ce428895a70416566c78b8eaf1cee38b411e92ff1b8a0d6479d837f201a3cbc4f685a71e614bfe97d900b11c93cbe36c8d530e4e3ce4ad3837f201a3abc119820b0a223c7c0188dc5014202641fb867b24653716acd8f171d5e0d649a28dc5053223b2393c7271e560efc65c47278db2354c7578f3b0b4614dc3938a4d87ea16ea393d59b1e2e1b646a987271e3e3abc1ac8f3b07f23cdc33d866114991c9e38f92fb12791b6665c8f3b00463abc36c8f2b1e3e03241dc8f310e4e1b9c3b190d48e4f020c604815d1e5e0fa479b46d99d5e03240118f1f2b363c5c86487271e72082c71696750db21b840418c0902ba4bfab3ac04104020324b294727ab363c5c1ac82010192008c2d1927f04d63cdc39386e518120fb479756738416547a8aad15500b959b62398b14ab3732e4acd8f39041e43241de8f2aab370f1c65c54dd841e42ea97fcf2f07da3cda18ec061204a1b843d590ed010a0c745524fbb9f7634441dd8cea9f770ef41e38fba93574bfc192832313554bfe4a28321129131f663e92fea21329d4a3d463f8c7e0c7488453ad81424eb2306c2670c1a50029d6d44f09960d0426691cf200205e481d93ad08de4ed29d6c933091a4a0e01a9282a36f018c95291cd236d37563468db99b724eb46ea4bc78c2a2f1c8009122a9ab02849488f7ea77f43bc9df5291a4f6513a918c6b50a861524acd44cb8996513a5f0c9291046034c46e44cb8a1a59b41a084cb0d6a150c84b9230899714345f0854d0682028426594d51ffe40049488113022a11dca6e823900ee)) (q (ReplayFast.packedGroup 6 0x55c9634f3f841e569c86493f5041e43240ac8f3f1a260ef47de4f3f841e43240d086731f6e0ef468541a18c56144410781a09e6716d42d992468887110c2ea94e70cda199c1d0911b21211fde10795a721921fdc795c15727e91fde10790c9258e083c86487f7196e0ef479447f7841e49f4a6e8017002643243fb84431f46467c96d92cd07413a3e9fa8f2b1d1e018436a4f2b81923caa36ace8f0daa3cae1de8ee09d1f0ef474746d5877a3924b358041047a017436a90330e0e086427092a89e331424a874da3804a368a769c55f00c61e8c8e68af89d97361c06580cf1a91086e177806704353ab6756815b02ae3632756cd6902b23e52755c51d13b53a8e06495089c3338640ad81591acd3866adb8f929c1756ec24794890d2253fa704c5c7216121fe014887e98bf100c200843325b921fe012802d18851d0e130887f21090c9e3a18326959b19742838acc8bdf17bc272880892db317c9818c5f078a25b22f7c5070bde44c486a4e05841e4752700c5070abe302437395090f62169c3ea8ddb07e6377a6fccba11f4a0a7c30e4301a6d60a0c18095af01ee2ffa121c585048537de29487de9bdf141ca844de5a2222d6a6e2d0970cf136de679879a9b4703a42e392c2839f1ccc0e740f9832a03e25c0c0172c491136279844c95bb2b745c044438d323caa199c3330885366e0a295108fef1a5c3fb4d5586e63e6a591cb2523f5052e279814a889f113c5914123835e048a692d22323d123ee21888fa98cf1434a724b2186762c82623c69920512d9e2868b6698070d449fe40f9830e03e2226c4ed08992f2e293945293cf14344f34b81ab0249ba53fc13f097e108453f889322ea0f6434984992952062c04e94e094ff10849b6466586fa51a213ec1c1044a475c13e8a7e826b12e435781350c7a05bc2d38664961717eca344acba116486a53fc1c309fa0e4c9d74a51a89a1adc33a85f7150528566218c4f16a2311a4dec03708da450a4d5c17505c5253e4d589bd135e0c7c4a749e59ff613f40f08286936f586c6aa8d5d02ae37424d9c0b32a6d26b6059926089171234245852f0735266e65180cb1df525b663183b718b525360ac88b28517018c8f587cd0eda0bb4373828b2a09218e48a893111be155c412441b929a165c20c85270b76165c3878419071e50ac20d88630316490c499494d89d229249ee4853a1be35342b74043808625b23f0c5111b89010e3f0803910de25341f38df907ea3494633802310a637dc02189771b6d214e3f08c67129a0fd4692802307ce37e428788530a4e15441058d9b1b6e01044bbc0c91183455460447e198ce36dc70487e11a4a0f141fa8e008fc3382470585a30a02032401195091bf20f9c3f048538b3e319c7058db710a6349401180c9118238242dd8501077e37bc1f395091bf12306460896d98ce0ef46f748c19182253670083c318cd2306460803918ce36dc4298d250192382c2cf83f308663814a46927f1b36379443795030462368a460cc67076237da437c1f52175214e633885307ea0f0c70048539c16214c6fc8db718ce167c6f7850920c208cc3d38da3206640d41d391eb1bee2254202948d1b35214e1f78def10a60fac70048558476575a429c3b918cd212e202937090934c743d347e1878a38023c2c38f29751dae473825b10591d8618b89c904b621ba2eec84b2b6516760c9818b02e513fe58a900c884f06641639006870345f4168436786ce25b41b442bb96624b7a0b5ce19135a1672036cea31da60a44758400381422c2c036808b046e000c9fc81c3046600bc87083ef057a24ca036c16b00da03d45c0416b805e022c58581c3046605ac1f890e107ee0aec15ed6250d221a642b793fa8577295cb1d406d814208dc001802f011601b49fc8b0b21c224cc0779625266a58ac863427f85de08f44f2426fa66a24ca06bc2db21ea2e9c94e82db14a25472036c4791615000e0018b0a80d33b3475482ef1cdd000e04580030412070c0348233005e035c960965d229e575413f87df049a01b4050819308ea40142fa904320a229fa06bc0d70116000c119823704de0b9c0509639256909be1048233046e0284adf962b2569035e0018237192a477411b8ecf00f60efc1e2876b2169000e04581c3046e00bc13782bd0142046c94e90e1174e295c23b80031d62035c6b8963681af438c3f0951d2c561802001c11b08ee11d45d3823704664d8c94e802f045617ecb15951d21c60aec73280d71d663aec97485090f4e1ebc81987610436000c1c042bb85763ab215ec0a1046e09bc15e8c011d4608dc7698ed10a0e438407a8ecb1da6300c758433f954e4d2452b42bd980208cc11b82bd26924d8a15ec237057a512479942bd9e6608dc94d867a85773afc14688f684df01a496080a10466453c04581c3046e00bc870811b057609bcb1594490bee11dc3ef9625239644ac9bc426f8576022c08d81c3046608dc01782bd29f24d1423b826e857b4ad47a483f517950aee045811b046646640348237005e438c15d9639233224048a792b50872301215dc1c329f2150c9a28787297109be045811b21c203bc1198237256a070c7a494f90fbe092c21384f3266a428a045d14900d208cc11b8a4909da022c304826f02d6177433d82bb05c6269c7a1833f2c22035c50a42bba45243d2137ca4909da) (q (ReplayFast.packedGroup 6 0x21410e822309ba042c58a84af1b8e04f411890011ffe0874112835114ca4324b2f867105ce0c1469d827d2b7912be4c88f9524663c2210cc039252219ec23b91de819b0214022821d046213741a8810b019a192419993150cf6533c605821927523292150c46b269d08661938179008e08640648ff0819b13740228231064e021408582a101990c9e7568de31a46057470142a182f2086440a80c9008d08661e38d90842b0f1c7cb415f853e0862066c4dd008a08c40bc808519ba31946859115019a34145b98d132c860862066c4dd189e00a4022823119ba042c68780eb019a4b9468940cd8a2e3294022823119ba087417690c9021603341708629246622642fa8a82819b01ac3008cb70b860a4c1938a4b1061021608590c9008a2c541a88175008e4dac10e8085066617ec9d4408586a243240ba84dd162a11ac23b930b25ee01141188039010a4fe4838806b157102160858a650a2e4324022823109ba2c541a8817508ee11ac023925725ee4964985936b043a2c8c53680cd029e378c701815d010a22aa0a7cead11650216407939712f5011e3968f0c808b13741a882ed219207d428b8a65021608e41978335066e0114257930b16e62c8c58a862908ee11c4a0b9257008e03340428f0d1b6a39cc3648f02819b03f46c64085804603f47018e5f1fbe3a747f2804106ea03ac11e80611d55011e6328c4f129a342a022c4dd04720cdc19a832f0622299401c85172be60bb41668045020626f4b3680851a16323c65294a3189e3414023814f019a33e41f38cfe810b137411c8045066e0cd4197831114ca00e428b95f302160b340428f0d1a8e39cc7138023037a01840af870d17be0a8c8c08f3702360b9c18784772a8d05fe23b860282bf26f4781837514ca389c02086cd01ce43820a7c563218240ac203408585da02147308d2d1c26008c3f1408582060bb40428d911a6a05fc11e870b008e40945b290c107ce35fa042c1030192011c11e83c71d3d011e417885d10ae21ac3dc874f0ea61cbc37e82a104da444c0af8864808b137411c833514ca00e428b95f305da042c36a804518ca36846da8d991a4608f40bf87330429011626e8239066e0cd41978a650072145caf982ed219207d416683c71536323c6528c7b2946313c28e821500c200a438c87150dca1c240e98045008e053c0668cff07e60214368c1591a15053e417885d10d6054c0a786d10f711b265328e270082147403081bd004a43240fa837501d6276c364902521823bcc1f383c516dd1f8e06483c516d6395c2b183e71c9d1b567038d0f1e1a398474f8d91004a010406481bb047a018441788570fc6085408291f689bb145c53290c90072042c11b82332be602849b184dd1c0e343c7cb8f0d1cc23a7c0128041037602641f78a4d1f9e1b541b98067112a0b6c8e4871920ea3f8436644dd8216299428b80a1046608dc8648039013213749fc82db2392571c83a83f908fa2c523fbcab50fbb4614ac447459d363f2c5b78fd521ca3f420dfc025008214740df44ddabe6293426e872d878e329226ec3ef05da137436ad23321f244140c3819321fe558c16f888c89bb33747428e411f064d1c0bf4443a4e2005c96c432d949208e213bc08b012a4a720d0c099000505c608581319f720f1c674410b841e537486495a70026005c010813119d235d408582311dc2589c06481711e522ff436a4171841e432409881711f7a569c674810b29ba00841188be700261f720b8c20f2192569c098810b13ae18ac0b881a12c3a3ccc20141a18c563a3a085c20f2192569c0988d7513ae33a45f387f729ba005c8ee85111ee6042c0bc82770c56068477080c912863ca41498945106259ac9b5911684ef3edc7b98fbd0cf658f410cc65f12cd068610795a70471042e098820f21923dccad389d717ce1fdca6e801723ba144408584431e520a4c3158d7519d23b84422911d1c91042e098820f21923dccad38d7519d22f9c3fb94dd002647747de963d1dc203244228e49256e042c1518f2904ee544c3964131841e569c1de8c4f0fee53740108013194a04c41188c8f00c22c9c40986dd09ba40cc10c823b22fa528a0b8c673034104c61de8ca5041e569c62787f723ba33740988d132c860cb40b889450e8a265c41880cd04ae09841328cff12a2257c4b285b30b6a2aa24cbd36b0166259412c89508e8b1d14418936b20e258c44b2474584ae09944a8901712c905c65dd81710e8a28fc4cb91b923111d163be901716350cb65f387f729ba008400992b702160a8c7048cb68263083cad38239077a33746528c4f153a2f9c3fb94dd0042005c8ee85110c56250c65b80e90526043c378874502620cb43be82ea865b0cb44a241318c56083cad3823929ba005486491dd0a22445c5a68130865b2a749b58831019a098467f832d0cae3cca4a1c44325b2539c0bc821d060a0ccca678942908b03240fc894517762112098c2fd262a0bac0988b971b1e59ba747c33d05d52f9e8ee8c65041e43245f34b4d8a22083c3158b4c97cf0ef46f647f7841e47743fb90c91bda0ef46324b658192033c6c247f7a9ba0084009820f2b4e43243fb8be71e563cfc11887dd19d20a5c5b247dd8fba0a8ca3d8e8e9e7f4cbc7a44be79e7e3d1a5a6d14117ce2d34ac64f47841e569c8648f469e9344dc66e4f47a7ea) (ReplayFast.packedGroup 6 0x6fe06381531eea032c1a88bd9069e08ac4eb80c702a63dd40658b5d186214241aa8351252a30541198ad500c6053440940e3818e054c7ba80cb06aa0d445ae9295182a08cc56a8bd913ae0d3c0df8b0702ae30c48db86570455032e0658233042e072410a80e2819708e403d81cd0132032a0dfc0a11385054e0a98b9103ee06fc0a98c31042e08f410a8b090bd22efa0fbc153018e2f6a0dfc0c705ca46b20a9c213018e054c172823882a7084c063821706a20d540df8215171a2f64583823d02a601ec0e6821b175106fe10980c7042e0d4c1aa81bf047a054c03d81cd03ee2bd45d88b9b054a0a3c4e341f7842e08f41a8835503ee2bc45cc821b85262a3a0fbc21706a60d541a783590bd227641528aec837f031c1a88353069e2e345748b7116da0a640df8b69134e438c4b592310bb906fe1098b7113ae142410b82ef054a03a413a950f04721cac5c4902507e2086c5bd41538472031e10b81c9068a031c10a823701c742b416880e2819708545a080cb1689038e1aa834f2581032e10b835306aa0d3c0fb82a510b240344d88999108d031e0638ae9068a0c4410b81c906a6038c03d90ad02a608fc5b4821516da0a3c1528a7305a206fc065886c847f275c1a8834f163a2b245c28b9501d6142c829875f0f4208fc5339275282108fe14e821516d9054e0718ae913ae2e440a9823f163a404c5c2423f96d22ba410b8353042a2db414788e8842b083c93e40e3846e2aca063c2e5068a038c54b8b69215a0c444eb821706a60d3c28891dd21562db48068a73054a0ee40638a0705ea21b2063c21705ca0d140718ab31722144485581f5152e2da48ee8b6d054a08c459e8a730082073c4eb850906de158415780610772403401583110d420a441388b95018e2b7411f82151711073e0e7927284e32dac1398aee81c70b948568a9713ae0dbc10b835306aa0d3c28891dd215608c48068859133a09c419880e3054a0b3c5a08a77047a032442e40e3842e2e645a280e314f509c610b8b49156d038e13880e2868b275c1a2802b171a085c1a8834f046230c45ae850905661c6481986e50f4e2c9c93a8aa4868b08dc56a4331842e2b945d542f5835a06fa11fc353069e240210ac217047e06ec1a8834506a60d3c9ce8a2905ea09cc81c86c30cb240ba0dfc35306aa0d3c4e38a07273a282a0bfc37708ca11b4959414f8a5244ea042cdf502b235ea022c085008a17dc58a4045810a01140a78237046639da0a7cb150bea11dc28b8a6500724bdc98594c92c5a2c8a022c085008a17d458a4045837e053c1228045021605fc1158343042a33720bfc17f0a2e29948338b22837f02142e985d52192299401c810b069e0b840bf81bf04620d945d190a10816011a0dfc14f010a174c2e885cf048a01145328039047206fc25384ab028e01dc94a819103260154a8080ba85172574a5f41bf848a4324170817f029e559c0df8327008a042c4ca821912e2258a10ccd0b078e3f920a7c0850ba617442ea8245008a43245328039021608dc11980031746053c9fc804701420fbc25381bf1322086213fc08f2a01086672f8e9d04fe3cd20dfc0fd1f29053e1198003046e02142e98045219207d4532810b008e028411583ef19ba39047cb8f911bc63a140df8f82810b08641fa814f0432145c085828b0c0218a454190c905c2181c23b8085048a01141988b4f18162f4421c433184560d0c66e8d69008e0c9c968414f8432145c1458601008a432416f896b05c2181c23b8b73010a09141fa92f7261640c49c98a6d0456053a10cd3a50a2e0a2c300810b0c522a0c042821911262f4460583c118610a2e122808527d209f658a846b0bf657fa042c0450a2e299408586910d26021433490970c8a14d413e87f901324e9458a8e77261610d4235822f091a291213ecb150216299428b80850cd2091423580470c8a531c3498691212e14d4323944d008a09f4145823307de1d1420d8892851708e41ff9409252909f6af78438810b09145b985170c0e180423b827d008a432416f896b05c2042ca268a65051602840bc82310fbe0cc432a856907fe10e420292c101090cc6ad88a7f07ce0862145d0c905c2011428b8a65007208aca828ed11f2a4b0407e844f29d909f686482e10d2e1a4402280992616263c246822b2a0a053e0a78de2810b351c7398ef3228a0a2a022c085048a01120bbc60506f2302a022c351219205d40bb8085008a087411182250426145c01c810b059a0fcc2dd8b1508ca0334431421999fe0f1c7ec4177810a137401c817714aa3fdc23991e882ef0114118808521920b6c28b93f904322f8c13e8225044600e4066817684fb119483a9570843311c430186411b1d05de864804504624fe449940cda7f65402042c045044608c426e90c900720334a69808527f20cc494e90e101e20c2c348813daa0224ca042c0450462033426e8085043a088c112810b043205da042c4dd008a08c406694d304460d445328039021604f47ff9001010a16ec92d944d2a020c2c5bc805508661d3435d893282ef299428b949a810b0114042821d0446089428b8039059a05dc8e995010426218a10cc11b253a438423b80f12a8e4e8a0bbd257008a08c40668219010a087411285170d8209f434886990c3205dc185813d095d09f60668045046208640bf86c124ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135606384d489a7031c26944d1818e13421d0c0c70741068e06381a28bd30f1c99845c1a45a111ca1645a9818e41bc2e08e2e8aef4dac35d90470ac651bc46c85770b76152c462825700b632722bbd36b10410e0685d90c900260e022b4d0d905c5158e21688848a1722641384505818e09244fc44dda47a12d425c8a58895f12e40d591a521360582227c28f0db10ee606393751071048600e91e70c0a04841f2437983324fc2037c0c700de08ba1aad61522090d4e877916886a328cca1a8c12869f0d1436c829f1b7a31541df8dc2868b0a4c14a804285eb005417a433f8412070c0e0819e866317e42f989ac828302cc0a0430da3320764aab87f8860f18dc2a48af285eb0074aed42efa91a1f84608428da40e485a0cec4b9033909de309922c84cb08c478b4259a4b6031c35b94df0b71081600b827b2a39080e063869f148208420fdd39b1395075e94a83eb0471043e1ec841e81270a8c83a408b8a0e171c9894087851a024c045802b0406043c0fd81d7010e168c8f9823118d1075e146810f03f6024c2828203011600ac0fa8b55010e168c86a8b510ec61d7c3ae8c730dce1e843d582ef0af231f4330914928ae314459783e918e9043e101808b01260a34102964916aa31e4015807b03ea43543ac87630e0e1bdc373825918fa45249388c632232005c57c80830016003c12b8265021e4cdc14984e1196a075c151900284b343543ae87ab0ebe1e843b186e70eb21c1c01581f5159a09e482e87a3052a318c132825909c232d4855808109da002c30482a303ad0816146820318f2022c049808721aa1d6481982b304623232101c093011600ac1468205019207e413b820503f203241018d9716aa055c7308b9f21a909e614f865d0bdd09de73090d50ec61b9c95082311c21080e01581f52292398463e90d50ec61d7437387ab2542020c6048e111c9a08c45aa905d02ba169ca2b83e91ca9022e0458093851a07d4049820503f243247234093851a07d404981fb219231c2049c1f52192339a045c28d03ea09e41838b5505ea022c6268c632292021c63e823304ee5914646408b851a0c1c5aa81f5040607ec71a8c3b18a2022c13b8233010e4dac04480950126168c9b18a12860f0a3418381fb046e30ea183c23718990bd613c828d03ea0bd46268031010e49c463e82330cba596464642f584f20a3428281fb29f630ec3ae87ab0466021c2bb8c6884f30a340fa90dd040a07e401882371c7e3984938823318fa384432e82790ac238ac13b88091b2d0bbe32e87a309ca179a157c29f15990a360fa8275a1925012139c223003d09a610489ff038d073e76c82af229200d47a681cf046608c46b78f6f04e60d642d48ce301be472c0648e4504d23c8c14682a510e2035c4364269a29200d428a85d525de0b9480241cfa29207d474481cf04e63dbc11b8d6f1f62338c85280c92a0609a4722823b29f23ebc1d98f9d00a614cc59889f10baa4bbc176954a839f3a247a6914903ea09d47b782371ade3ec42d491cb1c8a338c020823d039e0a8c15290051e4509d67448f4d229200d4188835904ea3c8c177828d05ea402c0c68a0e85eb0cfc50789c927f252d49f14275a29200d428a85d5200a03cc40e961304ea306430a91cf218d09d640e80f3200a17549779149006a145455a8f31236601ac4f28bc7253909ce8a480350a2a0c441578f4d04e60d642ea92ef200a03cc40e80d71f5a0b94744961323ca43447d58275018e27b4523823d1c8a125416081e103be3e9c27e89c518450b968eb81df03350abe8ee8a3284e73c8c1888f4d06b20a341398275a01a16ea139ca1927f224f2138c27107620e8c66742719ed60ef4668423fa3fe35c4b2a4229a06a32e210acc59042a0f0c6ed4215842a375c62c8da91bc60fd41f98d1907ce2c546ef80c9004637642af8e011812010c36e846b206a101c6ee421b88d6010a10bd0330e0e2f3a10ac3bd18b107de27e822f0c9a570a0e6c20b222d002601b8008837f23e419188aa8283087412786930281067e10e95f283370894111952c831b087418381930f9505161fb823882830874114830d028207040ca801e813f027c1158311031a08e204fc22b0622569c04f80c70d26063418681450282061c184868b0d32007c0ca9593041e30620cac1db2bc9063610e8225285d05fe31593b881c30b8407090c681272c4485b82e90d12024a036cf2500d9054e06381750421038e1b9806325cd032e1f3841e818f031c065819f031a038c5ea815281c7038c06580c7033e06340a9c355069e385496040e38d1e06340718153042a031c28b80390196066c34b83510d4206541a9869d069e4dac2de926708420fd447b90e3126629ec55d848d01920a840bf906f107d054e86480c681c7031c12280e302a6031c0cd869d0d1e18cc23293b482a708541a795608197032c5b6821514e60f1c5c640e3962a031a065c0e301960b3457d40cb81962e34063850f03361a7401c8ac916d249ec1bb8ae908d60a3c24688f081c70d4c95c40cb86a20d4c0718b6912d614dc0718b69152e2ba416680ca81c7085c1528537059a1a3c1a9869d0c6e240a065c0cb1729031e06383bb13ad032e3188ac6818f038c4eb80c702a63dd40658b5d04662b541aa8351252a305434b868f186206fc32b91ef0cee46dc23a814d0235) (ReplayFast.packedGroup 6 0x1a0a1a0c54b1266082c10792370a8e15049aa847d23564fec1a090e312d708c41b44341841e16a42a58d391d76369c0ac88b9068240524a4c54b126615045a18949128f4d54a8083dd128d25262a589330a8e15049b5846b08ca560c415822d1b0116a62a0854b201a2c541fa83ef07f250ec5a185a91266251c235823702d625024a3d355091a0664a5249398a0e3a8a428ccf310a22b9a44fc22d126521ee0908b24830f06440c48199030e07fa41dcc2929010ade15b83bd0762379a2edc4f70bb5033ea4380cf1a39204656d86dd16551b261188c808cdf20ec25c84b5113d114e7198d5d1ec639e4a818eba86f312442098378856f316c1d18c5c84fb0f7c5a3422d9282572425984531271061e21994a482ef21ec9f940d9935203644a483191369036618f894680df145409085d500de061c0c481770c920a24408801d136646d49d280d9047105de9d281210baa09f415b822d0cf24f84090827d056e08b433c936b12e217542fd87e3162a05dc4cf422d824242f435a868b0d1201bc0c5822d024242f435a81c105d508b6175820f05ce09ec7fe85d504e608b411284fd072a24ca15bc27d0baa411414482851022007400d89b3277e08bc7ee84f1056e403c1ce42b796c224ca13ec06f030e062406c8121047101be0379563056e068c04c92f680df0264058827d0baa048485e823900de192411284fd0cde1ad431586c9133d19be17382eb0382475a037c1210472066413e85d50cde01bc94a87e3185e1812337c9b301663baa13ec121217a09f2295c0ff208a510c2958460824319cc3348a0716162c542fc82370baa19bc4b5870517a20cdc0908400940f25ac499904f066e41124fcd00d15050486339866f0baa0a248d7812092d70cdc4b549f587b654624f0c55321520f9c11894fe910710e41ff464182b236ba266ca4103dd048600e83e52a9a13ac090422dacbe14d411684fc899710441cb44c58cde19a41d04341a9aa40320bdc237262901564fa93ad289e14540bd84cb29aa0d044f0803500061f6c9428239098a01dc2b684cd07ca3fac8a591cf20023ffc90a853500aa425c441417ba75a513c4f090bf13ea0ce400192af006a14548f3817b1c590ce6a2793ad13ea17e43ed89f5289e4eb42fd92990be617e41a089e10c82000c19c8239277e1f8c38a822f0cce47e24fac0a11efd27c635a96508dfb091c37e49eda8b61c124f3c3bf1921278604b84cd25920d047ff451b8a3638724efcd830b4636124edc48b0731275e35d85f92ccd273615a9472939708f4a9449c98a1a1a5c27e49c78a4e2bdca554167842243ec65741638a1a5162017c02f0036045c028801b005e058c0b3885c8d8b082c88e4641a5e217548028515229200d4a3a86c50c820b7c172924c823303d408c49c3a116267a4e0d46b158926f689a907305c50c5e5218a1714220c5c512499f933e0eec67a499f933e0ec41d78ce6933f56447d0484f933e213c0a0c23b028126e618688dd020e390c42749b192ba16f22c1c007206d0c360a088dc83b7049c8c74141828224349b58099211210d40ed8929123e098c2c141418282231a0edc2d511dd050646e890d06ae076c188814117da225c18689b10622050444b89b9041618d449549b9a87e1fe24d8c357062205045f6889706622622186c17506620c3417341db91ba2fb446e89b103b6076495b811b11ba26c4495890d06ae082431a8331013202cc0e192610baa17440e0930b25ee53249c995e3047126c649588dd016624341ab824b136227044de8231137126f6059824b0ff21664349868b0d321e1c2a48bb5138608c41198a6321124bdc26783e9137a56b24e1d36b13852706059824b043a1fe434987870b3219941a180b304961fe434987870d161a6490a89b913822ed24e1c2df02fe031a4e0c20f162a08cc97b840125ba12ac4dec5d30c6526e658a93c093632fb446e49ab8462092a186c30d03b21fe417a8699038607040ba86412b7126661a4802f01b9265e9b581750aa9252e4a589b9033a2702042c0851f89263e8e785351b8925ee5d395b88faf03243eb46d198ca1b4462742fba0fa0bec09989848d031a042bc40c7818e26aa0bbc0c702ed25c60638b4c92cb031c7994301818e0c024b1c0c7267901d6063807492bf031c896494d818e2e1a4a1c0c72b190ac606382b09213031c8844175818e05d2481c0c7131d23a60638d3a9147031cab44895818e582224fc0c7093d222606394c0910b031ca424871818e56ba436c0c72ab1218e06390648e77031c39d445b818e116a0a5c0c702952176063959890af031cacb4847818e319a422c0c72aed20e6063904c9063031cac3481d818e279a2f5c0c70bd51f8e06395308f9f031c45147cb818e308a3dcc0c72aa11d360638df28e8b031ca6d40db818e036a39cc0c711111cce063920e8e5f031c850472d818e311a34ac0c70d29036606380d88e57031c6154715818e302a386c0c715b11c2e0638b9c8e13031c53a46fd818e2eb236ac0c714a507fe06381fe800f031c00346cd818e27e2364c0c713e91a9606389e08d43031c4ef4349818e0d2234fc0c713991a7606389088d37031c41c4697818e1f3a347c0c70e9919de06387388ce3031c5ff4659818e1a92318c0c70d3d1866063869a8bdf031c51a4575818e15d22a7c0c70a9d)) (q (ReplayFast.packedGroup 6 0x26c285854f0b6e4b14871905724b630640e085a9003e09ec21994d88b6f153c49945a9813616ea2c9d5cd1d9d153e04d82cd0a8d142e16692c50136015428586bb24b65344857913d0b72269c2c58531a6de52e41d1450b859a4b1495641e59faa19747eb409b818a0b3496292ad0b52151435d850b018a0b3429882d10a5201542a786150b6e1c14a53859303ca193c10f86fd11d2026c56082312a15193e30a85450a520314127842724da21b22c9c6150a5203140f7814f0096164a2dbc2cd018a14c416885910b1e162ca0985b300324bfa2d4c545018a0b3429882d100aa06240c5854f1582164c2c88a6b2825164e30a85450d7614a40628705294e23a4127951e8a9f0b3496280c5134d142e06290cc89a7448c4d344cb818a42349cf8a5088cf03142dd445f88be48dc83a41458a0e14f43d287ab28e1047e01a947500aa047a04fd36b010a14449ad4085a6d602148e28175284102162658085028a027c0bfc0971205027e9b5817f0d324ee429180850a1a1a2c265814524aa164c2ca8565260e178c21093c3013e02649858401096212ec233940326aa1f8458f93c92c6e38c49b58901292a1e343d98915126a097433188e0828b15940a280990801051621b85670ce60512265d36b0d164ee428685230d3252e427e85d309a6142c26583e907ee4c0497b95ad2aa5142e08d81b31331134e9b580b50166134a265d36b2772148c286808502fe026427e85d30baa0df4a5c868b260e1a4c97b930b206212acae084cb0a160d0c6cd938e810b148c9b593b70b520214a5c8b14810b16542b3855926d616a40bf9431276e10d429183f525ee143c1f383f3158649ec81892450d32153c58a925508d60d0ca01935505da030c45980fd010a31846258c8b00522daa042c3b1010a37c46bb8e93004a552a2d4c6990d164dac9db943102ea18ca2a7c3f50a464dac11c856725c1076e985812b03b500be01780c52b4d151e92d90c4805f0fd4017899e87471754a3a41878412484a017c3a3005e0fd4219948d030e275c35d85a928ea0fd4219948d030e1aec2d485fd15050e8e219948d07ea0b42017c43307ee0fd435d802e830f18ac168402fa61214fc2a285b3206e52ac2ba862526aa529c00d86a1005e120a098c131077a0eec68740338d7616a4019851306ee0fd41f7911b08d616dc5e58a6d0a7e061a113c5470746153c11390c88b531a5c2e985a8844f089c35d94ef274218bc5b9851315061a5c2d4c58f2805153e2a3854b97f635e41d88c4c8a8f0e8c298c0c5219113fe29f85450d761c14a5386150a9e03142b588e9291e1a6c827935323fe57821d1c2270d764dec06285450746310c1e183b11ade35b42d9941d09fe185455f854723fe14c4909953b0d3654ba2a3c0c5188653f4694932703f2232227fc22726f60e8c0628c43078635bca0e85b3076235b437482d11a521d1431282e303f22afc5f984a487474dec11383b5077a0e8c62484ff18891506366953a89ff1514062859f038e004c01087311429121e29783951702007a229cd45045b0f1c61e4227844e233c864822d0a2259a42a982e90a4e4eea116d0c9010e267c9bd853300a607bc97194bd0466093a113c1c3125624cc062822d289a16ec21982270d7e1cacae28a82844f08b406285bb086652341a082272bfd0d060628210844f4dac113892b126611244fc86b7045a121c223891b018a16ec219948d0842496c5c0944d059a2c8c17388f725e641141a093872bba000c9e38c5f24710d06499892b089212c481188b9063e4212116c0c5133e089e01c8517125624cc062925b289a16ec5c0843307ce0fcc528822d0682112488d94bf08a613f4a7f8227291a0844173822505124bca113c933044e4d42229c0c50a2e24ac499925b0b7610cc1f98a51045a0d04224911b297e2a0c23583e707ea00e42298e0b23a208249dd893311ee33cc87182311ba9114e0628517125624cc92d85bb08660fcc528822d0682112488d94bf12362a0ca2685c108422e0401c8395291a084400f82cd05ce4bcc8228ff906220cd4a9c434188fa44fc9aa422d818a16ec1f983e707ea10cc92d803908da123424493550312066409595bb291a13c48b0823121ee1342062c54b0a8203148068039162a11b4499834107ce08b21a0c0c50416152c2a3900d041e4dac58a847308ee560c1a094fd0a8211b4499923700064cfc0c385b50b6610cc24691ab04620da448d88f710a2438c0368f430ed50d0658a893308da00e42448afd05621a4434c83e3044e15ba116cb43128d04463c3952c818b082c107900d018a13fc1c2854b022226c435f86b7168625742a385410b3e07d44998b81128e48dc232846b0892111c599828711ee375411b822d0681044680685470a824dac2a580c512ba16d41f984ff022211f434d84fd16c60fd4210859f03ea24cc327820f041623dc116834106d20cbc41f80fd2012343414e8d1e868322e4499923721c603f44db8231068108b649992370b3e4d8419d823121c608b41a0d00908a504462da854b018a257434b83f30a8e15044b2811113c219e2062c54b1256152c49985a90a8e15048068039041e082c91b8949084216d41f9843307ce0d0423584470896560cad080c521c6227c75d40c5a6d64b1484980fd034a350c650882b018a250449188e50762) (q (ReplayFast.packedGroup 6 0x29b481b839b0e560ee43178bf104ee19522adc33b065e43245eb9133134a022c2524455a192156c1748455133d17465eb936b05c205d40359015218e17443dc836527450c0618080b311291cc6099921e8ab74dac3a08997228e1ce485e455980b6232a270cd4d1fd10a8628684e2821b10e41ee841e8197538406540e5821a039464e40f788d6144c1508b73208a17ac090933881cb157410585591dfe13846d7855b1d6e0394a07851307623b9c2938b1509c611c407b455da192503a2add40f193a156477f862b0a260ec43b54559a81e00e464e855929ba1f422acc4e11b5e178ca0790c900723adc14e80e511de23dc31a91c50a86082c06288f1246e184c83a93552a020f7424444e1a81e145c93b940f0a2e42ac0fa88311c423bf43eb8eff193a2dfc23684731dee3be42e2873116021efc3e187070f560ec477383c71df647742938eb709c61f542bc84e10ab215742ad922b04a60aa435390389063503c28b87d71dfe3bf43ed8eb729f218d447b829105363a9c76482311cda574c23684731dee512c77c48118c6a2eca3ebd27b281d1f461e38efa8f4b11cc93b476b850a3b9a3a1c5130541047e07a85d3023d1cce16894348c83145452442a58a220a1629384e281cb0394710820b021b3bec1e38c9c81cb3a9c14780e903ea0a9464e802501ca1bbc08640f79df2040c2ea873305323b2411b82311a82190477e8e6d00521e741768289050a03dc89147339df2040c3998743046e08c46a086411dfa39b401492eb164e3b643718b730de62abc77b47439df2040ca238ec916763bf2399c055024217ec764815b12c11cc632d8efc8e4f0a6c14c80428913122422146fd88d62c52350c6a11252097448646a1861a577a341c8231226099c49445058a1a14142fa960c8cc705940b481a28c8319046a0464f89e213ac271463184b65172305c63109c5176e35a84bc8b9b4c2c84345b7a91622fa2cbc41313b5133626680868aa74ab439389a68a9b0e84181869c8a4304947bd44ff8052009462044e38aa603142a64137a6d604dc88b89b2896f3e2c32d8f86891310643878bcb1ae25382221c50f276e45ec2a640e58e0e0394271922a884f031479780b78b221aec72180c50a7e151424480b715e6110c30a8705157e17342b5915120da519421340b79c8614fc06285910aea02dc16e91bf0ad6477427f40b79c8616442ba8625157e1d14244946f005e031435d80b717f215aca4790c9219a1cca05bce430b2215d4244946f005e12dc91795a509fe15ac8a88193031602dc09c44ff9c861644315848928de1aeca47869b16ed12de72180c505c51226083848883e320c40f844899c86122406282e309120b7472185910c4a2afc3a284b709fe2c5418b823104e112de72180c509120b742a2936b0b22189455f8745059a51bc017842122a241b4a9d82390686432486690bb1a0e12c44d288c70e862432244ce430a8a1aec2c884430c2a27b438285cd0ba2181a221ce430a8a14fc0628591237e207493582211d0d10762468489025640da1b4c323096d0996568905e828b14740a2421b8052056440841ed999a0fcc7b281eb07ea358c0f687d71d8107b61f983f507ce3d6410d81eb1eca358c0ac8f690abe009436e86e3206a1bcc2038f61021203a40f686d8843707ac7b28d6302b219ec7a18179117507b68228a7920ea0bb473d83b11eaa0f9c8458f59080a1f320f5c1ed03d6373413283f31b9107b66d381ed1a2e37440f58dcd06d2374c1f38dcb00c6157c58a8c5715261b7437390350f62101c3ea821b1b9d07b60f683699b9209961de8c5683db07ac1fa8dcc83d70f0c62b410fa41a4b4a045c10f03ea022c52f91a723520cbc221408b811607d4087808703d607b4132833d0d7a290419795d084cb022c087808703ea1ba40f685970d7a0dac0c5841d148213a40f583e907b22e0c89a87d104761c5c33d85fb137107b60fa810f010e022c0f586bd231207c40f6801314ae08ec8a7918d04ca0f9c1f48b05090626e2132c36906220992087c08b0d7a412435e808b0b6e1484849818b03ea072c1b4832f283e149c318810f0e2d148604586bd209214843f092148a431af40fa85212a6616dc2ba862b05ba063c4fb8511219247745c185510a4e20ec15b8345020e0a5c487907716060cbc25d86548b6f022c2c781f52841153e31087cb13910d4628890c906a114862d8808a85df07b4043412fa1260da40c589aa81171af40fa82ef29a2022c04385b9227a07b42c58a5f234e14541be94b92aa9022e17781f501160e0404582ef0d7a424c0c5896b22a1022e177854503ea0b7453e82ef0d7a022c2c885a881171af4315862505ba0bbc2a2936b29a2167c0fa90c929ba569c0858013002a005c010938d206e304c2d98575157e2e0ca538b57236a355411c8b21025e176ca478559116a20ec2a78a1518e233846758c850a42022a2a7c05b29890bbe0fa82ef0a9e021c2db948d21924c6a2dbc2dd162208dc4de454f85de07d486486bd0c4a18aca6e91dd2b4e1444a1083a10026005c81b854f2616421c24e81068b5309341188aa88a9f07d421c835085df07d435e850b21920bbc288835085df0bbc043450ba60e10e204dc5b70a9e0b34962809b289a438c28585a90c160cd411192388b530b34962854f21c656a42d4450b859a) (ReplayFast.packedGroup 6 0xdf43a291e12ce515a64868907062a22c21bec745018a0df42b4858d0542443c747885a8ad31d14a50437da87214fc2a285bd0e8a1adc06294a10b1e162c1be82530cca298c1fc8c1327660cf42b44881a87213522dec7450d6e216c82385bd0b1616341be930529d62c541fe85b520a1216e3a286b70b7a162c2c6885b06fb0df4150485b8e8a1adc2de9305162a0b423a2c71d0e8a1c740628e8f06091d160628f2e8e3b16cc35b80c528b627b405b874509aa19d438e83f305a11e2628396408eff524c2624779a22218ca369d329182102f6b0286d2817302f42ce80b91b8d1dd67fd91948ecf120c186473f8a1e0a12380c8c700b6208a37bc9c90c4e0a82369ccd5078e3e2230bd1c31265183e35e89bc8bc31af412943a5874a0e9c1df8f2c882f4bf47e4439fa0ea411491b9524800f001c20b839e88330fbc1fa84188b6b0054a6e456b802615aa2ccc595238a1664a5c4591830a1cfa2b3c1b3032602bc0588dc702e5152e0d484b5166914669e580c913bd126630785e082ef25f40bb901084b7216c4f1825b110105069b58141139d0c16a6e801500260314ad3849921920c1411c8567045e14bc2d9858f1c96304a182c0c505d612641828511018a08d488d8788860b3814292864f29ba005406295a72ce614442da82390c1608bc18282eb06d64ffc1744499818a164405b85190b6a1444a3b84988a5f189455f4519a87a02dc06282ea89332aa417543d78cd2182a1eac42d085620a21e7d237126504468cc821f02210d6e31a88ce86974daca064329a6d62462156c66314ad08a6263852f222217fc1508229086a0e6ca4680130422071a114d1110a5e38bc34c8229016a3072114c229044e3d7ca468e1685131614a79422992661a2430f93d6844f4dac49e40aba7f603345c0844929d9019658a85170512357c53280390a9601943c382f501760334243954480cb36441448d5f189a0f0c6c183e71afa157c1f98d8b0a962c545328d2b0376089c24c8d8900ca364c283865b09ce15ec28c87a704520e5a032c2891abe152c62683b107862c546c183f307ce12646c480651aa2362c6be84950abe299469580410376432493d8d21004a03ac0558405079e0f5c3b680670dee34cc08482311c3102ae2ea839900360a1c16f893280cb360c1f98d8b07ce35f424a82891abe31345328d2b008206ec6a290c903ea2b4c1a58aad080a1dfc3bc839707321b4c3a3876709e2146400c83d5165a074c0ea84e7015601946999191055a364c118822f0eea49ec6b382ed0e023484330815b06b60ca224ccd8b08d611b43cd8d931a424c346a885070cb6368a1a5cb93079d089e6c88517189a0f0c6c183e71afa157c1f98d8b0a96089c34486910d32184c30b93fb090a15bc6c48231092a359c33c84410c021e9c3d18d92844f00e41448d5f189a0f0c6c183e71afa0fcc6c5854b044e2c545328d4521922e0444192c105b60b8447b8439080a53841c8801f00be44841a582830ed235443bd8aad09323622441c153261652ca24cc46b08da4c32144cc4d05120f0c6c142898a2e00e486482cd04222c5448183e707e60b346a28883051230b404d92c1087207648a7821f0cfa08fc87142899b1626ac07e8499089a19fc08b82891a420a3c6a8488387ce0fcc16681cb14a2220c7f992c12c46438a481c0df086a52342a548118bc620422e3c5c7052a1974834426984d2004cafd46ab98c6032469041a794422584512863d0d56069a346c9030d1926f68e9863684b303144ae82589373498c26249b58cce133a10bc5611672085c3d349b18a2a1e0c6b5820b0fc214a488e85b50b66153a269c4d3255926ae45584b911f126a61b184d0933312dc7c648a39fd2228a04bc0970005265e23390c892e30a7c6d24345868a50924b5c96b0086085414a8dc292d725ac78d829f0db125ae149964a8f8b44a4a7087c51061259601196409293103420049478e722c3a32ac65507411cc618c8730928719445a5490f804656aa0cac0130329240e3938db881f3064c07c45db8bf6176a08cc4690231081600e8204839b14440e6411f88de047a47dc4c71e7501d603a93d0857b06f479c41ab802e0af209ac1ab02691d86190876081af00d406b414982924812474c1b72079232e0d788fa913f14344a14749859a1d22407c66f085e203a422c1890332211222ac4550e7d218e15c930690a31d443db874b213a1ac42c2851f23e2497a423d463232920fe0018214906310e444980e48faf43ec9a5456bac6a502a2b3c5670ad615d23e8c1991d291f3e8ff899e8ed72cc44cf472b8aea163c7254687886a4b721d2c3a519690c0e35e91a9234e1c1418188628c5f046c02a84368c2313a427986112cc117462a188468197032c21c45b18c2a464a2adc2b928d511563c99248877317ec26389f0875b44fc1504301a96a0ae60db80990b62423c83892f720e602c405785d105720dac588868725b60ba4180808703de0ad45114301813241c42d892f720e602bc2e893ef05734bdc8399071015e1744058930b036e4dac0618231065e0d941d683b906020ae43e782dd002e071c27481ff27790eb686484f109d627dc0f781ff038e021c01094071ad60eb45e488cd2542168c36e90330566303a1dcd071016241cc985908f08aa0d94197842117ae4dac2ad8613210e)))) (q (q (ReplayFast.packedGroup 6 0x52e44a1822b0686297202ec435064d003621a800d059a0b3c02e90e3064f422c9dd405d859e017400682cd07ea10d49b581b70a1641cc98580dd0d1202c4193848f21160aee16682bb04222b12193c933059f0034166805d0c6a49ec86f83f307ea0f9c97b84ad2062086407e8ff3162901761f9800d059a027c287805d096e0f5c1fa92f7248a01fc21a84df2116271ca4f8b1508d60b3c83a926b27260c9a1ebc54313e20f5c38544df896e0fd49859087001a01742879245059a4dac3f08b1f11fd12de1fa930b09171ccc39f8525277901fe97b817f2b3a40c202ec05d26d61554abd83f50b99017654f88c8801b43241f983f507ce122c022927b03ea030c6658f571ac23d8c0f580630046056403f86e30dbe1bcc36b800d00b9122e0ba8ccb07ea35841f38f5700c60f1c7b38ccb004607d49b580c30fc23afc71b8a930082455216cc1b3260202540c98172856314ec4674201933e437c34741278036049c24541e5aa5e1fe20a2c0bb2799002e1008049033e0514b36800b096e59b4005927b01050516b36800b24f6020c7c6400bacda002a076c9c70e7d002e005927b01da33547c68f8b1c7a010428380bd0a1e527c7c285c50bce1f1c36d81a11aca2edcb2940eda4f603b433d93a50342361c41640eda4f619ec076800b028a18d40c3c211119d0516076927b006e143c949949f11a205141588934828b23dc9d281a1053627cc45240ed801649ec8648b1508e611b40c380ed0106051472c8e571caa394428385c5269a1f043e186c70f5603942d18c1e828b49ec58a84730016432423681870106432493d817501da002c58a847308da061c01b8517132e000c11c933f0ada01dc066867b01ca07946808cfd19f633fc9e5814483cb03941e383b11fa6360c7e0815d019202ec4208dfd10f1061e66a80bd01ca061ca3f408395220792005ca65162a49ec01b8517038e082c0d0800b1a020f1c7ed400b806e11cc28b81c70416002c7e983c719f5002e236800b0cbe196c7c5400b81ca020c66a8f851aca2edc2e2802305b21f1c36d86e500ba002c54942d9a69a53e47c4408381ca0b646ad8f5b13e605742e280830dc61e849a694f91eb90b6614d835909be1f2439a82d88403012410086c514ca49eca7c86348d8b1b1411b85bb01ca037c49e851910551b1628786c4828f529c0a347338a1e138a260d27b0c6908061008048850b168c4664201a4f60804118823729a603942dd8285098233f40328fd91d320acc03087190dca2a4a260c0e50982085c1e38cfe89830f1c64442859caa39647288e571c1e168c2e28aa1125211cc7294201a19a0a1411b81d1006e4604a698231098200dcace927b05621cfc10042b18a86471415844c1806e143c06f80e529a649ec9a280c5258230b40e58a5712664a242a18fbf2ade03f2158cd712c010a1601b94dc8403143c0fcc64f0561061e1b281750e7e271c1709215030d067e54f80498092304c519819f242a14443f0946f0509073e01a8b78833f304c024819f1466149ca3e941e833f28cc0cf820f1e99067e51982cd0416304c51980490a4e485417a8787220607040cf932909c608cc11884c11ede50cc438822a830f031496040499466304c0728ce3039e3d341078187009239140fc88be839f304c5198511059a073c9098732839f03945198ce304023ec41058e450082210c0e78f6f046e08c46b790a51d120324159931700b9210e519820b1c8a031467193a501ca26744218237046235bc74480c928f1210e9fc93e4839f0a6c14c8fb3039e37a2024c3651f6647746f495a71ade3ec414b829f1e463dbc13482311d1239142b08061042601ec07280df019207e4024823d1f3a4ca4421497f8456067c9194667a756199a4bec8d1064222fa4b3c0a704be43aa4a3d55f053a0a446d2445d9a3636546f68d9f08ba37aa456d2d5123921f68b288b88ccf05ac570896685630ac449944e185be078427041d78cce192433481d70801096e12d89dd10fa096c5184895a5f624ca442c8ef246a231a441c9d326d62c6a438c36b25f5207643880b511291cee23f810686d70b84441881d0d7a0dac0c4851129ba0c14a10801713ee041c39d88849107477497d481da7f24322407c03729a65404537848d2a4e2e9a3a2d3eb049918ae96080e4859f22ac45782cf1159090e330897e830b0614390824280a3198c0288dc68bd71434327929308d60ac2183c5430c42189c1b285eb060d0f5e327864509a90d961b28305041e4afa1b2c62b128e18ac28680c505d60d941eb83ac8e2710d41f24085a5d63202019c085198600cc3a2854189ae331a019c541010a330c28683ef07f2028404c89a1198e11ac1d48cbf0a4e1cfc5a380330bf6203a2a0d17f010b220c4be8c3f199638c42a080c50a1a149c2718cbd19261f846368713010a104421c47138056207464087950e260aca2a0c50d0a4e138c2a885b30a820b42441c3f307ce331c4418cc092fb32f46658903846e06846498cbb0be21e543ae87ab1206331c33092a520b233042d383eb1985240e1f883f7198252dc661488387ea30fc93d81eb162a216e235821b19891d168bf8c931986332c2d389f3187e143c1f6933f198207ac01495090a0e0914666421b81d6086a35bc8b302de24ba332c5290a22138a2dec099087116368718e3086fb) (ReplayFast.packedGroup 6 0x71c8558013203a4b3c043894a82530034200408981320034200809909ee022417682250ca24bdc3c791ed066a4f1c037936b030e1f2c3608565079201bc0068421086a0f7c09481372166120c26e81a703af3c2c14e8db0826f10dc23d95cf15964a2a094c06f001a04a421b84d51386573a094c00d090602ae0c3936b061a24a412e8912811313dc2758089135a13c404c92f7261601bc0c3800d26d602ac11c834303664c044b181730cb2159c97794750bde054c81b80db8d422692055c099001a5502044c4eb215613ac04c806f030e003416c81c701120d0c200856d0471022600b801309ee13ac278809925ee4c2c112878f06a64824143406f811202ac0378365001a036c4cf936b0252506c20a87e301321004339823882530224055806f001a036c38a809903ad036e055806f0be617e4044818706620d4c87781e505c501be0c3808905d60b9c055806f01b604a49b940db830e022405582e706ca01bc006861f133e10d497a4089826e02240c380db255a02ac006936b125608048e7873904524de2100c0db098e24aa09bc2010112061c06d92ad0156003415c892b0bfe04dca0c42b9840202cc044818701b64ab4055800d057217dc2ff89b924c654dc196813703ca1ba49bc40d9919a03649e942b9830e4dac42742018156080426280db015624ac2ff8089215602240c380db255a4eb404c84c70575080606d80890156080416785ff05710b3e0c3834a8573036c9b5808926be061c95683270156036c100800d26d616f46178415280d08069b58435252d036e0448187275a4f0c055842126d617e42fd85f301b61a642bf90ef040224a4489834b171e14dc81d4201815617cc2fc80db21de02240c3936b134e0804090949302520cb497c84d28403269c34c936f0a5a1d2206dc0ab0bf602240c3800d26d6036c30a8621134e24a448988c704c6506206dd3ad015617ec2fc86b50112003426283a1065a19143238649136a036c3fc86cd0c6d036e9519138811302ac06d80890d6a17ec15c863683b7076c247408981b602ac9b5808902c64ef40ed89328113036c055800d042214540e087cf03b602243c1948d08220e3c5f783a10cda123428a85d309fa1004119856e8113123c044935081b71a24055800d086a036c31086130401036e21a86890d22080c055800d05420b3c10840ab89160b3406d81290156015400684c7289210748888481066e4df206dc0ab091601540c383d721c502ae055926509160b3449586b50c6502ae49584b70cd6122c166818701563f7406d861311fd12de35a848b059a1de2245c435001a513c24584ad898e5772245c48b0622513c4868497823602640068421210a1d5c258891f0ea6100451587668917513c245818708424dac33d9449287e12c4494891309ea0d1c842834b23060362245c48b030e0034210936b013230bc2008929122612c41a3825d0619122e1f4817513e224ac0ba93ad001a577220ec00d006a23ea1ebc6b5001a10d404c84c715c62e9c241412982521482193c00d013e10449bc42c7866e596a15cc09f0ba10226044930a830f026415c8187064e06de006899e830f06dc98592f70ce20b1c2ad8327291a061a180d08b16610b1e193808703ea06dc15c830110c61a2411b930b25ee41cc47482c7111213a4279832f2b16071a193c55b0a220c9a1b0c36502e90c9e18084e30a4e08dc431868926164ef2167d48d133d089ea46937883634dac45b893f033a2462042cccb197a021461f41ab951201e2055c09f29ad003658a817f015606ac006862905720d9416683f50842089c0d88915033a22ca113c0ab035617ec006862906ca0fd449a81b1a616505a0d5c00d02ea432206ec55f26823022055c00d01560ae4aff40ab857211ac4af400d87ea10d49b5800d036e142ca3580dd0d1224cc49580af01622e0460b405d8b3245a2006c1b101560b3c006962f1629003632b86b300ba00341fa83e7084224cc4958227070a0e0c0d593ad11ee045c45c831f26ee07ac8428751096a05643db8d591a6254a4813850109dd0b3e0d880ab00ba0f9c58a838507060b3c19381ab24a610844a0819d17e90b3e02e81b1162a10840bf82ce864f02ac1fa83e7086a4dac1c293572b76585c536846b0c6a49ac8e2957b0ade2ed2055c0ab0363245448d890d2c5e24741c2936b12320fd421092f7261605fc1bd8a6d115e245c21d8496815702ac58a817f06c21acc0d8805d001a0fd41f3842101860c9c47288a92c5e0674473432784ba0c9a1b0c05d08424dac11388b72c5e067449f432786c234e475a8c930ea6008c1d8877323221d92055c23b061a02cc98083f52616017421a8421070a0e0c110821f059e4fec055948d091d0b3e49988b32c5e067449a42bb936e22e203fc5430c690176167805d07ea10d4985807f0422523415d946b210e23fa15dc2cf00fe084419383f526164bdc02e90e3036e1c2415d893280ff0fd4985848b07e60b3c287809f07ae51ac1fa807f00ba00e494992f7086a108447f8613083a41d4235861324d64e4c11c8213101e1a34185910c864f0fd483982cf00ba4dac8718327013e1f843fc4327816618d49e28b14859f01744e089a680bb017428783f526d61f849858b1e80bb017430a8435211640ec8648c1909c218d493d8d4d28d60f9c58a803929c6)) (q (ReplayFast.packedGroup 6 0x1e40c3806f01120174055803b26d6030c059807f273208c410a407f811201740c3806f0156108400a84b1007601e406180b327864dac9b484d90f2e1d540068099086a08e4188908514d20b34a0681c10202097447288d500fe46f2059c00d0165030e4558079002a108403781bf00ba061c01d95a311e612ec0a0407980f20052059c21d23064ca404f861c80f300ec02e807881570d0c115821480ff422cb39861c80f3061c037936b274e24744578919026a245c25d890c80bb00ec0378187001a1084055807906960174476891d115e4cb4482821d23064ca4061405d802a12c403f81870696098c0378187129e10842529085043a0b3402e92ac80ff061c210936b119a0ca403f908505aa23d203fc06f26d6264c0df407980f202cc03f810181324c2c037818708424dac47a81b1116e24fc1668901127a4cb45608c19121609ec0e095ec8167061c0558099001a21fc9e18015096201bc210936b26d213643c5878d0ede1e043d988d9274e22bc0c387ef00de24743f688ed26d64da42588421086a12ec4888917238e464431e86ff21e20f341e5838d071640b48ad407f830e01bc03c803b04ba04a40558099011210d409b834300fe00344cf948d042208c4166810080ff01bc0c3936b013e250c03f80b3176a2c3a03fc09f12860d8497b930b001a4dac23f8231035607040e196732a5a41d461b807f0c2d04de04480992616003411c93c104e2070cb3983610a4e40dc271830729560b2400d9357050e1a344694129a72a07ea080c01509620264210823906224212059c7b90bea1b0203cc0ab0112026497b930b001a02cc0e081c324c24cd49c181450252040400f821f00f104a604c930b0166070c930933501760704006845101860a32055c0ab0075030e04f899e80770264044800d086a54d406181291dae325c4d29405206e004c01d886f118234f2094c0c3077a30f465289211935022600a811b006a045c5c0810300de061c2108935122a22cc25d86ad06461ada00ac099001a1004044809925ee4c2c0378187002a06cc980896302e6496432c80af0ace0f9401a801f2506192ca9e892b010301bca3a954700bf2ed486640158112026497b930b00de061c00a84e909da017c0e18511010208e41a18137038a535c5d29169061e076c389922702520b220edc0192412296a0e2c09901120054274805f038614440408239026e061c0378343038a031c21a81e500320e6c0ed82b503de57646cd41db85ea076a0f2c187018e01bc11c834309d24bdc985800d26d60f94889944101fe27fc00f93b1072e501413b884e826f061c4af800d255a01bc11c83430a2213a4499892b086a16b41f2801907364de2040c01500be070c27684e901324c2c0068687010224cc49584470902495c248837914ae4a543c19663081a1ed2040c2310d0e0054288806f030e003404086930ca64a5411581e4810308c434380150a22017c04c92f7261601bc0c3800d095602043b8822b208a04dc0f2c7f9034f1e0c5d04137830e0924a6b82cb018d020611880150a22070c0378187001a0204094d21303b5020604381a680bf145400ac089013201bc0c3936b025213cc00a80770d0e017c040813703ca489c4d381e706864a5411589b303d23ac495b80d9a84603620f3d2f700de061c10041e581324c2c164852903ce14cc0ed413780de13cc300868700ee061c00683650c520b8c09b80870462069e4a793c0826f14b40f39079045d0206279806f0c02022404c92f72616061c4d68081034d017e00a868700ee04a4279808901324bdc985806f030e04dc4d6805f034f08bc9138200826f04a400681370a5214cc4cf4137830e04a400a80770d0e04dc4af80c709e6022404c930b00de10849b589b3059608bc98f81a724ad04de279808901324bdc0378187026e489c0f289b3045e08063299393295d07960068187134e01bc294852d226a460c1a181d784563cf209bc08901324c2c037818725a60b2494e81e7045e0bfc1a58666802b04a42798099261601bc0c3823906a60d0c00a865324ae444c9138435026e017c0e3801303ae0b24845917d03b7061c006834b280d075e037818708424dac4af81a781fe2f0c16690770a56252c2ba8086826f10d409484f3013208e40c3806f0686005488993c7244e0bb41a9930b001a181c30082770102071c8998013026e05261b2899e826f0264985800d01860b248be813681030b7cb07405f82ea583a00ac12901121c4c00a81c700be05d400695dd00fe24aa02fc09901121c4c00a81c703ea2e9c00e805f030e01bc11c834305da04a4279800d0186181c30081490a86118c0ed8783280a4dec040845d166e436a040c00d26f601bc061887f01021b9c3b180fd04321e54aa58e8a8293003423d41378c3a54fc4d841298112026497b806f030e13f409485d32ade1a1c86b82388253022404c84fd25ee01bc0c3800d0252410c3438239068630dc906946c8253022404c811b09fa0f2497b806f030e1084094813704720d0c61b920d029213740d380ab03ae3aea09bc4fd0252046c03782310156199a094d2f700de061c1668175025208c409b822b0c9a518c1854137830e244c21a8496825308e442383428113026497b806f030e10849b584f109d613dc04482cd02521f2c2b686c10c5218b41a9817520ee) (q (ReplayFast.packedGroup 6 0x7f20dfc20f060a0d4206fc0df01ef335464a85a719b9037e07b81bf017a300406280df176e20a20dfc0f7006a432485d909481ef02f466a80f7076a333a07bc0f719ba085466a8c950b4e0fe462084ff176e0fb466995090a0e091466f40f799ba335466c81bf199e00e464a80f70b4e335c0e283ef19a61254ad3820b18de08cc4e58c82838b14440e240f7837e333c01c8cdd19aa144410a8c950b4e03dc0e2d11502f2037c5db883d018a071a07bc03929ba32ec66c8cdd01ee337c33d865b053a43240628a2681ef19043a18b7301ee59c20dfccdd19aa0dfcacf8403192a169c8f98233190506dea2684cc83670b54467417b82f60fdc1be85ba82f705ec11b93152b4e42320bdc0c502f642320d8c3a51e4e3c841d98cac834f131c265418787da33020bfcf0d1e1e196c7834175a1e630220a9c5a1251904e61e38111a782044403d8f97017a01fc66d83f31f2605d40bc8de102a63e6433d865b027221020a9c1531e8a044405e83f31f260f9c7c08175042a086c7c7846b0e862dcc314867922c6005c8cb41759d9e02f41f38f8107e63e4c0888cdb00463e5c0648174822302f46b383eb017a04441fa8f70822308cc03f883f1d063b3c0a98f451f2e00b43ca875d0f561d6481985091f0202f408887291f3208f45898e3e82a74f040a9821519b6009405e807f1f2e0fd458a8d6707e60f9c9b08f931c323e043f287e7102a157c02c81731f1e11ac7cc867b0cb622ea0b9c06301d647d42034153859a054c7cb8cdb00fe000c6b38023017a3b3c10880c902e63e4c0ba8f8107ce069a0bac07f0006359c2af8c0901ba1b9c7c787b1023e1f547cc417380fe000c6b380bd02e60fcc7b8417399b602f41bf83e91f02243c2028be482a70b340a98f171d9d054e8a482cd06b505168aa906a82831f4c1fe413981923b3a09bcb77162904d6602892882230fdc1f58f931f024aec7cb4101886616ea06dc3ff08ca0ff206cc03129b9020e04189988077144c43d40218b7600ec061859f0216265ca6e8013004250ec182823101b21cac15240d9809247cc748403b8a220314a37803b2192354a063c365084e030e0628380816b479c4a640b3841209a2058c13f04ee02761bd8189013902be90a88308157031489e409f814e1a143cf8723054e147a04ccce527220efc7cf40958bd233b41d78cfc8123006c6b8839c811310841c28489112502061439575270101fe00693a480df186c499405d80ba1c7c947823122010176b1f803b816e08d41828e050a2208c46fb40158382070c0ec8110801b005401d805d0c261494b19801500760174312800d1c62005402e86150c26061c47f405d802a1a2401d805d0d22070c305405dab2a00ee00a86990d2201bc0c3805d0112024404a808100fe00ec8c18d9b006a045c85580f101de520c275939327450206040809580ba005434c86910d1201bc39785150c26071c009874d010e2322048c05d002a1a64344806f01221cbc28a861517050246044929d00ba005434c8689030e003401d8615018e269c35291830696506201dc03b001a11fc4954089802a1a249b581b326022fb405780b1012202240e7912501322072044c05d002a061c04493d512bd024698080b1015e025497b81b3002a01bc2e7813928e902260d9805d17da00543448691012a4bdc42b81870e924dac98080b5016202bc985814d007600340448035012208c4aad8139109d02260e38cb109d64e8c0b690e92041017600a86910d12003402e817502a6080c04f81b3012a2fb497b80890ced027e06c801500ba05d40a9800d013e02ac05981eb01863d447a78f150bda32f206cc0150d221a2402e81750406054c0e185d905821cb44d692a681870054348868900ba05d410181c30d3201bc0c380c3062208ac169830904664bda061c01500ba054c0ba809f0156030c11b957881870054348806f030e4bdc9c99578816700540e081c300ba054c348868902ea080c04f80ab00de061c006929d022e03c49c9828103ad02ae0c3800d0112438a04fc05d02ea18d202ec1c3002a1a64344806f001a173c397805d135a18543b582108133185430f89328077026401d407f830e01bc115834326d6257c95680d91d6100ee00a800d00fe00ec242899e807700ec49940898c3e1f3a01dc07f0076020600a81870c2a031c31a407f802a4dac292941f002a01fc30a90750c264bdc2eb86910d1201bc0c3800d176a1e3c0408343045609c421a868e8103005434c868902fe482c22d407f8076061c4af9595002a4bdc98585d70d32003403f90e30c3e082c28882c32a2e117c9459045128647b49e3849a80ff00ec0c3895f002a00347188485126500ee00a85d700de00ec310914680bb188c863403b802a1a44344800d133e10d4242868e802b026497b930b007619644b1800d002a027c725899e802b4dac02e803b0366026497b930b12c6160c00a84c9001a036a03cc4f30a524ac202ec03b002a130c264806f030e4dac02e86c100f24fb401d8015013206cc26492f7261619644b1806f030e06dca4681ff24962fc4063861080f300ec04c92f726161964980800d0b2e267a02ec015013200ec0d983e909924bdc98583a100ba250c892864d006a1a7c040893280bb00ec00a809909864bdc985865912c601bc00687170736267a01dc01507d2) (ReplayFast.packedGroup 6 0x24a41919657231645bc25884b50ea61d2c3a8867914421dcc84e87b703060e843bf857f21de28748ac91fd11ba457428090272185060e309873d23a504d62f985f92236220407b400d8bf6041c0068a1700aa25843248a11062a191c5108269096a462ca2d8928801b19242fd810700aa003420e8a2e801b17ec08381350e6e1d2c489875722ce0b34442800d071d04d62fd81070c8e1924334863b0bf6015408d8913083a060c10a8281120e0bec14781351e8210c449494390b7d04d602a85fb0c9219a4489841d03061a4c1b289e90269060e21080550bf64f0c32386490c761acc20e8423120e0b3420582fb06ba09b43a987930306152c49341838bf2425c2fd8055130625a4ae581828847241c17d840b11fa09b482b8924883b0c4c18f896e88171cc4910898487cb0e6c264894883270f0c2f440078326001a090c1212c990dae1668810809b0664026403386ca00ca181c4eb060509f6275827c832b006c0ca40aba40602aa193c40b009d097612e885083ef00740fb430b852e2f32182c36516cd0136026859682bf056c0af430389ee27d2177c6270a9d09f6278827c8597053c1fa83e70b3a107a155c89d12da0a7c84a410d95120432154c2df002906161a682a905560612156c19122e6406a004c479001211f212bc43103fd09562cd938884530a1c0a7800b06fe304a0f8c61326a103e66ff841d1b65030e8648511060a354a05fc5a302210226027914f0096155404440b78192357a045d213133d013e027808b04ae012c472408b80960792027c8cf0097012c027940d01160c9a027c0c3219202dc5f9822906ca18941b58363009e148c2cd80bf0e7600d45d3918109a2540400382ca817f013c2cd82290a4602dc1b5836306ca468c5f990c929ea03e405f8107088e127c24140f997e602dc16e91a3009e166c2ca82290a460dac1b190c903e20bd41f280f92b4e0ff207cc04f0b360ab205fc04f0b360b2a027c0b704520dac1b1862506ca0b7435e91a317e643242ba904104aa0bbc90a80bf0cfa14a4027890903e21cec25080f885df02dc16e822904aa0b2e8648c13055b012c0a742558dd2149c90a8bf6845302dc16e86bd2192267c37485a9184a041a0d8c3bb199102de02582c9036202dc35e9093031635345e989be836f0f9c33e814e836302dc097d0c9133d031e1438094816f02dc06186bd025d030e02582c8816f012c3f0404f86060ab4a3d404b816e08a402785b3018e012c061857521924774a6e80170362127446341b18452012c02780c30b661894a6e801710da14bc38e8421250e0b8c3be84a48187031c35d94e91191013e35d85b9214e534435d85b90b1652e4463804b8d76030c72181b7002649c4114802f0186390ca2686bb036e16e42c58087009e012c12a89cd0596022c4419213219206c2165c01b0032004c1568117047255249d141b19f4a06c414b861c84ab1aec06185b90b165344721825524b642bc6438530818702dc06182290b66022c05b83650aea14bc86491dd29ba005c1719327093a0b2a130c2390b6a46d212ad4d11c860bba114c6bb004218e4823830b011615dc12a8261084608a2185c6bb208e0c2c010442786fa46720fec42d03f90d3e1a793c0883b226c0724247848e4982204d315131d02260a786d280ff01fc04440af80fe02ba1ebc07f0d45096e03f825a87ab01fc4bf43cd80fe18aa060c07f01810f2e03f83d4874b01fc3e2439b80fe20c2065c07f0195043603f810c872f01fc2db438f80fe1a0a1c6c07f0cdd0e2e03f8700870301fc2b1437b80fe1d820bbc07f02ed0de603f927886c301fc5f0435b80fe38321a9c07f10650d4603f93e4869701fcaf4433180fe21d2196c07f10f10ca603f8a60864f01fc87e432380fe1022187c07f24650c3603f8bdc861701fc42642ff80fe1be216cc07f130d0b4e03f8a1a859f01fc89342cb80fe2182164c07f1e390b0e03f94c4858301fc42c42bb80fe466a15cc07f27cd0ad603f899c854f01fc960428780fe224a0dcc07f03710a0603f882284f701fc414426980fe21ca131c07f10ed092603f881a848b01fc40f423d80fe219211ac07f105d08be03f886a845301fc42f421980fe20b2101c07f1121080603f883683ff01fc44341fd80fe222a0fdc07f102d07be03f881883d301fc43441e780fe20920f2c07f1055076e03f883483af01fc40a41cf80fe22820e2c07f10cd06fe03f882082c701fc41340f78d762a0a006cbb904b1000e66e8c9501ee04442d18501001a333c0018c4101be0fcc1f38cd919a6157c83087a70f5e40d4372840719ae534c10a911509fe2caa006c0f706fe4f02001c0df19ba003400180f7022208cc64a8c830b46037c1fa8ccf2b3e47ca07bc1bf01ee03140e281cf19be058c93d8270839f037c00681c5037e03dc1078cbb192a23dc1488cab01e600d4062851126b61d04146860901ae22320e2c1bf01ee083c65d8215038a2b1c66f41c581ee070406281bf01be058c288935b0c9e2c3c13894d5113e0fd42f59115116506fe07b8871192a082c06280df001a10e490a92c0829f003421c40f781be42ec864801301ee10cc81b827081ef432428885510a4e09c206fc0bd01ee037c66a81bf1976053c10580c5038a21c49a58900838b0a949b2414f8a2207147a58b431546053a0e2c8cd0fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b7c7da8e471bd63a343308b16805703140fa859f01be00ac7dc8d731f520dcc031820919ce513476f8e470046032454981bb00825424a8186dd0dbe1b9c26d8b751d1a1c1c36187250f62074c0ea823101ce09ac2bc823b0546044432b837b20062d4c15c402b81be167c062937b186600ac5a8813283630314933949101ed04ce1de8cf681bf037c0a08133018a16ec1f4937b0362167c062802b046204441de82851a1106c62cf80c519ce35cc7da80c924fe061e118811081bf0504099859f018a07d410481871c8e339c06f8d72830f4dec01591f3077a32320a0c0c5280904ce062813081bf4f6474640c187623422030c071018100ce665800f80c2330c0078cbd030e06c40f5800f197a01846618141198200cc662821b026500ce030800f197a01ec0e68ccd006633241068c6d19860fcc06f41cd828233040d881eb00520184661800f197a141c769800307e6331cabe81592c821b220d8c00f197a01846618203001e32f40308cc307e6331c0d08c3f0abe06c466681cd1952574c2368cc510921f520e6c00f197a145c0308cc307e6331c2af81a1187e527c6628b93080d06c6007927b1979061e1fa8c3e82830184661800f07ce32f2099c3f3198d02160ac8029164d01862a0800f197a061c0078cbd00c20fe461f808503d600a4665803319921684280842113e65422042c00f197a02140e88002810b003c65e8061006633241fc8c3f0402332a030c00f197a59b403081eb001e32f46658ccd0a0e108461f802907da330464989f30b4e5422030c00f07f232f2007cccb120630fc015800f199a018481a87590f2901861bf8903187e00cc1368132801f240c61f802b001e331c3ca875d0f561d7c3d087d509ca2c02007c085034206c4660855f028202141bf8c3f00c2003c86a8ccd0eba1eac3d1826883630ed41f48cc2801f11d400781328283050466189030362333461f808521aa1d741f487ab1982157c3d181cc82830dfc48181b1199a30fc0428469084243540a0875f19521e842e381cd8232000a0d8c11f010904ce0198132810b0dfc0d88061010a09a20d8c37f0361021604281eb197a142461f90d502ae1d8c3ae881319261b9c3d58063165e07346608cc315be0982042c2d104f23334019808484f309e400181b10462018213cc1eb197a09e461f81b1997a07ac0d8813300660a220d8c1eb197a06c4144cccd20a61d7c3ae87a10f560abc11b8002836332f42f881b1046e331c6498003039a0a163309058836300cc6648cbd07ee0edc661413385a202166648c93010e0844142406180c2333465e8033036101861448c81197a30fc57f80610ac200ac28490d5266e432c0428b370eb21d740999033063a49cc12f80a7085e1bea144cc3f190201842b08cbd20a64cdc59b875920664d0c939426da6f24dfc3c1948d18363302007cc3f197a00ac64981cd001e47cc64041cd8b3e168c664820b00960732007cc3f197a00ac66290d516a224a43ae8cc10f56003c666905d04d308c4001400f8066003c2dd826187d2331a007cc3f197a00ac0198cc9001e05740018231192632042d191f2801f32f461f90d50eba1eac3ac87770962100c2008501010a01dc64985a31672204c494800f0866111206fc515187e331c29b811f0ba607ac0ac80df010a1004885853326f1037e61f811f03d6056401485011926168c8ed8265198232041f3823101be27cc93f420d99862c541f98c3f041a07ac28e81bb0a02331c1f38cc104c2216c6664261998e0564014957d1da6139c1859641000633146548a791901083628e81bb07e6331c58a847708da333466284e704070f9c66042018a2e0fb4660806320c61ebc3728af90f4a07aa0ffc335295d076e00488f6835b10b40ed41a9801a1ad4992400980aa00240d482cd002e0c4400686b529d606b41be88b1124e243449484b5231506b60068b5b222212c448681ad085a0d1a004c1a900aa003435a85db098e3fcc25184270cea2e2c3218645176a0b8c0ff838507060834abd870d243629c4004897b08f907fe0068055095906b621386a08353003435a94e92c5e24920c1c2a9009504d60068c34802f005c006926524622d6a06ccca7053e314a00bc6b5001a2ebc932943f0c92190c93595470c8a57d443894dd01b21f8400b82610d3a410498840ad829e100a006c00d015a1ad41d085fb0c262492056c5f90be62f4400686b5026a12c433c83110bf6041c877911b057624a446e857f00aa195c9e192d70d5e060c056835f05124e7410087530e96140405391870dd6427406a8965048102b618884b522de2b5c3ec87530e9614043b9909d0352080c8e39027015906a68b787530dd62b5c1e383d2830717ec48641358bf6041c2f985f921de446c15d892911ba2f442bf813525ae457c1bc86ed12ce2d7c5de8a3c826b17ec2f985f9223624a487788dd17a204d408380550622060c10087fd0ffe25e44c081ad083a1ac4214812309b1060e18885fb020e17cc2fc90ef223624a446e8bd1026a015418f880b145e20340ff8a3d0852060a09ac00d0bf6041c2f985f900aa1ad44b08a17026a0c4418a8a1104d219e425881a884d31c141d08c03044a474a0d4c807100a09a45e890ef2236287c46e89290307048c8b841358bf6041c50b805512c206a4134800d0be617e435a8657026a) (ReplayFast.packedGroup 6 0x1a8206ed1d90412402a062c0010591030e000838e813300ac21085a11fea553c07c408ba7f2180c35c966480c7434c302405d83721342023c9d504c6097c513402b994a008601083bd1dc200ac1fa83c3001500ae6a38021077a3b8493d8f110a2e527c3d28f031e120f1c1e183b10b8a3c340728eed07ce1cfc77989c700c6125420283d10ed21dec21f4021800a042c0234013878a0392002cdb5194a0ef477083c301ca0fcc78483f507ce351c7798ebf162a086c781846b1e220a74002400180ba004c000802b011658fc95690c9004202642dd408b80024324015808b0041017601580010042004c1758a85297e58fca468327193100ae000802100264532010c0011e960004015802100ba013a010c0130002008486482a5134900860008021219208c4836804f280900ae000801305d20bac1e740218026000406180210b7610cc000802b018a45e484540c5800204ba015c001227a013c13a402180260004174802108423cbc2dd4021802600041748f2f00260004174871f220e008421990c9044e0b42009c6bb002600ac2dc40c1801a3792015c01300561454853402b80024324009804b0ad6071a009c0010096004c2d9855c802700ac009800100962692009c5450a7e030435d903729565234009801b0c260e84a5380c50d36118406e846b29ba18ca06ed4dd05a10316a55853f15ed030635d904881571a5c05a801728e9011602280c11f8502a6293864f0ded029605280d480b30fc4735402fa652013a015d0c900030004050846700020fd41fb802f02f60314a26823704660684015828b02664f02015c467000200bc0bd80c50056282455e9451046e46ec0ad866113290006000805926ce0cfc062963f24b60824836901705ce1f4482295b480c33b5c1df8c9a80b3000406280ab26ce58fc01590e302010006030800103623292000c12d021e037c030802b0002147402c82091a4d016601580590412050202cc02b0a3a1404233859f0412145c58a8c6b1c3e10cc1f981a701ba008c8ed8e23029a5722000c18700c2037c087812d000201640548023018a084c0158501289a119c2cf8517162a08e421983f3034e417c13287a7029a40cc87682ed06861afc1b1868f150611340a540a9805614040fa859f193641843d486c70a790166109802b0a02031492d944d0b3e02a41b880588153084c0158501018a496ca26859f1dca0dcc02cc2bd0b86082428b956b29fd000603080c51932061c0158501025a043c06f806108ce10840fa859f071206c464d8c7f041231ac11883f320c2000c65087a70cc249fc0ae870716b202a48ed8059000106c61e3802a830f0184116802a8283147428d412d88ce0f9c087c0610281037e1a0806108ce03148b58c98813310cc113406181be0314233899f030e0a2c4ae809900c20d0459881e10386223c096904f021e1e0c4a14061859a061c062828b0132037c233842100560b9c82781b100c212c40e68469123623dc1e383bb1f76316c14f9084839b061c495406181be061c062828b013206c4173904f025a267c2338401081a018449580c524b648b42418c5f29ea198c11c41b1818a0a2c173904f12ba42349ed4187818a037c4cf9267214e163c28a81b081ef08c4a8d40df818a119c01580df068210cca4680f705164e2c080c3c7006503de062854681bf031492d846701be499ca688433233a429c2c58b7329724d5449240df818a25742dc892b24b624cc5c08259051600aca26846707e60f9c1c283830b8224cc1e3820905ce57fc3f893bb29a641144a190d9072a09cc4e28335117203f43688c8b042e31da06ec0c501ee17d40629308813324544f781e680b316248c88acf048101161e383af19dd00ae0628101018a16ec02c8045005603141a0948d01364de46b5817b034208dc1fb80a10c3a044404c82991675026e1fa806480b300ac0628211291a03142dd8045005603144cf83e707e62c5492d8c99034e431414580dd0066342404d8059068619fc4c840dd8192079202cc02b018a044438f815d06b2090a022c02b018a0d0468783c3076200848b58fc6805703140158a4d0056031403280c5008a343c022805900c6037c01580c50b3e08246518d0918f20374688865b28e21a043d384952066340c15994d3191a318c1188ed30221037658a927b08d6318c10d8d0280b300ac06285bb07ce33da022c0df005603140fa859f0412145c2dd803907ce0ddc0e6804524f611ac02c8e4d1de2061c7e6405980b203740648f071b66086c78040dd8046230202cc02300b2010472e80dd1cb507362cf802b018a16ec1f382090046073402c80411c9a39846f78e62839b074c01580c50b760f9c10480df03a239340e68e5c83a7031401585bb07ce008c0fa8f0d12ee3f3a0e8c02b018a16ec1f3802301be167c0e88fcd1e0e24e47f341d1805603142dd83e703ea167c0e68ef1030f0324a81927f030e3a5a0e6c0c5005616ec28b803906ee069c2cf83e7289a008c06f81f5039a129c0e8893b23b50746011850713463f8c06480dc839b018c01194d3039a268c54980c922a9073601191db2a1203248b240df805603145e0402b818a51342cf802b08ce00bc1f583f7014205ec10481a1046608dc836811101be04cc1458a2d1de2328c2af8027116904ce115830900d6120c44c40df9f72)) (q (ReplayFast.packedGroup 6 0x8dc018823300363cc407380630cae012401581a1004e031c263801700aa00b476e8e6902b6048407283eb1dae23dc14c82931d663a94a6e80ff1dbe3b6c28092ca824300040d6835306260d2a016c001005a04cc2b0855f1cde39ac0ad8f1907d603940d6831306a5031e7338ec30ac20502045d0e32c06022a024c2370026005c0318031011e512426391cf0092031c3fd846b0279031e009823700c6131c98a823328920124063824d03420fbc0908a330a4e304a090c4c7289217dc28a801700aa425c27e93f707b6138c000817700020a1c84a896d02b653c2063c03124e217dc28a820b018e0fbc608853309fa0f6ca4640c7800217dc044841b0a66031a024c001002608dc03184c7262a00c4a2492710bee145400b805504660fac044804903c6078410481dd1e620484a4c825b056a05dc87182c106320bda024c4c7262a005c126804902bb00049d440dd8002053a044d0972579012626394490a2a005c0e586b929ba3714000806f029d004e1198031046e004c0ae808f014201240448001038603740ca83d50456007c0ee87f68113000402480a102ba004c11b830f27f201ae0008350809305c4087815d00d6004c0e18233046e05ec00180491ee6061c7be4049846e004c11981c300d60574087817102f6000c0c68049074e3de49948089054906360d082150006009410581f507d6061c71d818d1cfa38e47b690551ed5063674085090f2a22d43ad8759074e097c8198f770e5239fa0c3c0010a4e4ca45be82a682f7044410880032646168c28083bf009239f41f5905f1eda1e9c0339033206a49a48f583b3047610141808f6a82e305740358013046600c411b94dd041205ec001811102e20efc73e82171c7105ee00082370062004c0e1815d014208241ea93f911ee25d400982db046e4fe401894dd00d6070c031823303424724ae39075181a0aaa0b8c3bf02e1011e00080468133000415a8099065905760358031046e02840ae83f707e24ccca05800101ca5374143897305fe10c4b03415d80d608dc99980a1011e01ac00981c300c608cc0188237034205741f5938701ca4fe4194415d890611ec2e993db27f208ac8f2815d0f36118c00d8aa682bb000461381f1003e0e441cd406b80d60fd4097c0e5021f00041e5408380020e6a035c0010026070c0318233006208dc0d0808308d6043c8a78287029e01ac2fa96130fbe3c4c10581dd26560252035c0dd038601ac0c695eb0412076487185dd1e81043e041806308d6004c018823701f64fe419390c7227e173c08794dd025e09fc00083ef03320fd43879455018d04be00982370106018c07d93f904de431a087c367112903ee00082a68113000407d40838002020c0098237011203ee9fc82a681330c6c12d408987f2018c0d0847d1266112c224844700020fe400981c3006208dc0d080a107de0fd4867828711ee03f47eb8dfb053e3e1a041c0130386018c1198031046e06848a781950106537410595eb0fbe0e7c3c3824d049613cc34581991c96593c5798932810708dc119801301ba453c0e180630062068404495eb04121a341fc800107ea0b4c50f8082811300040098233032a08dc06e81c300620fd404780a1003e4ca407d83ab07aa08ac0ee87dc80274324009823300b300040444013800219040878013034208dcad393ab0166021c466809901ca432403183f70905004e8648641002600ac11981a100b2010c32e80279b3a15846d58133004e314a02cc641021e004c0158063046608dc09780591cea3b8c01691f30f2a1d6481a83f707e2039477a842523d504ce284813280b3000411b823300c619040878013025e00ac32e80591cd215841fb83f10f46039476b87a710962baa0a5c087135d01660158641021e004c32e82370466018c09788090ac2157c02c412f805604bc27285611cd239d4737802d0d9504be0d0848102d600ac0978ee3028314240168133a0b61e52097c02b0a0e202476e815b0af61ec43a38b3f0655004e11b80132b4e0442009c2370a6e000c8dd83f50025043e32082370342043c096d425068a25c436c410f8c8208dc11983972c51022e0458eba81f30f6c1cd408b9d6207ac7508eb301d23c62034c00107260e6a031c00100c603e428a8233006208dc0d0808b002e18142e985d5021e2c145d18068821f0004a4c838e811703e40189271000203e411b80630c064fe41c74069864e0aec35c80b480c708cc03180690142000403d83eb01ca4b5c8a783d909ba04b2034c063021e03e41198031046e01541f8808a80c72c54087802b01f208cc11b81a1025e02841fb806900c615a2034c3a300d2198426e898b23ca056ca138a3680d33b7473780691dde36c401691530f29022e099808b24e104ce0318017131104be0008b15046601ec07292d7229e0fec258812d80020d82087cb15000200ac11b82331cce15840d082151d861424016879501421d643ae90350f5615ec32b810f1d9a13742498b2d1d8e0fac1ec92d701c9043e26783f109262cb47634063802e1454031410b8a4e269207cc0a1046e037c07c810b02d624b2085c2370466037c07c8031034201ec1fb83f1000224a401580e50b4a12c426792d723ca042c4b980011252537404c82ce8217000496b840505b224a412b8897161a3b1c3e68e6681f3005c49540df8002) (q (ReplayFast.packedGroup 6 0x6de00081b6835700040d5407f800201fa057c001015d06f600083d4837700041e641b18002105a0d6c0011251069e00088cc833300041d24197800207f2065c00101950436000810c832b0004abd418f80021f820c6c001285d061e000874082fb0004198417b800210520bbc001065905d60008ed482e70004a7b41718002063a0afc00113ed0556000873882a70004182415180022a220a7c001163d05260008900828b00049b4414180020ad209ec001277104ce000935a82430004143411d80021b02084c00104f50416000890a81f3000447140ed800224f2075c00111e9039e000893081bf000445b40ad8002280a04dc001039d025e00081c4810b00044ac4071800224da033c001100501060008800807f000448c403d800224fa00cc0011409001e0d08019000e0d9408d8477133d006600c9149023e00d400382f90236295c08b847501de00fc01e913f05c206e436a83990826100a01fd3351e26431a01ec007023600d452b811701de00640489507218d006600c803f08ea11dc01e403f800e295c00c8475001a047c28a8035000e0e64827803f212e4fa4173403f974e121a00cc11b000f001c04b92af000200fc8a48515000e0454582846f08ea11dc04b80410c52188c2fa82df0f9613f400c8dc7072602b200cc001003201dc03882390d2a1e140564041800211d423b8055218e4054990914b00320bd478f84150d821cba01fc00708ee052201ed11f255d001e02a860317e600fc0b480550c06037c311862917e20d9401a9475007a0d2434b8007193100fe06f80550c06188c314862f17e24aac04b8365006a14541d180ab007a04740be823903ee0c5c9e78592807b00d408f8a6e802301046a18d3f01ce040c015808515c205440aa815b092a2ac401280eb06ea08c469781bd00ce2cb43b687690e3600443bd90c1007a00fc50685910b95021624a802501d6042422086ee8083039c01280eb020600ac020821b02b203b407c800d02121bc437080851cd6026c11881791d8e19844c540ed82b23bd4283865b1556590476382311cd5010677780e7004a03ac02083c71e0d0106000843b00561f8471181bb00820ec40718ee9080a03b207cc0e7043603e439f83b11dc903e61e38ef081cf32840738c3c813711c423b803907fe11ac9388307013608b41e38ca101cf086c64d409b87ce026c06ccf071b663c0410d8ef0818f4984aeb408fa28a022c281802b2c820f1c63f408b805a00ac4d18f0f1a8a328c011808b1b66023c78381592c8239c411881790cf6057c088408f994600b46a2808f07e6266a047c02d1a8a008c01589a3011d022e651802d1a8a008c01589a301160fcc4cd808f87da05d4778408b9e1e534c7808f07005600b46a289a3011e3bc41f384d701c901260458101162a012431a83c7194e2b1c6294093994e196c650408b9946022c1fa80928117328c04583f30125022e78786351a8a022c778802b134605fc783808f1e0224ac4a0846d00aa21f2045c3e713360792024c1a108a6012423b802b134611cc236808b02fe3c1c6518f01011e3bc41f3809387860392047c5c50abe101c3b487a10bcd022e024802b08e611b41e38ca10116327a024c4770091022e23b89a30cb617142f387c30f561f043638aa1011629940438153207e03941f383c71935022e23b89a30cb617142f387bf0eee0f0407283e7087e125473582311d8e0dac75a408980560c4401093ab0a0e197414f8d15011236cc03080d9011645141e280e5011e15ec3d783e70dca5572047c55f07ce36b2045c02115c2036414f80891b660f1407283f300c102261078069a1920182031c001081a053a030c02100c201a4031894681030004208814e80d300040308063275608c41888511281e269429382a52652154493591c500d24e0c30c892911ba243414086a704ba18c2034cbb5010215bc206908a80c70004288820f02161542030c00100422af4a05829d053e50648dd802b2c8e08dca9a94b100c608c40598069192e39a476f8e1b008206f404486dd0f4e2a1ca28839b080a0fa4015950d00c2041407140898a3a1c1c0cb8bdf01263b6a034d4b106de414c3ac87630dce01a46518e251ce201045938105152901a6829875906de00ac1df946718d606f4b2c85610a3a1792031c021157a0a5cab289e7270900866538021077a3b8a010c0430092329c0128039219253740fa820b005a4eac7608e291a9208c414780411cea1b6401083e701ca3b2c0a240218a1e329c0108e750ac238a402081bb1a9200947578ef520ea0dcc78280eb02e62bbc68683f31d95012665383c71e1d00c60008554805b004c11b803100c6006c26392710cf5009e8a78082803700040e18049046e004c00b80630466512426385f7262a006c1f783f50106110c20c846b011257f4037401b802608dc03184c7239e51242fb808f009200ac00b82330062068400d801f004e00b4a6e8068805b08dc01880130092018c26394490bee023c00f8027239e070c015801704660684016806998320d54141808a805b000426391cf262a51242fb8209005a022407c8e2e805b01a429a40278386072c35c94dd041237140348408803708dc11980630026195c024802b0342009c06384c7262a005c018801b1e6200b40e586b905b61a9447b82931d4a0ef4648402d8026) (ReplayFast.packedGroup 6 0x14dc40780fb02d6028c01e40c5819657da051c02911be0d6c92f87bd122a24d43aa832122d902764a081cb020a154a03ec3c7187101ee09c800280b7016c01440718d720cf40e7405780c2008a00ec01d034e06b4014805b085a039c06281a7007e015401e802301460b541718347240212cc038401d805200fc02b801d01a20b341338431068e12c404e860d00f60b8c827921b01aa05e4236807c81ab0b8c90d82eb066a532c03d817e813b00fc1668347013a01542ac40d1807e4eb42188267004602740518559068e03448c540a380464eb401f80330146034616a897c8147000c0198335111e269a00ec03f1192007401182d500b600ca00ec05700aa24d4218803f04ce0b341a384b10142008c190801d0006511c2ac813f026a08041bf81c50015007602b803f1266015449a826708620b3417188c928021d443db814101420d1c25984b1003a044c08a816902ca06640d19019125e0f84100401d866a0b8c30a80a1007e01540a6805b04ce10c4166834709621acc30692510146204c0cf80dd2192120c20085f50c520f6c09a8b29003a074432a4057924a0e2c02b84b1110a00cc17180a124362c5403ec0eb0805015e218803f04ce22141a3403f921a00a40d78143028a246c02588c5029612c401f838109b21e4480f81af00b641ec488403f82961324258812b005206bc0a181451236012c46284050212016c26c878b0f221e0480f87b700ae03540688181123a245c01f87ed0fde22bc4659177028214ec9ac807d0fea15c40718c06829704ac01481431236012c462805b115a3282095c91b09762454309923b240209dc2e081fd05c604ac1ec903721bd050e01480091235050629c85730b5504d6a9084bb0399038e2c080e30d9e10f438141098856065a075c94901b9034e14e844e817f1a3401140a781ba304204dc42b085a026a04fc121001500a604f81d7014e06fc011831f03ca00a4087908522be0f5c0c180fa814f00a40538280805300a40b1809f096a075a053c0a70052058c04f81090d5e468c0f7832f03ae043c3f987910f6e050c07581fa814f091404f81d7014e086408780e8814f027c0eb8109067a131c011944906323e540e58ecd06ca02fa014c10f0212029c10c802903de027c0eb91a50f221edc069814303f5034e04f81d7014e086401480d301d2091419780eba7f20792074d32d0045034e04f81d7037e03ec1b4402980520864053c64703520792014c10f013e075c0538369005206fa053c09f03ae00a40df80c501a60672014c09f03ae46943c690990f161cdc25c830d0476468c12284af0c7e412c27d924f24e61c64996802901d21bd204ec13f097e02748d8409f813e06fc02a82190502029c08780230642457c07581e4814f0a04011809f037e043c02a82190642079406280fb014e4214075c4b303ce02c40b140a785520f5a04fcbf303c9008e124802302c2076a011c0eb02c223b4011949711f1008e04f8161028206bc075817d026a00ac0da81ff014e008c33088f8814f029c0758585013e05840a088ed035e05f48b6939d213e1aa429b81c9029504d609a81b503ff03ac0b088ed03fe500209ac8ab04060c4409a4203813e05840a088ed035e03ac8b681b503ff1aa447c4135813e234c04f8161028206bc075817d004605842ee84b1026a027c0b0814102fa4a040509361022a0b3499094ad040607fc8f283c907c218245bc8213286e077c5e38922826b027c0b0814111da06bc07586af02fa237409a8a25292e1aa44b0863128020c4418b80230962517ca2395d303fd04d647b816111da03ac00b83390622258409a918a82c308340b088f8839f131ca2485ff1b8905860b081af01d61abc0be81b5039e085c8d291a1117d085e07581b502c206bc35789bb1289073e5f988f6836b027c4694161813e234c47b82e117e6195c07586af02fa05843c989ab2171058612f85850e421eec28f91f10b5d029610280a4813f06d40b084b1013e23dc0fb89aa813f2fcc8c48c2d0676027c34592192b4a511a0dac0eb11da23dc0da9497001223e20dac8f7001206d49408160836b22ac47b88ef016223c209ac0eb292e12d451281351441058607581b502c2041c47b86bd0c2a0db416e818b039d08360fb88f682c303ac0b081b591da462c18888f7002e0c440c2821d0bb905860da816111f207dc17481ca82c306d492088ab234603ac11d817d11d642e43c687b321321e2c39b81af0d5e05848e084fb2096493c03e80e924e61bd438c41b591ee041c170924303161af49e294e911e1034e166801507ad02961068184813f02840da833b288e00d4a304023a92a1e2c84e858522ae2a6435780d312ce4684861851f00461e7417882f3013e0b5c1c38bde80af015c052420d838209ca101c4c3027e05e4100c4a929a610020fec44704ee064425441f7867a005a0f8c20f006106160168238813f1614053825f069a061404f408d811a01aa0f1d393156a0d0a0eccbc50e8904160ae801521c5037e07580df007a4cb40824047808e097c1c682c303ae08649ae8244808f011c46b88e7265a22a2023c04713a213e44a841d5865e05720e9c23b00d507462079050839f18cc31b85f50bfa1414a9b41cd880207161ec80dc82ff03940578a650389022e0bf808a8003000411441c780020b2a0e2c00107c9)))) (q (q (ReplayFast.packedGroup 6 0x13049b0402780be0354a4e8c98800700640e081c3002e061402f861503be009c052822b000604441d980d51d89009e8ff87d705ca223a00fc0190382005c02f801f0c2a077c9e0899f280a18dc3eb89c50131007e06a949d280d00661188237003e03c41eb8149085e041c00c802700eb04fc28c401f80be007c31a86fd10aa035464c401f803e0cd4118805f011a223c3e7401f846e08c402f8075162a0ee41a1801f01aa32bc64c401f838218540ef8205156a007c8b980dd024204e203ac1b90382070c11b823100be023403a90830685023606a8fee80eb185410281e103be007c55a8c3702660afc03a885d02a23042036c08d00d905569c9879903c5017e10880428033017c00c40478476011a0a5c23b03a905160ec8018804f009c00c409984760262027c23b009d050e123801882830aa400c413f836e006200ac015003102be0578018827308ec0dd413583620062099c23b0ee904c6146801882570cfc00c412985ea0062091c23b13c9045e11d818c822b177c00c4113abe60062084c23b02f5041e9948018820b08ec0bb40fbabc6006207cd345003103ce612801881e32a3400c40efa8ca0062074c787003102ee05d801881cf485400c40e384760c9a06ac23b01f5034611d815c819f453c00c40cb8fbe0062062c251003102e60ee80188163088400c40ad843e0062053c24f003100fe0d9803e806f4a649559277006e534cabf84e92a020e7201ec029007a155c48e40a3933e03ac519405b80b60072050c193012a0ea41e08cf0813f16148fe408b800a022a042c3e7022603740d580850172014204bc3b11ea5021601b837f0196031404f407fa7823eec32e813080d705541d64067a5e2475c802405fa29e4ca40534043810e0072020d1a30031007600e81a7005210c43f587e9119e07dc4688041114e469407488c323460cbc0918018808300745f988ce803b233c01f8029034e00244689497003a229a00cc04111b201ac4728019117a4fe446c804191ca03e4033804100460c848c580288083019c46e84b30962017c02a8041066a008c03f8043047901fe03383210966017c02a804101f22fa447094ad11b5019e02f805511cd017e02f806700fe021425984b512b5021602f808512ae23742d68954810b017c033807f010a03e4a4b8a0111ba16b44fe4085845e12e411a407f805203e402f806706ae04a48c54067801a0b1a02fc0f908561ac41ab88d70082005c35a800d00120c4411a802311ba12f411e816f0fe612d43c590850e6e0a3c83e4043a4ae02840bc846d0269010647388d70086017c04b804100ce01fa02fc08511ae028c056805f12a502b6a4b88a88147235c11a842b01d1010e01480f911ba239400c88bd0862237c0d7808511ae02c4011831b0146010c8c584b311c1028e16f888e810b235c04288e711ca03e40148bf300be22a2042c1f711c901fe042842d0b0d010e4ec89dd13d61154a66401983ea006402d88bc80330064021806b867a0cbc19d80f90052239c45488d700bf10c407440438086013c454805f00324bec472405f8006017c629815702b603e451c802880bf008c94e80072be1010e00c8bf311c9006601f804f0086025c21680ad001200641b4801d0109010e46e803f117a010c16a80228087013c01f8043117a41fc3a78711040d010e01f88bd009e10ac00e823506d208bc01182d509ea07a425a85db047900e68e286bd0bc253a427b856f07be4a7c1f48479020d00b60028060804b08ec94a4005831e017c2878b150072537400285e308e211ac01680252c5e189c31085f5004643245da83070f0e1f2c13e823907fe3abc1888421008648fc616832f034a054c03580df00fe011c147802901fa32cc0648d4e80ff00a407e8d1f051e3aa2035c0fd2a2a00a2021c039162a0014235802d004a432418386270c4217d45da87cb0086143c0c794dd08e23abc3c3805f11fe07ac07d80111d71010eadd8a6c804b001401c873f0bd624ca002cb15005a017c002823126c2512401c94dd017e063c28780232756009443881bd0006085401480c917d636ea012c73f19e624ca002c05f0072537458a818f0a1e01fc2328005005a579c0119077004a1cfc035802100da00a414e8db718a60f9c06740258046579c2a1962f24d64714012806d01a6010c07d8291185a17846e0856f07be03f2012d075241a46f41f185b0800b017c01c94dd006607ac0148025162a01fc232818f0a1e00b44f983e703da3abc00280c9004641d414b8d4a800b07ac0028ebb1a7239944fd8b190f1102464f9802880ff143c03f873f03f101fe02f8b1508fa0fb45bb803929ba063c287926b238a15bc03f824d0bc206ea03cc525108a01e2036c9470041017e287805f041605ca02fd1dd0122143c02f87330266149401b8001018a03bc9de405f812249ec8e280230a1e1e94ac7926b293e567401b8001242a0314079811301e2126402f83e7083e062c8669243272601b202fc30300bd0246287949f0e7e271c90a927b0146550c293959d0122065401b8023022e2fcc8ee926b09322ed41ed856f046201b607d806c81474774293959d0e7e024401b850f293e271ca7087a503424a740688239178e028c112921c81a30684118816522e60142051d27b0a1e1cfc12986a723a6008c5f981a10f4a563ca4f89c7242a) (ReplayFast.packedGroup 6 0x11c40088019004a02841f380290bee4c5409f80dd01a2107ca4c818b01c1009600d8017162a0064008801508d611c40e081c3005217dc01283ff009a031c01c4025830a000c2b68077019a02ec012833301a100e600a8017000a2c54014801108d6000c02680dd002603440378070806f001403d4029802a005c0028b150046006400d9361002211c403d8029064a01f470c86ab043100b642a91ff015a033200cc0150006005c58a846b0462006c00c81c1000a0284013c3e724ba24ca00cc0170006005401d823100220014083816701c6006419e80d48023005c58a801508d611c400d80050021005e00a801b0006009c1b28a33133e005c05180dd098e19b420880b4802f00540138365002e4f0401181c30006180c17e84c900520c944a04029800622e2013c0170046000c01382a51c620adc14c8270804f005c00a801b00060844519899f23fe4c3c3c18401004e19b461780b4804f000c9ed872f06ce047200bc0150386006c001823100d621ec00b899f020e038c0b380a30ce600660ba872e802f000c00a806b2809005601181c10386006c0018015030a005c1078027162a4d84a248019014202f40148225044624cc0668449090e442c06d4029800625d200cc023004e005458a944900364d8400b8209041e00640e081c300060fcc5bb807b037a0b6c83a896b00fa22e2013c017041e006400a802300060d3c6fc82ab0042035416d907516ee24aa010c2090382070c095812901d202ec82280cc802f00640118015030a006c05f8017000a2c540108b7701221c9c05e40218382070c82282e520e9005e0018017054a38c43938270802f000c03f8fbb2782027400b4019802a008c00d80892756083c03d4015800608c400c8015041e009c01080a0804f005410480190462000c0e981348043074c0834015803208c40e08003002a001458a82110042028402991ff291a32bc083861f1702038c8734021802a2c540028211003208c4011800307ce2ddc03681c10386000c83a8115208a03fc0ef80e31286048a00ac019002a007e11880030422267c8ff8caf020e052c447401980460064107801b00ae04bc1f9808b162a2ddc01580210006007c2298297004e411419b8335078e328404981591329009e1e38c90803f0f1c6294019805a01240304017853e07aa00ac20b0006061c0e182310196008c00281d300c1004e07394030189000e009800300960054002817102be143408584fc802b000c02582748027000c0258013002a477413a4015802600d400190bb0c69004e0118003009601a2006c41300b9000e001820f00060b840068c990142267c06a813e801b000c0068007214e00d417082cd002600dc239846d0182006c104801501aa039c05d8127026100562368473006a04bc057804d00ba00540c2816b042600f200ac473006a08c48c080848027000c006800705c2070ca0287db0036004c00b807f020a0062009c00305c208c400a8106801b000c107800305c20b7c00680131932070c0e08b1504123fcc00f80271146035407940278142326406a8134803f2c5464c80a12a8e429c5bb9075003e06f40aa807a803f0fcc0e34013801a000c170801b0386070458a82091fe6004c37e8471002200240134011825e0f9c00883c701b20192008cc530022327a009c00d162a000c7f982090382070c00d802305c20b7c009801f004f4d840de807a803f000c17082df0046003400d800900272c547f9802b025e008409b83f320ea588469b812d0cb608c4047814d01ee03f2006c99f0006008c17082df280a28cc00d81c3038208240098629001a00249e081bd02f2132404080aa802b0354a024013a80a030c23f9075069e002611880d5020d000e001801b0066002400283bd1aae3acc06480288013000c019801b078e00a405b8ebc8007000c92193f9031600241188145014e063c6a6400980064fe41978311248606940fb9211004608c40e181c1001200142a1820b27be043c00985e30c42005408190e114ae046c52792851702051cb1b804701bd0056001802327f20cbc004820b242208c40e193df0026054c002801510760a3c15b40158006008c90893f90462070c004820b27be08dc009810f0a86001400a83fd02120bba00ac0050a6e4fe411b832f248606940fb921101d612c406f801504be00a200ac5851531004e0878005065e1af4a748253238a49ac352856f0026295c01c963a8027034c00282b7151636fa004c1c300064fe4118805f17a65274087860f133e02541f388528007000c0028009002e0054009820b0033039c0c280ad016202bc06e95230185005600481850426000c29b801501aa0f5c0a4810f0b92027a00ac1c1041606142a486152326053c91b934b0336306403981891072054c00c86328013000c2a48005003e08c411b820b0382005408980cf07ae00241a1812901d20374a19401f8622000c29b835b046208dc10581c1003e03541eb8149021e020c0048585273a2a6448a890d115a0ab413b401f8a9218540a792370b624d2c8de8c1903220624092883900321f2c2a683dd022d0066002868b021a58ea001c0190382070c00b8013030a017c0018141017202c40a180ad01f60f5c0a4810f003e2c54a5c823f00ea012200fc05f133e47fc80d845714d9000e00c80170026007c58a80270006)) (q (ReplayFast.packedGroup 5 0xc15880ec800f0004864800300625012002c003000200c400381852192001401a899f280a013c0568009010e15f407a96548013000400e40058002001486480070046000c018834f0166010a003c003000200c48648231133e00bca024005800600040188019009e008c864801f002e267a000c009000600341508529027a02a40058011000e072c0028001134a0344073400d801200448ee8009000a002c00880350006003401182a504e238c4a2491e90f59003600581cb00060024332864f030e0014008833725de070c15282c50b190026008800d24f6267c0048185002200340038211006a47fca4680530a66019c82b825503e603d40e18024801b002c004867b001a267c1f980a0801b002c02a80110036070c3d2801302350026008800b0012267ca698055006a000c00d81c3046202843d283e7008a308492e898c80130034005833d0011004e5198063185d003664c800b01060cf402a8011006a0034097400b80060054011800b000a0a940f883ad002638c43d682708027000c0e1800b09c607c40c38015030a004401a807905ca1822005c015030a070c00880350006002c93d8007023e4054108802d133d002e00a81c3002200ec3d2803700161164022865f0065002e01382090022005400d80230076534c0e187a5005600dc1bf80210026002c01c83c307820a5465a40138036008c0088015006e070c3d294d3162a000c1f3804d0026038c06880dd126642044078f1f27f622e44a18a3a8043008400a8011006a000c01480d0805706141098c99025e00ac0b5808b071210841f3804d0a02004c1e38fed187a2d6464d403b802a01fc019c003128100a606b8d24804f0054011818503860044108801f29a600dc0128459053600cc0808096804b00d442a80b10059007e9e08fbb05362a0200cc049280900560088035002a006400d8231031e009200cc011006a070c118801f01f2006400181d2804b000c4cf80a129a6009a00fc0110006001c03582108033005400c80051349006664c80158022000c00c8015004a070c3ed8231054a007c08394d310a90096008800300360a9401480a306fe009404d800a80730f0c1e08d10804b00440018019002a006c1528231020e00a405194d3162a08441f3804d004a04ec02840258006004401a80248053000c15282110462041c0e18019002a004401a816d02321e94519804d004b26a406840198022000c003806b0c0608442378855002f08c408340158022000c0158231054a268c00a940529a6022c1e080e507ce0f1c63f8093193e326c9658ca0802b000c15281c300221e94a0240118006005400b8005162a) (q (ReplayFast.packedGroup 1 0x13c0118005000600c400e805b010e45248648c63001601040778cb50526044411880588017008c0048003000200c402d8d0f05d600fc00740098002) (ReplayFast.packedGroup 0 0x48001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34417 : (runProg 6 (evenMask 217) (s34417,get4 s34417 0) p34417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h48 h68 h76 h82 h86 h88 h90 h100 h102 h112 h118
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u48 (R u44 (R u36 Z2247 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2253 36) 44) 48)
  have u60 := (R u48 (R u44 (R u36 Z2259 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2260 36) 44) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4357,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z987,Z5502,Z987,Z987⟩,⟨(R (R u102 Z1975 102) u118 118),Z6574,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z3013 u90 90),Z7157,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4846,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,(R Z5988 u68 68),Z1280,Z1280⟩,⟨Z2187,(R Z6781 u68 68),Z2187,Z2187⟩,⟨(R u63 Z3237 63),Z7436,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z455,(R (R Z4988 u12 12) u76 76),Z455,Z455⟩,⟨Z1479,Z6144,Z1479,Z1479⟩,⟨(R u49 Z2542 49),(R Z6868 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z7554 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R Z5165 u42 42),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6374 u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2811 63),Z7018,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3733,Z7709,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4740 u12 12) u76 76),Z35,Z35⟩,⟨(R u86 Z1053 86),(R (R Z5567 u42 42) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2030,(R Z6646 u118 118),Z2030,Z2030⟩,⟨Z3099,(R Z7313 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4901 u60 60),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1309 u18 18),(R Z6026 u68 68),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2329,(R (R Z6802 u68 68) u88 88),Z2329,Z2329⟩,⟨(R u127 Z3261 127),(R Z7489 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5030 u12 12) u43 43) u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1513,Z6254,Z1513,Z1513⟩,⟨(R u49 Z2610 49),Z6898,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3542,Z7588,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z755 79),Z5219,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1819 36),Z6412,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2871,(R Z7080 u118 118),Z2871,Z2871⟩,⟨Z3774,Z7738,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4767,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,(R (R Z5736 u42 42) u60 60),Z1153,Z1153⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z6720 u68 68),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u63 Z3140 63),(R Z7351 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,(R (R Z4924 u12 12) u76 76),Z349,Z349⟩,⟨Z1382,Z6062,Z1382,Z1382⟩,⟨(R u102 Z2382 102),(R Z6821 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3316 u112 112),(R Z7511 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5056 u12 12) u60 60) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u86 Z1546 86),Z6298,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2680,(R Z6952 u88 88),Z2680,Z2680⟩,⟨Z3596,Z7636,Z3596,Z3596⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5297 u42 42),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6488 u118 118),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R Z2911 u88 88) u118 118),Z7103,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,⟨Z3843,Z7779,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4806 u42 42),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1199,Z5867,Z1199,Z1199⟩,⟨Z2134,(R Z6744 u68 68),Z2134,Z2134⟩,⟨Z3197,(R Z7395 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4961 u12 12) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1438,Z6106,Z1438,Z1438⟩,⟨(R u49 Z2514 49),(R Z6839 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R (R Z7529 u88 88) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z695,(R (R Z5108 u42 42) u90 90),Z695,Z695⟩,⟨Z1631,(R Z6342 u118 118),Z1631,Z1631⟩,⟨(R u49 Z2707 49),(R Z6980 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3639,Z7677,Z3639,Z3639⟩⟩,⟨⟨Z952,Z5449,Z952,Z952⟩,⟨(R u102 Z1906 102),Z6532,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2961,Z7125,Z2961,Z2961⟩,⟨Z3886,(R Z7840 u118 118),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4419 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z998 82),(R (R Z5515 u43 43) u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z2001 u47 47),(R Z6594 u118 118),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z3017 u90 90),Z7171,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4853 u43 43),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5996 u68 68),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2236 u108 108),(R Z6786 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3249 127),Z7446,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R (R Z4996 u12 12) u43 43) u76 76),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1495,(R Z6162 u118 118),Z1495,Z1495⟩,⟨(R u49 Z2547 49),(R Z6878 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3500,(R (R Z7562 u88 88) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5176 u42 42) u60 60),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z6386 u88 88),Z1765,Z1765⟩,⟨(R u63 Z2826 63),Z7024,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3756,Z7715,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4748 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,Z5587,Z1063,Z1063⟩,⟨Z2040,(R Z6668 u118 118),Z2040,Z2040⟩,⟨Z3110,(R Z7319 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4906 u12 12) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1350,Z6038,Z1350,Z1350⟩,⟨Z2343,(R Z6806 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3266 63),(R Z7497 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5039 u12 12) u42 42) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1524 u22 22),Z6264,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2624 113),Z6922,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,(R Z7595 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z761 15),(R Z5223 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6438,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2878,(R Z7084 u88 88),Z2878,Z2878⟩,⟨Z3811,Z7745,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4772,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1168,Z5746,Z1168,Z1168⟩,⟨Z2112,(R Z6724 u68 68),Z2112,Z2112⟩,⟨(R u127 Z3154 127),(R Z7360 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z365,(R (R (R Z4931 u12 12) u43 43) u76 76),Z365,Z365⟩,⟨Z1392,Z6070,Z1392,Z1392⟩,⟨(R u102 Z2392 102),(R Z6826 u68 68),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3321,(R Z7515 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z660 79),Z5062,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6306,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2688,(R Z6958 u88 88),Z2688,Z2688⟩,⟨Z3613,Z7642,Z3613,Z3613⟩⟩,⟨⟨Z917,(R Z5419 u90 90),Z917,Z917⟩,⟨Z1871,Z6496,Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z7108,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3849,Z7795,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4811 u60 60),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1205 u22 22),(R Z5956 u68 68),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2169,(R Z6764 u68 68),Z2169,Z2169⟩,⟨Z3210,(R Z7401 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4966 u12 12) u76 76) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6114 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z6846 u68 68) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,(R Z7535 u88 88),Z3395,Z3395⟩⟩,⟨⟨Z709,(R Z5120 u42 42),Z709,Z709⟩,⟨(R Z1654 u88 88),(R Z6350 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2743 113),(R Z6990 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3666,(R Z7687 u118 118),Z3666,Z3666⟩⟩,⟨⟨Z962,(R Z5458 u43 43),Z962,Z962⟩,⟨(R u102 Z1952 102),Z6540,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2987 u60 60),Z7130,(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨(R (R Z4053 u12 12) u76 76),(R Z7852 u118 118),(R (R Z4053 u12 12) u76 76),(R (R Z4053 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4689 u43 43),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5525 u42 42) u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2009,Z6608,Z2009,Z2009⟩,⟨(R u127 Z3049 127),Z7304,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z284,(R Z4876 u42 42),Z284,Z284⟩,⟨Z1292,(R Z6004 u68 68),Z1292,Z1292⟩,⟨Z2241,(R (R Z6793 u68 68) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3253 127),Z7454,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z5004 u12 12) u76 76),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1500,Z6234,Z1500,Z1500⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6882 u68 68),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3510,(R (R Z7566 u88 88) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z747 79),(R Z5185 u60 60),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R (R Z6394 u88 88) u118 118),Z1809,Z1809⟩,⟨(R u127 Z2841 127),(R Z7034 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3761,(R Z7721 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4754 u90 90),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5660,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u48 Z2050 48),(R Z6702 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3119,Z7335,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4914 u12 12) u42 42) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1362,(R Z6045 u88 88),Z1362,Z1362⟩,⟨Z2348,(R Z6812 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3273 63),(R Z7501 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z618,(R (R (R Z5044 u12 12) u43 43) u76 76),Z618,Z618⟩,⟨Z1529,Z6282,Z1529,Z1529⟩,⟨(R u113 Z2635 113),Z6934,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z7617,Z3575,Z3575⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5236,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6450,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2885,(R Z7091 u88 88),Z2885,Z2885⟩,⟨Z3817,(R Z7752 u118 118),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4781,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),Z5836,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2119,(R Z6732 u68 68),Z2119,Z2119⟩,⟨(R u127 Z3165 127),Z7377,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z376,(R (R Z4936 u12 12) u76 76),Z376,Z376⟩,⟨Z1396,Z6088,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6830 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,(R (R Z7520 u88 88) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z678,(R Z5088 u90 90),Z678,Z678⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6314,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2696 u100 100),Z6968,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3617,Z7651,Z3617,Z3617⟩⟩,⟨⟨Z939,(R Z5426 u90 90),Z939,Z939⟩,⟨(R Z1893 u38 38),Z6508,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2943 113),Z7114,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3868,(R Z7821 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4815 u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1238,(R Z5972 u68 68),Z1238,Z1238⟩,⟨Z2179,(R Z6769 u68 68),Z2179,Z2179⟩,⟨Z3219,(R Z7408 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z4973 u12 12) u43 43) u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1455,Z6122,Z1455,Z1455⟩,⟨(R u113 Z2530 113),(R Z6853 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3415,(R Z7543 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z718,Z5133,Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6358 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2755,Z6995,Z2755,Z2755⟩,⟨Z3684,Z7694,Z3684,Z3684⟩⟩,⟨⟨(R Z967 u81 81),Z5463,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1959 102),Z6556,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2991 u42 42) u60 60),Z7141,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩,(R (R (R Z4093 u12 12) u42 42) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4736 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),(R Z5539 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2024,Z6628,Z2024,Z2024⟩,⟨(R u127 Z3057 127),(R Z7309 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4886 u42 42),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1300,(R Z6020 u68 68),Z1300,Z1300⟩,⟨(R Z2319 u47 47),(R (R Z6797 u68 68) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3257 127),Z7471,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z5009 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1506,Z6246,Z1506,Z1506⟩,⟨Z2594,Z6890,Z2594,Z2594⟩,⟨Z3524,Z7578,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),Z5209,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),Z6402,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2850 127),(R Z7066 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3765,Z7731,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4762 u43 43),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5706,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6713 u68 68),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R Z3123 u108 108),Z7343,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4919 u12 12) u60 60) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,Z6052,Z1371,Z1371⟩,⟨(R u48 Z2364 48),(R Z6817 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3294 127),(R Z7506 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5049 u12 12) u60 60) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,Z6290,Z1536,Z1536⟩,⟨Z2660,(R Z6947 u88 88),Z2660,Z2660⟩,⟨Z3591,Z7631,Z3591,Z3591⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5261 u42 42),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1831 36),Z6468,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2907 u88 88) u118 118),Z7095,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,⟨Z3830,(R Z7766 u118 118),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4800,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1189,(R Z5846 u42 42),Z1189,Z1189⟩,⟨Z2128,(R Z6737 u68 68),Z2128,Z2128⟩,⟨Z3191,Z7382,Z3191,Z3191⟩⟩,⟨⟨Z383,(R (R Z4955 u12 12) u76 76),Z383,Z383⟩,⟨(R (R Z1420 u12 12) u60 60),(R Z6094 u118 118),(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6835 u68 68),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3353,(R Z7524 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z689,Z5099,Z689,Z689⟩,⟨Z1617,Z6326,Z1617,Z1617⟩,⟨Z2700,Z6974,Z2700,Z2700⟩,⟨Z3632,Z7666,Z3632,Z3632⟩⟩,⟨⟨Z948,Z5432,Z948,Z948⟩,⟨(R u102 Z1899 102),Z6522,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2953 113),Z7120,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3879,(R Z7830 u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z244,Z4827,Z244,Z244⟩,⟨Z1260,(R Z5980 u68 68),Z1260,Z1260⟩,⟨(R Z2183 u108 108),(R Z6776 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3227 u118 118),Z7430,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4978 u12 12) u76 76) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,Z6130,Z1469,Z1469⟩,⟨(R u113 Z2535 113),(R (R Z6861 u68 68) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R Z7548 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z722,(R Z5141 u42 42),Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6366 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7006,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3701,Z7698,Z3701,Z3701⟩⟩,⟨⟨Z976,(R Z5493 u42 42),Z976,Z976⟩,⟨(R u102 Z1968 102),Z6566,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3002,Z7151,Z3002,Z3002⟩,(R (R (R Z4115 u12 12) u60 60) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4359,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,(R Z5506 u60 60),Z988,Z988⟩,⟨(R (R u102 Z1976 102) u118 118),Z6576,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R Z3014 u90 90),(R Z7168 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4847 u60 60),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5990 u68 68),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2188 u108 108),(R Z6782 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3241 63),Z7441,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z459,(R (R (R Z4989 u12 12) u60 60) u76 76),Z459,Z459⟩,⟨Z1480,Z6148,Z1480,Z1480⟩,⟨(R u49 Z2543 49),(R Z6871 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R (R Z7555 u88 88) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5172 u42 42) u43 43),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1755 102),(R Z6376 u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u63 Z2814 63),Z7019,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R Z7710 u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4744 u12 12) u42 42) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),(R (R Z5569 u42 42) u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z6648 u118 118),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,⟨Z3101,(R Z7316 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z302 15),Z4902,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,(R Z6028 u68 68),Z1341,Z1341⟩,⟨Z2338,(R (R Z6803 u68 68) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3262 127),(R Z7490 u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5034 u12 12) u60 60) u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,Z6256,Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R Z6899 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3543,Z7590,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z757 79),(R Z5220 u60 60),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z6416,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2872,Z7081,Z2872,Z2872⟩,⟨Z3794,(R Z7739 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4769,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R Z5737 u42 42),Z1154,Z1154⟩,⟨(R (R Z2107 u42 42) u43 43),(R Z6721 u68 68),(R (R Z2107 u42 42) u43 43),(R (R Z2107 u42 42) u43 43)⟩,⟨(R u127 Z3151 127),Z7353,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z353,(R (R Z4925 u12 12) u76 76),Z353,Z353⟩,⟨Z1388,Z6064,Z1388,Z1388⟩,⟨(R u102 Z2383 102),(R Z6822 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3317,(R Z7512 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z657 79),Z5058,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1549 u90 90),Z6300,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2682,(R Z6955 u88 88),Z2682,Z2682⟩,⟨Z3598,Z7639,Z3598,Z3598⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5310 u60 60),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6490,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2912,Z7104,Z2912,Z2912⟩,⟨Z3845,Z7791,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4807 u43 43),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1200,(R Z5868 u60 60),Z1200,Z1200⟩,⟨Z2135,(R Z6745 u68 68),Z2135,Z2135⟩,⟨Z3200,Z7396,Z3200,Z3200⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z4963 u12 12) u76 76),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6108,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),(R Z6841 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3376,(R Z7530 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z702,(R Z5110 u90 90),Z702,Z702⟩,⟨Z1644,(R Z6344 u118 118),Z1644,Z1644⟩,⟨(R u49 Z2719 49),Z6981,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3641,(R Z7683 u118 118),Z3641,Z3641⟩⟩,⟨⟨Z953,Z5451,Z953,Z953⟩,⟨(R u102 Z1907 102),Z6534,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2965,(R Z7126 u118 118),Z2965,Z2965⟩,⟨Z3991,Z7841,Z3991,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4525 u42 42),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1000 82),(R Z5518 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2002 u47 47),(R Z6596 u118 118),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z3031 63),(R Z7172 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4856,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1287 u81 81),(R Z5998 u68 68),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2237 u108 108),(R Z6789 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3250 127),Z7449,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4999 u12 12) u76 76),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1496,(R Z6164 u118 118),Z1496,Z1496⟩,⟨(R u49 Z2549 49),(R (R Z6879 u68 68) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3501,(R Z7563 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z744 79),(R Z5177 u42 42),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1771 36),(R Z6388 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u127 Z2834 127),Z7031,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7716 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4749 u12 12) u60 60) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,Z5605,Z1064,Z1064⟩,⟨(R u48 (R u36 Z2047 36) 48),Z6672,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,⟨Z3112,Z7329,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4907 u12 12) u76 76) u90 90),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1351,Z6040,Z1351,Z1351⟩,⟨Z2344,(R Z6807 u68 68),Z2344,Z2344⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7498 u88 88),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5040 u12 12) u42 42) u60 60) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1525 u22 22),Z6266,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2632 113),Z6929,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,Z7596,Z3557,Z3557⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5224 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u36 Z1824 36),(R Z6442 u118 118),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2882,(R Z7085 u88 88),Z2882,Z2882⟩,⟨Z3813,Z7748,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R Z5750 u60 60),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2113,(R Z6727 u68 68),Z2113,Z2113⟩,⟨(R u127 Z3162 127),Z7367,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z366,(R (R Z4932 u12 12) u76 76),Z366,Z366⟩,⟨Z1393,Z6072,Z1393,Z1393⟩,⟨Z2393,(R (R Z6827 u68 68) u118 118),Z2393,Z2393⟩,⟨Z3324,(R Z7516 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z669,(R Z5066 u42 42),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6308,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2691,Z6959,Z2691,Z2691⟩,⟨Z3614,Z7643,Z3614,Z3614⟩⟩,⟨⟨Z922,(R Z5420 u90 90),Z922,Z922⟩,⟨Z1885,Z6500,Z1885,Z1885⟩,⟨(R u49 Z2929 49),Z7110,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3854,(R Z7801 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4812,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1208 u22 22),(R Z5960 u68 68),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2170,(R (R Z6765 u68 68) u88 88),Z2170,Z2170⟩,⟨Z3213,(R Z7403 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4967 u12 12) u76 76) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z6116 u88 88),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6847 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,(R Z7536 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z715,Z5126,Z715,Z715⟩,⟨(R Z1656 u88 88),(R Z6352 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2744 113),Z6991,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3668,Z7688,Z3668,Z3668⟩⟩,⟨⟨(R Z964 u81 81),Z5459,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1954 102),Z6544,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2988 u42 42) u60 60),Z7134,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4721 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5529 u90 90),Z1023,Z1023⟩,⟨Z2010,Z6616,Z2010,Z2010⟩,⟨(R u127 Z3050 127),(R Z7305 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4880,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1294,(R Z6008 u68 68),Z1294,Z1294⟩,⟨Z2295,(R (R Z6794 u68 68) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z7457,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z492,(R (R (R Z5005 u12 12) u42 42) u76 76),Z492,Z492⟩,⟨Z1501,(R Z6238 u88 88),Z1501,Z1501⟩,⟨(R u113 Z2575 113),(R (R Z6883 u68 68) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,Z7567,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),Z5191,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R (R Z6396 u88 88) u118 118),Z1810,Z1810⟩,⟨(R u127 Z2846 127),Z7035,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,Z7727,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5662,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u102 Z2059 102),Z6706,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z3120 u108 108),Z7339,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4915 u12 12) u43 43) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1363,(R Z6046 u88 88),Z1363,Z1363⟩,⟨(R u48 Z2351 48),(R Z6814 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7502 u88 88),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5045 u12 12) u43 43) u60 60) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1530,Z6284,Z1530,Z1530⟩,⟨(R u113 Z2636 113),Z6943,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3581,Z7620,Z3581,Z3581⟩⟩,⟨⟨(R u79 Z786 79),Z5244,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1828 36),Z6452,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2891,(R Z7092 u88 88),Z2891,Z2891⟩,⟨Z3823,Z7753,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4782 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1181,(R (R Z5838 u42 42) u43 43),Z1181,Z1181⟩,⟨Z2121,(R (R Z6734 u68 68) u88 88),Z2121,Z2121⟩,⟨(R u127 Z3166 127),Z7379,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z377,(R (R (R Z4952 u12 12) u76 76) u90 90),Z377,Z377⟩,⟨Z1399,Z6089,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6831 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,(R Z7521 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z682,Z5091,Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6320,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2697 u100 100),Z6970,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3618,Z7657,Z3618,Z3618⟩⟩,⟨⟨Z940,(R Z5428 u90 90),Z940,Z940⟩,⟨(R Z1894 u38 38),Z6510,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2946 113),(R Z7116 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3873,Z7827,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4819 u42 42) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1241,(R (R Z5974 u68 68) u88 88),Z1241,Z1241⟩,⟨Z2180,(R Z6771 u68 68),Z2180,Z2180⟩,⟨Z3222,(R (R Z7409 u88 88) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4974 u12 12) u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1456,Z6124,Z1456,Z1456⟩,⟨(R u113 Z2531 113),(R (R Z6854 u68 68) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R (R Z7544 u88 88) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z719,Z5135,Z719,Z719⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6360 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2764,Z6998,Z2764,Z2764⟩,⟨Z3686,(R Z7695 u118 118),Z3686,Z3686⟩⟩,⟨⟨(R Z969 u81 81),(R Z5486 u60 60),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1961 102),Z6558,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2992,Z7142,Z2992,Z2992⟩,(R (R (R Z4095 u12 12) u42 42) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4737 u12 12) u76 76) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R Z5541 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2027,Z6638,Z2027,Z2027⟩,⟨(R u127 Z3061 127),(R Z7310 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4888 u42 42),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1301,(R (R Z6021 u68 68) u118 118),Z1301,Z1301⟩,⟨Z2326,(R (R Z6798 u68 68) u88 88),Z2326,Z2326⟩,⟨(R u127 Z3258 127),(R Z7472 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z5010 u12 12) u60 60) u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1507,Z6248,Z1507,Z1507⟩,⟨(R u49 Z2597 49),Z6891,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3525,Z7585,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),Z5210,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),Z6406,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2852 127),Z7067,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3769,Z7733,Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z88,Z4763,Z88,Z88⟩,⟨Z1129,(R Z5707 u60 60),Z1129,Z1129⟩,⟨Z2083,(R Z6715 u68 68),Z2083,Z2083⟩,⟨Z3124,Z7344,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4920 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z6054,Z1375,Z1375⟩,⟨(R u102 Z2379 102),(R Z6818 u68 68),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3295 127),(R Z7508 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5050 u12 12) u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u86 Z1540 86),Z6292,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u36 Z2666 36),(R Z6948 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3593,(R Z7632 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5265,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6472,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R (R Z2908 u88 88) u118 118),Z7096,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,⟨Z3831,Z7767,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4801,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1190,(R (R Z5850 u42 42) u60 60),Z1190,Z1190⟩,⟨Z2130,(R Z6738 u68 68),Z2130,Z2130⟩,⟨Z3194,Z7385,Z3194,Z3194⟩⟩,⟨⟨Z394,(R (R Z4958 u12 12) u76 76),Z394,Z394⟩,⟨Z1425,(R Z6096 u118 118),Z1425,Z1425⟩,⟨(R u49 Z2509 49),(R Z6836 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z7525 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z690,Z5101,Z690,Z690⟩,⟨Z1620,Z6336,Z1620,Z1620⟩,⟨(R u49 Z2701 49),Z6975,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3633,Z7667,Z3633,Z3633⟩⟩,⟨⟨Z949,Z5440,Z949,Z949⟩,⟨(R u102 Z1900 102),(R Z6526 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2955 113),Z7121,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3880,Z7831,Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z247,Z4835,Z247,Z247⟩,⟨Z1273,(R Z5982 u68 68),Z1273,Z1273⟩,⟨(R Z2184 u108 108),(R (R Z6777 u68 68) u118 118),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3228 u118 118),Z7433,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4980 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,Z6132,Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z6865 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3455,(R Z7549 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z723,Z5143,Z723,Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6370 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7007 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3703,Z7702,Z3703,Z3703⟩⟩,⟨⟨Z977,(R Z5496 u43 43),Z977,Z977⟩,⟨(R (R u102 Z1971 102) u118 118),Z6568,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z3003,Z7154,Z3003,Z3003⟩,(R (R (R Z4116 u12 12) u60 60) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4393 u42 42) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z5507,Z989,Z989⟩,⟨Z1977,Z6588,Z1977,Z1977⟩,⟨(R Z3015 u90 90),Z7169,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4851,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5992 u68 68),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2229,(R Z6783 u68 68),Z2229,Z2229⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7442 u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z465,(R (R Z4991 u12 12) u76 76),Z465,Z465⟩,⟨Z1491,Z6156,Z1491,Z1491⟩,⟨(R u49 Z2544 49),(R (R Z6872 u68 68) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R Z7556 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5173 u42 42),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1756 102),(R Z6378 u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u63 Z2815 63),(R Z7020 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3739,Z7712,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4745 u12 12) u43 43) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),(R (R Z5571 u42 42) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u48 Z2038 48),Z6652,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3106,(R Z7317 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z305 15),(R Z4903 u60 60),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1343,Z6030,Z1343,Z1343⟩,⟨Z2340,(R (R (R Z6804 u68 68) u88 88) u118 118),Z2340,Z2340⟩,⟨(R u127 Z3263 127),(R Z7491 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5036 u12 12) u42 42) u43 43) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,Z6260,Z1519,Z1519⟩,⟨(R u113 Z2622 113),Z6900,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3546,Z7591,Z3546,Z3546⟩⟩,⟨⟨Z758,Z5221,Z758,Z758⟩,⟨(R u36 Z1821 36),Z6422,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2873,(R Z7082 u88 88),Z2873,Z2873⟩,⟨Z3795,Z7740,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4770 u90 90),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1155,(R Z5740 u43 43),Z1155,Z1155⟩,⟨(R Z2108 u42 42),(R Z6722 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3152 127),Z7355,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z354,(R (R Z4926 u12 12) u76 76),Z354,Z354⟩,⟨Z1389,Z6066,Z1389,Z1389⟩,⟨Z2384,(R Z6823 u68 68),Z2384,Z2384⟩,⟨Z3319,(R Z7513 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z658 79),(R Z5059 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,Z6302,Z1553,Z1553⟩,⟨Z2684,(R Z6956 u88 88),Z2684,Z2684⟩,⟨Z3601,Z7640,Z3601,Z3601⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),Z5311,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R u36 Z1837 36),Z6492,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2920 49),Z7106,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3847,(R Z7792 u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4808,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1201,(R Z5872 u60 60),Z1201,Z1201⟩,⟨Z2167,(R (R Z6746 u68 68) u118 118),Z2167,Z2167⟩,⟨Z3201,(R Z7399 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R (R (R Z4964 u12 12) u60 60) u76 76),(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R Z1442 u90 90),Z6110,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2518 49),(R Z6844 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R Z7531 u88 88),Z3378,Z3378⟩⟩,⟨⟨Z703,(R Z5112 u90 90),Z703,Z703⟩,⟨Z1645,Z6346,Z1645,Z1645⟩,⟨(R u113 Z2738 113),Z6985,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7684,Z3661,Z3661⟩⟩,⟨⟨Z960,(R Z5452 u60 60),Z960,Z960⟩,⟨Z1923,Z6536,Z1923,Z1923⟩,⟨Z2972,Z7127,Z2972,Z2972⟩,⟨(R (R Z4049 u12 12) u76 76),(R Z7849 u118 118),(R (R Z4049 u12 12) u76 76),(R (R Z4049 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4527 u42 42),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1005,(R Z5520 u90 90),Z1005,Z1005⟩,⟨Z2004,Z6600,Z2004,Z2004⟩,⟨(R u63 Z3036 63),(R Z7293 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4857 u60 60),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1289,(R Z6000 u68 68),Z1289,Z1289⟩,⟨(R Z2238 u108 108),(R Z6790 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3251 127),Z7450,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R (R Z5000 u12 12) u60 60) u76 76),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1497,Z6166,Z1497,Z1497⟩,⟨(R u113 Z2569 113),(R Z6880 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3505,(R (R Z7564 u88 88) u118 118),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5181 u43 43) u60 60),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1772 36),(R Z6390 u88 88),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u127 Z2837 127),(R Z7032 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,Z7717,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4750 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1069,(R (R Z5636 u42 42) u60 60),Z1069,Z1069⟩,⟨(R u48 (R u36 Z2048 36) 48),(R Z6696 u118 118),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,⟨Z3115,Z7331,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4908 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,Z6042,Z1355,Z1355⟩,⟨Z2345,(R Z6808 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3268 63),(R (R Z7499 u88 88) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5041 u12 12) u42 42) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1526 u22 22),Z6278,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2633 113),(R Z6930 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,Z7602,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z766 15),(R Z5232 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1825 36),(R Z6444 u118 118),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2883,(R Z7087 u88 88),Z2883,Z2883⟩,⟨Z3814,Z7750,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4776,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),Z5751,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2115,(R Z6728 u68 68),Z2115,Z2115⟩,⟨(R u127 Z3163 127),Z7374,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z369,(R (R Z4934 u12 12) u76 76),Z369,Z369⟩,⟨Z1394,Z6076,Z1394,Z1394⟩,⟨(R u102 Z2394 102),(R Z6828 u68 68),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3325,(R Z7518 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z671,Z5070,Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6310,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2694 u100 100),Z6961,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3615,Z7645,Z3615,Z3615⟩⟩,⟨⟨Z935,(R Z5423 u90 90),Z935,Z935⟩,⟨Z1886,Z6504,Z1886,Z1886⟩,⟨(R u49 Z2932 49),Z7111,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3861,Z7812,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4813 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,(R Z5966 u68 68),Z1235,Z1235⟩,⟨Z2171,(R Z6767 u68 68),Z2171,Z2171⟩,⟨Z3215,(R Z7404 u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4968 u12 12) u76 76) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,Z6118,Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z6849 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3399,(R (R Z7537 u88 88) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z716,Z5127,Z716,Z716⟩,⟨(R Z1657 u88 88),(R Z6354 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2745 113),Z6992,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3670,Z7689,Z3670,Z3670⟩⟩,⟨⟨(R Z965 u81 81),Z5461,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1955 102),Z6546,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2989 u42 42) u60 60),(R Z7135 u118 118),(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩,(R (R Z4077 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4733 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u22 22),(R Z5531 u90 90),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2015,Z6618,Z2015,Z2015⟩,⟨(R u127 Z3051 127),(R Z7307 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4881 u60 60),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1295,(R Z6016 u68 68),Z1295,Z1295⟩,⟨Z2300,(R (R Z6795 u68 68) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3255 127),Z7458,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z503,(R (R (R Z5006 u12 12) u43 43) u76 76),Z503,Z503⟩,⟨Z1503,Z6242,Z1503,Z1503⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6887 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3519,Z7568,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z749 79),(R Z5192 u60 60),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,(R Z6398 u88 88),Z1811,Z1811⟩,⟨(R u127 Z2847 127),Z7058,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,(R Z7728 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4757,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u86 Z1110 86),(R (R Z5691 u42 42) u60 60),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u102 Z2060 102),(R Z6710 u118 118),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3121 u108 108),Z7340,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4916 u12 12) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z6048 u88 88),Z1369,Z1369⟩,⟨(R u48 Z2352 48),(R Z6815 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3291 127),(R Z7504 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5046 u12 12) u43 43) u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1534 86),(R Z6286 u118 118),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2645,(R Z6944 u118 118),Z2645,Z2645⟩,⟨Z3587,(R Z7628 u118 118),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z787 79),Z5247,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6454,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2902,(R (R Z7093 u88 88) u118 118),Z2902,Z2902⟩,⟨Z3826,Z7763,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4783,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1187,(R (R Z5840 u42 42) u43 43),Z1187,Z1187⟩,⟨Z2122,(R Z6735 u68 68),Z2122,Z2122⟩,⟨Z3175,Z7380,Z3175,Z3175⟩⟩,⟨⟨Z378,(R (R Z4953 u12 12) u76 76),Z378,Z378⟩,⟨Z1405,Z6090,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6832 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,(R Z7522 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z684,(R Z5096 u43 43),Z684,Z684⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6322,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2698 u100 100),Z6971,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3619,Z7659,Z3619,Z3619⟩⟩,⟨⟨Z941,(R Z5430 u90 90),Z941,Z941⟩,⟨(R Z1896 u38 38),Z6512,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),Z7117,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3874,(R Z7828 u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4823 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1256,(R (R Z5976 u68 68) u88 88),Z1256,Z1256⟩,⟨Z2181,(R Z6772 u68 68),Z2181,Z2181⟩,⟨(R Z3224 u118 118),(R Z7410 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4976 u12 12) u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,Z6126,Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R Z6855 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z7545 u88 88),Z3418,Z3418⟩⟩,⟨⟨Z720,(R Z5136 u60 60),Z720,Z720⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6362 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),(R Z6999 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3688,Z7696,Z3688,Z3688⟩⟩,⟨⟨Z970,(R Z5489 u42 42),Z970,Z970⟩,⟨(R u102 Z1963 102),(R Z6562 u118 118),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2994,(R Z7143 u118 118),Z2994,Z2994⟩,(R (R (R Z4096 u12 12) u42 42) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4738 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1051 86),(R (R Z5559 u42 42) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2028,Z6640,Z2028,Z2028⟩,⟨(R u127 Z3062 127),(R Z7311 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4891 u43 43),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1304,(R (R Z6022 u68 68) u118 118),Z1304,Z1304⟩,⟨Z2327,(R (R Z6799 u68 68) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3259 127),(R Z7484 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5011 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1510,Z6250,Z1510,Z1510⟩,⟨(R u49 Z2598 49),Z6894,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7586 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z753 79),Z5211,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),Z6408,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2855,(R Z7068 u88 88),Z2855,Z2855⟩,⟨Z3771,Z7734,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4765,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1130,(R Z5725 u42 42),Z1130,Z1130⟩,⟨Z2102,(R (R Z6717 u68 68) u88 88),Z2102,Z2102⟩,⟨(R u63 Z3127 63),Z7346,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4922 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,Z6056,Z1376,Z1376⟩,⟨Z2380,(R Z6819 u68 68),Z2380,Z2380⟩,⟨(R u127 Z3297 127),(R Z7509 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1541 86),(R Z6294 u88 88),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2669 u60 60),(R Z6949 u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3594,Z7633,Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5267,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6480,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R Z2909 u88 88) u118 118),Z7097,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3832,(R Z7768 u118 118),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4802,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1191,(R (R Z5855 u43 43) u60 60),Z1191,Z1191⟩,⟨Z2131,(R Z6739 u68 68),Z2131,Z2131⟩,⟨Z3195,Z7392,Z3195,Z3195⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R (R Z4959 u12 12) u42 42) u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1427,Z6098,Z1427,Z1427⟩,⟨(R u49 Z2510 49),(R (R Z6837 u68 68) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,(R Z7527 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z691,(R Z5103 u90 90),Z691,Z691⟩,⟨Z1629,Z6338,Z1629,Z1629⟩,⟨(R u49 Z2705 49),Z6978,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3635,Z7670,Z3635,Z3635⟩⟩,⟨⟨Z950,Z5443,Z950,Z950⟩,⟨(R u102 Z1901 102),(R Z6528 u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2956 113),Z7122,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3881,(R Z7832 u118 118),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z258,Z4838,Z258,Z258⟩,⟨Z1274,(R Z5984 u68 68),Z1274,Z1274⟩,⟨(R Z2185 u108 108),(R Z6778 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3229 u118 118),Z7434,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4984 u12 12) u42 42) u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,Z6136,Z1471,Z1471⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6866 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3456,(R (R Z7550 u88 88) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),Z5145,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6372 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7013,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3704,(R Z7703 u118 118),Z3704,Z3704⟩⟩,⟨⟨Z978,(R Z5498 u43 43),Z978,Z978⟩,⟨(R (R u102 Z1973 102) u118 118),Z6570,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z3005,Z7155,Z3005,Z3005⟩,(R Z4161 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4395 u42 42) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z996 u18 18),(R Z5510 u90 90),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z1978,Z6590,Z1978,Z1978⟩,⟨(R Z3016 u90 90),(R Z7170 u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4852 u42 42),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5994 u68 68),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2230,(R Z6784 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3248 127),Z7444,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z476,(R (R (R Z4995 u12 12) u42 42) u76 76),Z476,Z476⟩,⟨Z1494,Z6158,Z1494,Z1494⟩,⟨(R u49 Z2546 49),(R Z6873 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3498,(R Z7561 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z742 79),(R Z5175 u42 42),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1762 u100 100),(R Z6380 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u63 Z2824 63),Z7021,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3741,Z7714,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4746 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1059 86),(R Z5585 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u48 Z2039 48),Z6660,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3108,(R (R Z7318 u88 88) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4904 u12 12) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1349,Z6032,Z1349,Z1349⟩,⟨Z2342,(R (R Z6805 u68 68) u88 88),Z2342,Z2342⟩,⟨Z3264,(R Z7494 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5037 u12 12) u42 42) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1521 u22 22),Z6262,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2623 113),(R Z6918 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3550,Z7594,Z3550,Z3550⟩⟩,⟨⟨(R u15 Z760 15),(R Z5222 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1822 36),Z6436,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2875,(R Z7083 u88 88),Z2875,Z2875⟩,⟨Z3810,Z7741,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4771,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5744,Z1167,Z1167⟩,⟨Z2110,(R Z6723 u68 68),Z2110,Z2110⟩,⟨(R u127 Z3153 127),Z7359,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z364,(R (R (R Z4930 u12 12) u42 42) u76 76),Z364,Z364⟩,⟨Z1390,Z6068,Z1390,Z1390⟩,⟨(R u102 Z2391 102),(R Z6825 u68 68),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3320,(R Z7514 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z659 79),Z5061,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6304,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2686,(R (R Z6957 u88 88) u118 118),Z2686,Z2686⟩,⟨Z3604,(R Z7641 u118 118),Z3604,Z3604⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5418 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6494,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u49 Z2921 49),Z7107,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3848,(R Z7794 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1202,(R Z5954 u68 68),Z1202,Z1202⟩,⟨Z2168,(R Z6747 u68 68),Z2168,Z2168⟩,⟨Z3209,(R Z7400 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z406,(R (R Z4965 u12 12) u76 76),Z406,Z406⟩,⟨(R (R Z1443 u76 76) u90 90),Z6112,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),(R Z6845 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,(R Z7532 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z708,(R Z5114 u90 90),Z708,Z708⟩,⟨(R Z1653 u88 88),Z6348,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2739 113),Z6989,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,(R Z7685 u118 118),Z3665,Z3665⟩⟩,⟨⟨Z961,(R Z5457 u42 42),Z961,Z961⟩,⟨(R u102 Z1951 102),Z6538,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2986 u42 42) u60 60),Z7128,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩,⟨(R (R Z4051 u12 12) u76 76),Z7850,(R (R Z4051 u12 12) u76 76),(R (R Z4051 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4661 u42 42),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z1011 82),(R Z5521 u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2006,Z6604,Z2006,Z2006⟩,⟨(R u127 Z3045 127),Z7300,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4858,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1291,(R Z6002 u68 68),Z1291,Z1291⟩,⟨(R Z2240 u108 108),(R (R Z6791 u68 68) u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3252 127),(R Z7451 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5001 u12 12) u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1499,Z6168,Z1499,Z1499⟩,⟨(R u113 Z2570 113),(R (R Z6881 u68 68) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3506,(R Z7565 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z746 79),Z5184,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z6392 u88 88),Z1808,Z1808⟩,⟨(R u127 Z2840 127),Z7033,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3760,Z7720,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u81 81),(R Z5656 u42 42),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u36 Z2049 36),Z6700,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z3118 u108 108),Z7333,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4910 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,Z6044,Z1356,Z1356⟩,⟨Z2347,(R Z6809 u68 68),Z2347,Z2347⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7500 u88 88),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5042 u12 12) u43 43) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 Z1528 86),Z6280,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2634 113),(R Z6932 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7611,Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5234 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6448,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2884,(R Z7088 u88 88),Z2884,Z2884⟩,⟨Z3816,Z7751,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4777 u42 42),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),(R Z5835 u60 60),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2116,(R (R Z6729 u68 68) u118 118),Z2116,Z2116⟩,⟨(R u127 Z3164 127),(R Z7375 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z372,(R (R (R Z4935 u12 12) u60 60) u76 76),Z372,Z372⟩,⟨Z1395,Z6080,Z1395,Z1395⟩,⟨(R Z2397 u112 112),(R Z6829 u68 68),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3326,(R Z7519 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z676,Z5072,Z676,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6312,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2695,Z6967,Z2695,Z2695⟩,⟨Z3616,Z7649,Z3616,Z3616⟩⟩,⟨⟨Z938,(R (R Z5424 u42 42) u90 90),Z938,Z938⟩,⟨(R Z1892 u38 38),Z6506,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2940 113),Z7112,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3866,(R Z7815 u118 118),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4814 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R Z5968 u68 68),Z1236,Z1236⟩,⟨Z2172,(R Z6768 u68 68),Z2172,Z2172⟩,⟨Z3216,(R Z7407 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4972 u12 12) u42 42) u76 76) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1452,Z6120,Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z6852 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R Z7542 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z717,(R Z5131 u42 42),Z717,Z717⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6356 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2750 u118 118),Z6994,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3680,Z7690,Z3680,Z3680⟩⟩,⟨⟨(R Z966 u81 81),(R Z5462 u60 60),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1957 102),Z6548,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2990 u42 42),Z7136,(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R (R Z4079 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4734 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1045 u22 22),(R (R Z5535 u42 42) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2022,(R Z6624 u118 118),Z2022,Z2022⟩,⟨(R u127 Z3056 127),(R Z7308 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4882,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1298,(R Z6018 u68 68),Z1298,Z1298⟩,⟨(R Z2318 u47 47),(R (R Z6796 u68 68) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3256 127),Z7465,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5007 u12 12) u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1504,Z6244,Z1504,Z1504⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6889,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3521,Z7577,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z750 79),(R Z5208 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R Z6400 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2849 127),Z7065,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3764,(R Z7730 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4761 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5692 u42 42),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u102 Z2072 102),(R Z6712 u118 118),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z3122 u108 108),(R Z7341 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4918 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z6050,Z1370,Z1370⟩,⟨Z2358,(R (R Z6816 u68 68) u118 118),Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R Z7505 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5048 u12 12) u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1535 86),(R Z6288 u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2647,(R Z6946 u88 88),Z2647,Z2647⟩,⟨Z3589,Z7629,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z792 79),Z5255,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1830 36),Z6460,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2906 u118 118),(R Z7094 u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩,⟨Z3829,(R Z7764 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z147,(R Z4799 u90 90),Z147,Z147⟩,⟨Z1188,(R (R Z5842 u42 42) u43 43),Z1188,Z1188⟩,⟨Z2125,(R Z6736 u68 68),Z2125,Z2125⟩,⟨Z3177,(R Z7381 u118 118),Z3177,Z3177⟩⟩,⟨⟨Z379,(R (R Z4954 u12 12) u76 76),Z379,Z379⟩,⟨(R (R Z1418 u12 12) u60 60),Z6092,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z6833 u68 68),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3352,(R Z7523 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z688,Z5097,Z688,Z688⟩,⟨Z1606,Z6324,Z1606,Z1606⟩,⟨(R Z2699 u100 100),Z6972,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3620,(R Z7665 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z943,Z5431,Z943,Z943⟩,⟨Z1897,Z6520,Z1897,Z1897⟩,⟨(R u113 Z2952 113),Z7118,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3875,Z7829,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4825 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,(R Z5978 u68 68),Z1259,Z1259⟩,⟨Z2182,(R Z6775 u68 68),Z2182,Z2182⟩,⟨(R Z3225 u118 118),Z7422,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z4977 u12 12) u60 60) u76 76) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,Z6128,Z1468,Z1468⟩,⟨(R u113 Z2534 113),(R Z6860 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7546 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z721,Z5137,Z721,Z721⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6364 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7005,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3697,Z7697,Z3697,Z3697⟩⟩,⟨⟨Z975,(R Z5491 u42 42),Z975,Z975⟩,⟨(R u102 Z1965 102),(R Z6564 u118 118),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2997,Z7144,Z2997,Z2997⟩,(R (R (R Z4100 u12 12) u43 43) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4739 u12 12) u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u86 Z1052 86),(R Z5563 u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2029,Z6642,Z2029,Z2029⟩,⟨(R u127 Z3063 127),(R Z7312 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4897,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1307,(R (R Z6024 u68 68) u118 118),Z1307,Z1307⟩,⟨Z2328,(R (R Z6800 u68 68) u88 88),Z2328,Z2328⟩,⟨(R u127 Z3260 127),(R Z7486 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5029 u12 12) u42 42) u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1512,Z6252,Z1512,Z1512⟩,⟨(R u49 Z2609 49),Z6897,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3540,Z7587,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z754 79),(R Z5215 u42 42),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z6410,Z1817,Z1817⟩,⟨Z2859,Z7072,Z2859,Z2859⟩,⟨Z3773,Z7737,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4766 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R Z5735 u42 42),Z1142,Z1142⟩,⟨(R (R Z2104 u42 42) u43 43),(R Z6719 u68 68),(R (R Z2104 u42 42) u43 43),(R (R Z2104 u42 42) u43 43)⟩,⟨(R u63 Z3128 63),Z7350,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4923 u12 12) u76 76) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z6060,Z1381,Z1381⟩,⟨Z2381,(R Z6820 u68 68),Z2381,Z2381⟩,⟨(R u127 Z3299 127),(R (R Z7510 u88 88) u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5055 u12 12) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,(R Z6296 u88 88),Z1542,Z1542⟩,⟨Z2678,(R Z6951 u88 88),Z2678,Z2678⟩,⟨Z3595,Z7634,Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5295 u42 42),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1834 36),(R Z6486 u118 118),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2910 u88 88),Z7100,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3842,Z7778,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z194,Z4805,Z194,Z194⟩,⟨Z1192,(R Z5861 u43 43),Z1192,Z1192⟩,⟨Z2133,(R Z6741 u68 68),Z2133,Z2133⟩,⟨Z3196,(R Z7393 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R (R Z4960 u12 12) u43 43) u76 76),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1429,Z6100,Z1429,Z1429⟩,⟨(R u49 Z2511 49),(R Z6838 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3373,(R Z7528 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z694,(R Z5104 u90 90),Z694,Z694⟩,⟨Z1630,Z6340,Z1630,Z1630⟩,⟨(R u49 Z2706 49),Z6979,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3637,(R Z7671 u118 118),Z3637,Z3637⟩⟩,⟨⟨Z951,(R Z5447 u42 42),Z951,Z951⟩,⟨(R u102 Z1905 102),Z6530,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2958 113),Z7124,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3885,(R Z7838 u118 118),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4842 u42 42),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1277,(R Z5986 u68 68),Z1277,Z1277⟩,⟨(R Z2186 u108 108),(R (R Z6779 u68 68) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3234 63),Z7435,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4985 u12 12) u43 43) u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,Z6140,Z1478,Z1478⟩,⟨Z2541,(R (R Z6867 u68 68) u118 118),Z2541,Z2541⟩,⟨Z3458,(R Z7551 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),Z5147,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z6373 u88 88),Z1712,Z1712⟩,⟨Z2806,(R Z7014 u118 118),Z2806,Z2806⟩,⟨Z3706,Z7704,Z3706,Z3706⟩⟩,⟨⟨Z980,Z5500,Z980,Z980⟩,⟨(R (R u102 Z1974 102) u118 118),Z6572,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z3008,(R Z7156 u118 118),Z3008,Z3008⟩,(R Z4163 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34417 ok34417)
