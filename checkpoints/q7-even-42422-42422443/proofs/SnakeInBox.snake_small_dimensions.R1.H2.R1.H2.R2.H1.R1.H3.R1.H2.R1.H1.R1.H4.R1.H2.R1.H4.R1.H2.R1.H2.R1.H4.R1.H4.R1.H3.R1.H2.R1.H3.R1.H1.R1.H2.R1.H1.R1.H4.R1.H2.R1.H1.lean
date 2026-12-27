import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s19934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 945860936248999974) (lf 57349) (lf 57349)) (node (lf 1035927981531652230) (lf 8560172046994641551398) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8191345281055680184474) (lf 3359035)) (node (node (lf 2885902347) (lf 122608700719172) (lf 2885902347) (lf 2885902347)) (node (lf 31339772796967) (lf 945863679390908484) (lf 31339772796967) (lf 31339772796967)) (lf 7449944167) (lf 3252619)) (node (node (lf 14161191059) (lf 7453313342881852227592) (lf 14161191059) (lf 14161191059)) (lf 1564847) (lf 7852679219) (lf 1425454)) (node (node (lf 121506572230797) (lf 8117477196528920117260) (lf 121506572230797) (lf 121506572230797)) (lf 59928551661581) (lf 2105567) (lf 1098983321566609416))) (node (node (node (lf 1409359877) (lf 122606955659306) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 1044928579018293290) (lf 61026049810471) (lf 61026049810471)) (lf 8389369885) (lf 3162439)) (node (node (lf 9887797112474035109892) (lf 1099000918181838922) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12953526455) (lf 990900775847329862) (lf 12953526455) (lf 12953526455)) (lf 16175145191) (lf 3539327)) (node (node (lf 1237127) (lf 8560172030501967134728) (lf 1237127) (lf 1237127)) (lf 15503843527) (lf 958579) (lf 138551351017536)) (node (node (lf 270351) (lf 6936723450620822208532) (lf 270351) (lf 270351)) (lf 12322920481182758518798) (lf 3162371) (lf 122604942393356))) (node (node (node (lf 1105927) (lf 990896933328093234) (lf 1105927) (lf 1105927)) (node (lf 16107700398) (lf 8117414170323392626744) (lf 16107700398) (lf 16107700398)) (lf 23623073824) (lf 3359067)) (node (node (lf 3154255887) (lf 1044957723861254236) (lf 3154255887) (lf 3154255887)) (node (lf 138001260044443) (lf 1044956066809086032) (lf 138001260044443) (lf 138001260044443)) (lf 110016824881924623630630988) (lf 138548129792016)) (node (node (lf 12416458889) (lf 666609716033650700) (lf 12416458889) (lf 12416458889)) (lf 58829174300683) (lf 16980599019) (lf 119860458373196)) (node (node (lf 8191210140627507527822) (lf 846758101054357524) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1728595) (lf 3293453) (lf 1004403881905946644))) (node (node (node (lf 1122313) (lf 1004410481660166204) (lf 1122313) (lf 1122313)) (node (lf 12685090995) (lf 945859281344397372) (lf 12685090995) (lf 12685090995)) (lf 133056612319460) (lf 3342691)) (node (node (lf 10035389073414974177288) (lf 7231790284410349322248) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12685107357) (lf 16040943791) (lf 131951865233436)) (node (node (lf 14698111115) (lf 7231970430594467725324) (lf 14698111115) (lf 14698111115)) (lf 59928820162635) (lf 139105067245789) (lf 1004384089891045384)) (node (node (lf 19596607492) (lf 81371108868116) (lf 19596607492) (lf 19596607492)) (lf 7852417045) (lf 3260709) (lf 122605479493652)))) (node (node (node (node (lf 155655) (lf 1044940128051331110) (lf 155655) (lf 155655)) (node (lf 1342130966160039946) (lf 891803992932794406) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 1810525) (lf 3244349)) (node (node (lf 11476770955) (lf 122608834707526) (lf 11476770955) (lf 11476770955)) (node (lf 135802102669479) (lf 1098986069003206724) (lf 135802102669479) (lf 135802102669479)) (lf 16040927463) (lf 3539321)) (node (node (lf 14161240211) (lf 828737105475076104) (lf 14161240211) (lf 14161240211)) (lf 1441187619047669792) (lf 16577896691) (lf 1671244)) (node (node (lf 121506840682637) (lf 945832893065330700) (lf 121506840682637) (lf 121506840682637)) (lf 112713566560397) (lf 2056415) (lf 860278797688422412))) (node (node (node (lf 106501) (lf 1004423674591936554) (lf 106501) (lf 106501)) (node (lf 11745452199) (lf 7748515314347014651954) (lf 11745452199) (lf 11745452199)) (lf 121510733389981) (lf 3162443)) (node (node (lf 112710479093899) (lf 127556167467088) (lf 112710479093899) (lf 112710479093899)) (node (lf 67624059232299) (lf 990902974870585418) (lf 67624059232299) (lf 67624059232299)) (lf 7315742795) (lf 8043483056850111528976)) (node (node (lf 10134659209) (lf 909801896888844296) (lf 10134659209) (lf 10134659209)) (lf 15637995717) (lf 138554908754148) (lf 105564793733166)) (node (node (lf 1319055) (lf 6936741465019331723284) (lf 1319055) (lf 1319055)) (lf 1071978770998050958) (lf 3227907) (lf 1044957718492545036))) (node (node (node (lf 4764803079) (lf 1098983324385181746) (lf 4764803079) (lf 4764803079)) (node (lf 16107700368) (lf 882806689282687032) (lf 16107700368) (lf 16107700368)) (lf 876645) (lf 3375457)) (node (node (lf 9731956875) (lf 127558314983528) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150619963546) (lf 1099005860212703312) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 13429788191944845590604) (lf 7600977371862391160848)) (node (node (lf 828750302433935496) (lf 9002677717688710758412) (lf 828750302433935496) (lf 828750302433935496)) (lf 129206509478091) (lf 16846315707) (lf 138552290541646)) (node (node (lf 270365) (lf 8117450179329202356244) (lf 270365) (lf 270365)) (lf 7718264915) (lf 3490065) (lf 891817739512496148))) (node (node (node (lf 145136138895364) (lf 1044957721713770556) (lf 145136138895364) (lf 145136138895364)) (node (lf 16443220147) (lf 1098981670956695612) (lf 16443220147) (lf 16443220147)) (lf 7047258181) (lf 3342697)) (node (node (lf 9731956877) (lf 9002677715489687502856) (lf 9731956877) (lf 9731956877)) (lf 16980123837) (lf 8855513644349823500462) (lf 112160655638556)) (node (node (lf 33537319477269) (lf 846753703007846412) (lf 33537319477269) (lf 33537319477269)) (lf 42336231399437) (lf 141304224719037) (lf 1004403881100640264)) (node (node (lf 30239724199943) (lf 8560280123490093989908) (lf 30239724199943) (lf 30239724199943)) (lf 7852302357) (lf 3211559) (lf 860285396503117862)))) (node (node (node (node (lf 1138821) (lf 1099000915765919782) (lf 1138821) (lf 1138821)) (node (lf 129204361715851) (lf 1098969576328790054) (lf 129204361715851) (lf 129204361715851)) (lf 6241869853) (lf 3506497)) (node (node (lf 11476885643) (lf 122608834936902) (lf 11476885643) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 9002956971651933814852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040911047) (lf 3391869)) (node (node (lf 1243008891726479364) (lf 846751502105542664) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 17248559289) (lf 16577880275) (lf 2064508)) (node (node (lf 121508719730829) (lf 1098955282677628940) (lf 121508719730829) (lf 121508719730829)) (lf 990904631520952460) (lf 1958111) (lf 860288693293219852))) (node (node (node (lf 565253) (lf 1098983323848310826) (lf 565253) (lf 565253)) (node (lf 16040452263) (lf 909824986633027634) (lf 16040452263) (lf 16040452263)) (lf 121510666272924) (lf 3457357)) (node (node (lf 112710479093893) (lf 134155384815696) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550600218) (lf 8560280153176907939914) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16040943787) (lf 112159850332176)) (node (node (lf 1237129) (lf 1044909887320621064) (lf 1237129) (lf 1237129)) (lf 15637995657) (lf 7852597305) (lf 112162668904506)) (node (node (lf 1269903) (lf 9002812830075578630164) (lf 1269903) (lf 1269903)) (lf 62127843434573) (lf 3318163) (lf 1099000914021089292))) (node (node (node (lf 10134560903) (lf 1004411580903374904) (lf 10134560903) (lf 10134560903)) (node (lf 1378164161762451474) (lf 1098979471933440056) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 942187) (lf 3490145)) (node (node (lf 11745222795) (lf 5460866824533992112136) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 1098993765584830546) (lf 68723839311931) (lf 68723839311931)) (lf 7584210991) (lf 8855419019271705673744)) (node (node (lf 6107389979) (lf 765688907835981836) (lf 6107389979) (lf 6107389979)) (lf 1053962173398221003) (lf 68727732084845) (lf 7600977398250670227520)) (node (node (lf 1319069) (lf 891794095449096212) (lf 1319069) (lf 1319069)) (lf 16242073746) (lf 3473693) (lf 122605479264276))) (node (node (node (lf 1122439) (lf 1004411581708681284) (lf 1122439) (lf 1122439)) (node (lf 16443187349) (lf 1044938474891575356) (lf 16443187349) (lf 16443187349)) (lf 893029) (lf 3309933)) (node (node (lf 720655664502898824) (lf 6789167505832317108232) (lf 720655664502898824) (lf 720655664502898824)) (lf 1564735) (lf 62129722695761) (lf 138548935098396)) (node (node (lf 51131384569869) (lf 7748515293456293724172) (lf 51131384569869) (lf 51131384569869)) (lf 51132727140421) (lf 1153060609606975676) (lf 1004411577682149384)) (node (node (lf 1324114368627269638) (lf 9002812839971183280166) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 1794139) (lf 3359023) (lf 882810541465698342)))) (node (node (node (node (lf 1204363) (lf 1004410480452206634) (lf 1204363) (lf 1204363)) (node (lf 128655344099466) (lf 882798992701292586) (lf 128655344099466) (lf 128655344099466)) (lf 1024093) (lf 3195205)) (node (node (lf 42332338626571) (lf 1004423676739420234) (lf 42332338626571) (lf 42332338626571)) (node (lf 4362543159) (lf 1044942872938086468) (lf 4362543159) (lf 4362543159)) (lf 15503777959) (lf 3383707)) (node (node (lf 1286293) (lf 7453367386077380771848) (lf 1286293) (lf 1286293)) (lf 15369609413) (lf 16309182643) (lf 112163071557696)) (node (node (lf 8117414157133615939724) (lf 990868891083964428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 120960037978252) (lf 17249050865) (lf 1004410478438940684))) (node (node (node (lf 10000375941) (lf 1004411580500721714) (lf 10000375941) (lf 10000375941)) (node (lf 16174817455) (lf 1044932977064804402) (lf 16174817455) (lf 16174817455)) (lf 138553297830044) (lf 3342673)) (node (node (lf 918820095555379338) (lf 122609640243282) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 138001394393259) (lf 990907372917112912) (lf 138001394393259) (lf 138001394393259)) (lf 1126030764498567338) (lf 102264245534736)) (node (node (lf 1319061) (lf 9002956938666584981512) (lf 1319061) (lf 1319061)) (lf 1908873) (lf 8389615707) (lf 138550948364346)) (node (node (lf 1564823) (lf 7453331363877431509012) (lf 1564823) (lf 1564823)) (lf 7583965261) (lf 3293449) (lf 1004396185324437524))) (node (node (node (lf 11208417415) (lf 990896933730746424) (lf 11208417415) (lf 11208417415)) (node (lf 12550824083) (lf 8560172059089269456956) (lf 12550824083) (lf 12550824083)) (lf 1990885) (lf 3195235)) (node (node (lf 13892968591) (lf 630578719991365640) (lf 13892968591) (lf 13892968591)) (lf 1423205656064114716) (lf 16175194343) (lf 102265050841116)) (node (node (lf 14698127515) (lf 828739302619283468) (lf 14698127515) (lf 14698127515)) (lf 1053962173398212746) (lf 68727329235005) (lf 8855419053356566134862)) (node (node (lf 1581217) (lf 9002920916466635718676) (lf 1581217) (lf 1581217)) (lf 7852499027) (lf 3490079) (lf 1004423673115541524))) (node (node (node (lf 1138699) (lf 1004418178778546244) (lf 1138699) (lf 1138699)) (node (lf 134152768077972) (lf 8117477227315245695044) (lf 134152768077972) (lf 134152768077972)) (lf 15638241477) (lf 3457393)) (node (node (lf 5570453523) (lf 7231925392399170682888) (lf 5570453523) (lf 5570453523)) (lf 516143) (lf 17248952553) (lf 8043699236229295472668)) (node (node (lf 85837127663780156267462668) (lf 9002893890470824935436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 51132727140365) (lf 210014909087806) (lf 1004418174752014344)) (node (node (lf 100067236438150) (lf 8117414160427787976742) (lf 100067236438150) (lf 100067236438150)) (lf 121510733439179) (lf 3195187) (lf 909832139229970470))))) (node (node (node (node (node (lf 90117) (lf 1004418176765280294) (lf 90117) (lf 90117)) (node (lf 32438747488267) (lf 882796793678037030) (lf 32438747488267) (lf 32438747488267)) (lf 9224371956933029675162) (lf 3391803)) (node (node (lf 5033517067) (lf 1098986074036666436) (lf 5033517067) (lf 5033517067)) (node (lf 30239992635415) (lf 990899676335702084) (lf 30239992635415) (lf 30239992635415)) (lf 7047274567) (lf 3375481)) (node (node (lf 12013723795) (lf 828737103596027912) (lf 12013723795) (lf 12013723795)) (lf 1581121) (lf 8255332403) (lf 1490998)) (node (node (lf 121508719730843) (lf 8560199054298754662412) (lf 121508719730843) (lf 121508719730843)) (lf 59929625468941) (lf 2105535) (lf 1099000913752653832))) (node (node (node (lf 73733) (lf 945860936517435434) (lf 73733) (lf 73733)) (node (lf 11142328850567594852390) (lf 93465736773674) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 6241755165) (lf 3211591)) (node (node (lf 9887797112474236461060) (lf 122609640030288) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1581241) (lf 1044943972181082182) (lf 1581241) (lf 1581241)) (lf 16175145189) (lf 85771570872336)) (node (node (lf 1499287) (lf 882780301003620360) (lf 1499287) (lf 1499287)) (lf 13893165191) (lf 1024117) (lf 113263388508236)) (node (node (lf 10551816850932691550222) (lf 7231871355800711905300) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 131405532717255) (lf 3187075) (lf 945860934504169484))) (node (node (node (lf 1006706695) (lf 1004423675128807474) (lf 1006706695) (lf 1006706695)) (node (lf 16107552912) (lf 882806687403638840) (lf 16107552912) (lf 16107552912)) (lf 193520221159456) (lf 3391835)) (node (node (lf 5301739535) (lf 122610311331932) (lf 5301739535) (lf 5301739535)) (node (lf 7010609527555859234970) (lf 120953527566416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13429788193594314408036) (lf 7084387473004291375120)) (node (node (lf 1319049) (lf 7748299120674179547148) (lf 1319049) (lf 1319049)) (lf 12175328513094859710474) (lf 16980599003) (lf 138552156323916)) (node (node (lf 1318945) (lf 7453367392674450538516) (lf 1318945) (lf 1318945)) (lf 745555) (lf 3326221) (lf 860290892853379092))) (node (node (node (lf 1188959098322862084) (lf 105015977574460) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416606357) (lf 990895278289190972) (lf 12416606357) (lf 12416606357)) (lf 1876069) (lf 3178857)) (node (node (lf 10035389081661512728588) (lf 666607517010395144) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 16980091067) (lf 16040911055) (lf 138548935098396)) (node (node (lf 14698373275) (lf 846753701128798220) (lf 14698373275) (lf 14698373275)) (lf 44535388921869) (lf 139105067245757) (lf 860278797419986952)) (node (node (lf 19596607492) (lf 1098959680724140052) (lf 19596607492) (lf 19596607492)) (lf 7852499013) (lf 3309861) (lf 1098983322371915796)))) (node (node (node (node (lf 155659) (lf 105014501408806) (lf 155659) (lf 155659)) (node (lf 1342130966965346314) (lf 909818389563260966) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 761947) (lf 3277117)) (node (node (lf 13624254603) (lf 1004418178912763974) (lf 13624254603) (lf 13624254603)) (node (lf 100617327796375) (lf 8117513256112264724548) (lf 100617327796375) (lf 100617327796375)) (lf 16577798375) (lf 3187075)) (node (node (lf 14161436819) (lf 9002839845076273135624) (lf 14161436819) (lf 14161436819)) (lf 12953559225) (lf 16846332147) (lf 1687630)) (node (node (lf 103914386137229) (lf 990868890010124300) (lf 103914386137229) (lf 103914386137229)) (lf 121509793849485) (lf 2056383) (lf 1004393985764278284))) (node (node (node (lf 4630618117) (lf 1044957720505810986) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 9002893911361545863218) (lf 11745452175) (lf 11745452175)) (lf 139103053766813) (lf 3195211)) (node (node (lf 86321394720901) (lf 127558314950736) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439015923739) (lf 1044946171204337738) (lf 32439015923739) (lf 32439015923739)) (lf 7315742763) (lf 9297861653864642740240)) (node (node (lf 12416376981) (lf 909801898767892488) (lf 12416376981) (lf 12416376981)) (lf 13356277897) (lf 16577880247) (lf 102266795671606)) (node (node (lf 1564833) (lf 765693305882492948) (lf 1564833) (lf 1564833)) (lf 1071978770998018190) (lf 3252619) (lf 105012756578316))) (node (node (node (lf 2617368583) (lf 1099000916571226162) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 990893079265935416) (lf 1466419) (lf 1466419)) (lf 942181) (lf 3408225)) (node (node (lf 9731956871) (lf 1099005867393450088) (lf 9731956871) (lf 9731956871)) (node (lf 9224227823600260169882) (lf 134148204101712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13429788193594314358860) (lf 8855355968876922372112)) (node (node (lf 1269787) (lf 6789149493632830849036) (lf 1269787) (lf 1269787)) (lf 113813212455051) (lf 16846250203) (lf 138553095848026)) (node (node (lf 4362346513) (lf 8560172037099036901396) (lf 4362346513) (lf 4362346513)) (lf 63228026183699) (lf 3293461) (lf 1004411578487455764))) (node (node (node (lf 145136608681988) (lf 105015977803836) (lf 145136608681988) (lf 145136608681988)) (node (lf 16443138197) (lf 8117513251714218213436) (lf 16443138197) (lf 16443138197)) (lf 860261) (lf 3178861)) (node (node (lf 88520417976457) (lf 6789149491433807593480) (lf 88520417976457) (lf 88520417976457)) (lf 139101174472861) (lf 1974385) (lf 113260167282716)) (node (node (lf 33537050976269) (lf 7305793435686459179020) (lf 33537050976269) (lf 33537050976269)) (lf 59929625469003) (lf 141304224522429) (lf 882780298319224840)) (node (node (lf 56628540203047) (lf 9003001981259928535060) (lf 56628540203047) (lf 56628540203047)) (lf 1531287651155066900) (lf 3162411) (lf 1004400584578973734)))) (node (node (node (node (lf 1204357) (lf 860290894329774122) (lf 1204357) (lf 1204357)) (node (lf 102266259726474) (lf 9002956955159259398182) (lf 102266259726474) (lf 102266259726474)) (lf 6241869853) (lf 3522881)) (node (node (lf 13624369291) (lf 1099000917913403462) (lf 13624369291) (lf 13624369291)) (node (lf 9076653869361651925142) (lf 8560280149878373056580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911015) (lf 3416479)) (node (node (lf 10537312403) (lf 8117414143935113560072) (lf 10537312403) (lf 10537312403)) (lf 9445602264933595545760) (lf 16577880243) (lf 112162400469046)) (node (node (lf 6936696433977169445004) (lf 8560235083095773691916) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 112713499443340) (lf 1958079) (lf 1004403881369075724))) (node (node (node (lf 9463472261) (lf 1099000916034355242) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 9002920932959310135346) (lf 131403384971407) (lf 131403384971407)) (lf 138553297944732) (lf 3359055)) (node (node (lf 702640716170477700) (lf 990907379560972370) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648939) (lf 990902975944425546) (lf 103916399648939) (lf 103916399648939)) (lf 16846250187) (lf 113259361976336)) (node (node (lf 1515671) (lf 74774039101448) (lf 1515671) (lf 1515671)) (lf 1908933) (lf 25233883240) (lf 113262180548666)) (node (node (lf 1564827) (lf 828743702544842772) (lf 1564827) (lf 1564827)) (lf 7583965263) (lf 3178761) (lf 860278798225293332))) (node (node (node (lf 11208302727) (lf 1004413779926663224) (lf 11208302727) (lf 11208302727)) (node (lf 1378164162030886930) (lf 945857084065988664) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1594336947366314084) (lf 3514795)) (node (node (lf 13892706443) (lf 6789032397843495747592) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 1044956067077619804) (lf 68723570860061) (lf 68723570860061)) (lf 7449927727) (lf 9298239956233342550032)) (node (node (lf 10537361555) (lf 801717704855011340) (lf 10537361555) (lf 10537361555)) (lf 981897982156300426) (lf 68727732019261) (lf 8855365009061525962828)) (node (node (lf 10805813393) (lf 909808493958610964) (lf 10805813393) (lf 10805813393)) (lf 133055538421906) (lf 3490077) (lf 945860935041040404))) (node (node (node (lf 9731907717) (lf 1004413780731969604) (lf 9731907717) (lf 9731907717)) (node (lf 16443220117) (lf 891820483728162884) (lf 16443220117) (lf 16443220117)) (lf 958565) (lf 3342701)) (node (node (lf 1204243) (lf 6936741458422261956616) (lf 1204243) (lf 1204243)) (lf 532543) (lf 1657386792662171728) (lf 7600923335263932383260)) (node (node (lf 85837127537679366701088780) (lf 8117450174931155845132) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 59928820162629) (lf 1153060609606779068) (lf 1004413776705437704)) (node (node (lf 1324114369164140550) (lf 7231952430489609371686) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 51133398278219) (lf 3440943) (lf 1004410480183771174)))) (node (node (node (node (lf 80273610948740) (lf 1004411579963850794) (lf 80273610948740) (lf 80273610948740)) (node (lf 1053944579064422538) (lf 909820588586516522) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 761885) (lf 3227973)) (node (node (lf 42333143965709) (lf 1044957722653294666) (lf 42333143965709) (lf 42333143965709)) (node (lf 171528109367350) (lf 9003056050843736145988) (lf 171528109367350) (lf 171528109367350)) (lf 1908841) (lf 3408255)) (node (node (lf 1220741) (lf 882780299124572168) (lf 1220741) (lf 1220741)) (lf 125358017388676) (lf 9224480056519836713138) (lf 113262583201856)) (node (node (lf 8117414155484147122316) (lf 1044912086612508684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1695823) (lf 17249050817) (lf 891817738975625228))) (node (node (node (lf 13221601413) (lf 909832140035276850) (lf 13221601413) (lf 13221601413)) (node (lf 16174669969) (lf 1098976173398556722) (lf 16174669969) (lf 16174669969)) (lf 1827035) (lf 3424597)) (node (node (lf 918820095354028164) (lf 1098993770618060882) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 102816351084699) (lf 1044950569250865232) (lf 102816351084699) (lf 102816351084699)) (lf 68727060930667) (lf 105562780467216)) (node (node (lf 12416360585) (lf 6936642381429482881036) (lf 12416360585) (lf 12416360585)) (lf 127556637982856) (lf 8389615675) (lf 112163071557696)) (node (node (lf 1826967) (lf 846758099175309332) (lf 1826967) (lf 1826967)) (lf 5436448785) (lf 3326217) (lf 860285395295158292))) (node (node (node (lf 13355901063) (lf 122607895412792) (lf 13355901063) (lf 13355901063)) (node (lf 16308986035) (lf 882808888305942588) (lf 16308986035) (lf 16308986035)) (lf 1925351) (lf 3228003)) (node (node (lf 7600842263877932630150) (lf 8559919828922833928200) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1423205656265465884) (lf 16175194319) (lf 105563585773596)) (node (node (lf 12550627475) (lf 8117396131735627300876) (lf 12550627475) (lf 12550627475)) (lf 1679437) (lf 68726792364093) (lf 860264503768612872)) (node (node (lf 12953329809) (lf 945837291111841812) (lf 12953329809) (lf 12953329809)) (lf 6241804309) (lf 3178789) (lf 1044940126843371540))) (node (node (node (lf 2885787659) (lf 1004423676336767044) (lf 2885787659) (lf 2885787659)) (node (lf 134153036513428) (lf 8560199085085080240196) (lf 134153036513428) (lf 134153036513428)) (lf 16443547845) (lf 3482023)) (node (node (lf 10134659219) (lf 801715505831755784) (lf 10134659219) (lf 10134659219)) (lf 1581247) (lf 140753663541480) (lf 9298077833243826683932)) (node (node (lf 86322065875085) (lf 891789697402585100) (lf 86322065875085) (lf 86322065875085)) (lf 59928820162573) (lf 2105595) (lf 1004423672310235144)) (node (node (lf 126456052433063) (lf 882796791798988838) (lf 126456052433063) (lf 126456052433063)) (lf 138003542139083) (lf 3227955) (lf 1004413778718703654))))) (node (node (node (node (node (lf 155653) (lf 990896932522786854) (lf 155653) (lf 155653)) (node (lf 1342104577880973322) (lf 9002893904764476096550) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 9224371956933029609626) (lf 3522875)) (node (node (lf 9597722763) (lf 1099000917779185732) (lf 9597722763) (lf 9597722763)) (node (lf 101717107957927) (lf 1044942872669454404) (lf 101717107957927) (lf 101717107957927)) (lf 7047274535) (lf 3424633)) (node (node (lf 14161207443) (lf 7748461248061741924360) (lf 14161207443) (lf 14161207443)) (lf 1441187619047702584) (lf 7718199347) (lf 1523770)) (node (node (lf 88521223348365) (lf 909804097791148044) (lf 88521223348365) (lf 88521223348365)) (lf 100344827939109294114947084) (lf 2056439) (lf 860268902083624972))) (node (node (node (lf 4630585349) (lf 1004418177033715754) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 1098971775352045610) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 8389369885) (lf 3293511)) (node (node (lf 86321394720907) (lf 120952453726271) (lf 86321394720907) (lf 86321394720907)) (node (lf 1531963) (lf 108858899562566) (lf 1531963) (lf 1531963)) (lf 131957033582820) (lf 6862891436130552741904)) (node (node (lf 12282159251) (lf 9002893888271801679880) (lf 12282159251) (lf 12282159251)) (lf 126457663250566) (lf 16980549875) (lf 131955086458956)) (node (node (lf 1319067) (lf 7748380189865518874644) (lf 1319067) (lf 1319067)) (lf 1071978770998051014) (lf 3195139) (lf 1004418175020449804))) (node (node (node (lf 1543577607) (lf 105015306715186) (lf 1543577607) (lf 1543577607)) (node (lf 131954281660560) (lf 8117450199120411656248) (lf 131954281660560) (lf 131954281660560)) (lf 23622975520) (lf 3490139)) (node (node (lf 3154239495) (lf 1098999268176199772) (lf 3154239495) (lf 3154239495)) (node (lf 9224227824150620029098) (lf 1098999263142838352) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13429734148749317144652) (lf 9297996761853464100880)) (node (node (lf 1515681) (lf 8559955859918876213260) (lf 1515681) (lf 1515681)) (lf 12175328519691929477130) (lf 16980598971) (lf 119860592590926)) (node (node (lf 2214830097) (lf 882786896194338836) (lf 2214830097) (lf 2214830097)) (lf 942163) (lf 3375377) (lf 882810540257738772))) (node (node (node (lf 1188959098322862084) (lf 945860937725395004) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16443187379) (lf 1044938474622943292) (lf 16443187379) (lf 16443187379)) (lf 7315726437) (lf 3211625)) (node (node (lf 10035389081661512728584) (lf 7748299118475156291592) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 139100906021021) (lf 16040911023) (lf 100066027552796)) (node (node (lf 8043618171440365453450) (lf 8117414146134136815628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 51132458688581) (lf 139105067049149) (lf 1004393985495842824)) (node (node (lf 19596607492) (lf 8117513229723985657876) (lf 19596607492) (lf 19596607492)) (lf 6241689621) (lf 3326245) (lf 1099000914557960212)))) (node (node (node (node (lf 1161938600137375748) (lf 122606687453222) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 102816082649227) (lf 1044926379995037734) (lf 102816082649227) (lf 102816082649227)) (lf 6241869901) (lf 3350935)) (node (node (lf 11476787339) (lf 1004423676470984774) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 8560235113882099269700) (lf 135801968418983) (lf 135801968418983)) (lf 15638257863) (lf 3219847)) (node (node (lf 7748434236364146507923) (lf 7231970428395444469768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953559201) (lf 16443662547) (lf 1785946)) (node (node (lf 121506572181645) (lf 1044912086343876620) (lf 121506572181645) (lf 121506572181645)) (lf 121509793800333) (lf 2023663) (lf 860280996711710732))) (node (node (node (lf 172037) (lf 105014769844266) (lf 172037) (lf 172037)) (node (lf 16040452267) (lf 891810588123512882) (lf 16040452267) (lf 16040452267)) (lf 139103053652125) (lf 3244363)) (node (node (lf 112709673787525) (lf 14966161488) (lf 112709673787525) (lf 112709673787525)) (node (lf 67623924949035) (lf 111057922818122) (lf 67623924949035) (lf 67623924949035)) (lf 7181262891) (lf 1179664)) (node (node (lf 1237141) (lf 945830694042075144) (lf 1237141) (lf 1237141)) (lf 1908935) (lf 16577781943) (lf 105565330604086)) (node (node (lf 1826977) (lf 9002776801278559600660) (lf 1826977) (lf 1826977)) (lf 8781650092016033906830) (lf 3285391) (lf 122604942622732))) (node (node (node (lf 4765048839) (lf 882810542673657912) (lf 4765048839) (lf 4765048839)) (node (lf 1378133375436873746) (lf 1044936275599687736) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 876647) (lf 3440993)) (node (node (lf 11745239183) (lf 134153237332076) (lf 11745239183) (lf 11745239183)) (node (lf 1548349) (lf 9003002015344788996178) (lf 1548349) (lf 1548349)) (lf 1957999) (lf 8043708236831480463376)) (node (node (lf 3959660571) (lf 747674509326467084) (lf 3959660571) (lf 3959660571)) (lf 129207314784459) (lf 16846119099) (lf 138554572243056)) (node (node (lf 270353) (lf 882786898073387028) (lf 270353) (lf 270353)) (lf 16242131155) (lf 3375389) (lf 909832138022010900))) (node (node (node (lf 9731907719) (lf 1098983325056270396) (lf 9731907719) (lf 9731907719)) (node (lf 12685090965) (lf 990895279363031100) (lf 12685090965) (lf 12685090965)) (lf 7852630117) (lf 3195245)) (node (node (lf 9731940489) (lf 6936723444023752441864) (lf 9731940489) (lf 9731940489)) (lf 16980091037) (lf 62129856946281) (lf 119857237147676)) (node (node (lf 51129237020685) (lf 7453367388276404027404) (lf 51129237020685) (lf 51129237020685)) (lf 51132458688525) (lf 139104664395965) (lf 882810539452432392)) (node (node (lf 56628540137479) (lf 9003056024455457079316) (lf 56628540137479) (lf 56628540137479)) (lf 22951903254) (lf 3244331) (lf 1004403883113906214)))) (node (node (node (node (lf 1138823) (lf 1004406082405629994) (lf 1138823) (lf 1138823)) (node (lf 128655344124075) (lf 9002812842170206535722) (lf 128655344124075) (lf 128655344124075)) (lf 68725718605853) (lf 3547567)) (node (node (lf 13624500363) (lf 122609103142986) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 990899677409542212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16577781959) (lf 3506557)) (node (node (lf 1220755) (lf 8560136001704948105224) (lf 1220755) (lf 1220755)) (lf 1613893) (lf 16846315731) (lf 105565599039546)) (node (node (lf 8117288054694580748428) (lf 9002956940865608237068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 120960038027404) (lf 1827007) (lf 860290892316508172))) (node (node (node (lf 10000343173) (lf 882810542271004722) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 945853783786258482) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1135028616763637916) (lf 3457359)) (node (node (lf 7526974222789667537028) (lf 1004423677276291154) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 138001394393267) (lf 9003056054142271029322) (lf 138001394393267) (lf 138001394393267)) (lf 16846250155) (lf 131951059927056)) (node (node (lf 10805747849) (lf 1098953083654373384) (lf 10805747849) (lf 10805747849)) (lf 1613961) (lf 25233883192) (lf 119859250413626)) (node (node (lf 1826971) (lf 7231970434992514236436) (lf 1826971) (lf 1826971)) (lf 5436465169) (lf 3211529) (lf 1004393986301149204))) (node (node (node (lf 11208351879) (lf 122607895183416) (lf 11208351879) (lf 11208351879)) (node (lf 12550856883) (lf 882808886426894396) (lf 12550856883) (lf 12550856883)) (lf 1892581) (lf 3539297)) (node (node (lf 11745222791) (lf 6936606350433440595976) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311901) (lf 1098999263142969436) (lf 68723839311901) (lf 68723839311901)) (lf 7449731119) (lf 1277980)) (node (node (lf 10537361547) (lf 9002812825677532119052) (lf 10537361547) (lf 10537361547)) (lf 1053955576194228362) (lf 68727329366109) (lf 8855419052257054507084)) (node (node (lf 12953329821) (lf 8560199058696801173524) (lf 12953329821) (lf 12953329821)) (lf 133055538421906) (lf 3522845) (lf 1004418175557320724))) (node (node (node (lf 1122437) (lf 107757508788287) (lf 1122437) (lf 1122437)) (node (lf 103366442500244) (lf 891820485607211076) (lf 103366442500244) (lf 103366442500244)) (lf 827461) (lf 3285391)) (node (node (lf 3422724115) (lf 7231889363602151653384) (lf 3422724115) (lf 3422724115)) (lf 516155) (lf 1657386792662138960) (lf 8043645193033766928412)) (node (node (lf 85837127663781805736280084) (lf 8560172032700990390284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 44535388872717) (lf 1139548161054572732) (lf 122604673957896)) (node (node (lf 100617059360903) (lf 828753596270444582) (lf 100617059360903) (lf 100617059360903)) (lf 12765696388745191374874) (lf 3522863) (lf 891817740720455718)))) (node (node (node (node (lf 1089541) (lf 909832139498405930) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 8560199070791429079082) (lf 1433647) (lf 1433647)) (lf 8389369933) (lf 3293509)) (node (node (lf 9887580933094851559428) (lf 122609103372362) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953526455) (lf 1098986069003436100) (lf 12953526455) (lf 12953526455)) (lf 7584161895) (lf 3441023)) (node (node (lf 450583) (lf 7748515291257270468616) (lf 450583) (lf 450583)) (lf 1630279) (lf 2007157) (lf 119859653066816)) (node (node (lf 8117414157133615890572) (lf 9003056020057410568204) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 44535523139655) (lf 17248952513) (lf 1004411577950584844))) (node (node (node (lf 13221666949) (lf 105015306485810) (lf 13221666949) (lf 13221666949)) (node (lf 16174817425) (lf 9003056040948131495986) (lf 16174817425) (lf 16174817425)) (lf 1827023) (lf 3408215)) (node (node (lf 918820095555379332) (lf 1099000918718709842) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 138001260109995) (lf 115455969345616) (lf 138001260109995) (lf 138001260109995)) (lf 62129722712141) (lf 113259361976336)) (node (node (lf 1220745) (lf 7231790286609372577804) (lf 1220745) (lf 1220745)) (lf 1663051) (lf 8255135803) (lf 113262583201856)) (node (node (lf 1564815) (lf 8117414150532183326740) (lf 1564815) (lf 1564815)) (lf 7583965201) (lf 3178765) (lf 1004400583371014164))) (node (node (node (lf 13356032135) (lf 1099000916973879352) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 891816085681651772) (lf 16308920467) (lf 16308920467)) (lf 1990887) (lf 3260771)) (node (node (lf 1187857) (lf 630578721870413832) (lf 1187857) (lf 1187857)) (lf 12953559227) (lf 16175194287) (lf 113260167282716)) (node (node (lf 14698111123) (lf 8560117989505461846028) (lf 14698111123) (lf 14698111123)) (lf 44535388921925) (lf 14020088513050675216444) (lf 1004379691844468744)) (node (node (lf 2392068) (lf 990873288056635412) (lf 2392068) (lf 2392068)) (lf 7852417093) (lf 3195173) (lf 1044957719029415956))) (node (node (node (lf 5033271307) (lf 1044957722250641476) (lf 5033271307) (lf 5033271307)) (node (lf 134153036562580) (lf 909834884116725828) (lf 134153036562580) (lf 134153036562580)) (lf 134155989721284) (lf 3506545)) (node (node (lf 10403094675) (lf 9002812823478508863496) (lf 10403094675) (lf 10403094675)) (lf 1564859) (lf 1990771) (lf 8043708243428550230044)) (node (node (lf 121506572230805) (lf 8560181039900245147660) (lf 121506572230805) (lf 121506572230805)) (lf 59929625468997) (lf 2105591) (lf 1044957718224109576)) (node (node (lf 126455515504774) (lf 7748515307749944885286) (lf 126455515504774) (lf 126455515504774)) (lf 121510733373595) (lf 3277107) (lf 105014501179430))))) (node (node (node (node (node (lf 90119) (lf 1004423674323501094) (lf 90119) (lf 90119)) (node (lf 1342130966965370923) (lf 891803991053746214) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 9224371956382669815962) (lf 3178813)) (node (node (lf 10403029131) (lf 1004413780866187334) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957911) (lf 107759387934788) (lf 101717107957911) (lf 101717107957911)) (lf 6912794663) (lf 3449251)) (node (node (lf 12013756563) (lf 8560117987306438590472) (lf 12013756563) (lf 12013756563)) (lf 1441187619047702560) (lf 13651140117478999998514) (lf 1572928)) (node (node (lf 103914654638221) (lf 9002920912068589207564) (lf 103914654638221) (lf 103914654638221)) (lf 121509793849541) (lf 2056431) (lf 1004384090159480844))) (node (node (node (lf 1409392645) (lf 990896932791222314) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 882803388868755506) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 139103053766861) (lf 3342663)) (node (node (lf 112709673787531) (lf 122610311200848) (lf 112709673787531) (lf 112709673787531)) (node (lf 33539064487979) (lf 1098987168514834502) (lf 33539064487979) (lf 33539064487979)) (lf 1925227) (lf 7084252365015470014480)) (node (node (lf 12282159239) (lf 891787498379329544) (lf 12282159239) (lf 12282159239)) (lf 1630405) (lf 16980549861) (lf 131955220676686)) (node (node (lf 1319063) (lf 9002758786880050085908) (lf 1319063) (lf 1319063)) (lf 999912930287337614) (lf 3219847) (lf 1004423672578670604))) (node (node (node (lf 2617319431) (lf 122607492759602) (lf 2617319431) (lf 2617319431)) (node (lf 131954281660560) (lf 8560172056890246201400) (lf 131954281660560) (lf 131954281660560)) (lf 843877) (lf 3318163)) (node (node (lf 5301985295) (lf 1099000919389798492) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029082) (lf 127550597431376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13429788193594314408012) (lf 9298023783451228373008)) (node (node (lf 1515657) (lf 666609717912698892) (lf 1515657) (lf 1515657)) (lf 120410416455883) (lf 16846315739) (lf 131955220676686)) (node (node (lf 4362346525) (lf 7748515297854340235284) (lf 4362346525) (lf 4362346525)) (lf 7718264915) (lf 3457297) (lf 1004410478975811604))) (node (node (node (lf 1188959098322862084) (lf 1044940129527726140) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12685041813) (lf 103361341423676) (lf 12685041813) (lf 12685041813)) (lf 7852597349) (lf 3309929)) (node (node (lf 10035389081661512712200) (lf 8117233999950018412552) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 12953559197) (lf 16040714415) (lf 105563585773596)) (node (node (lf 1286173) (lf 8560136003903971360780) (lf 1286173) (lf 1286173)) (lf 59928551710789) (lf 141304224719069) (lf 1004396184519131144)) (node (node (lf 1368103) (lf 9002956945263654748180) (lf 1368103) (lf 1368103)) (lf 7852498965) (lf 3162407) (lf 860280998456541222)))) (node (node (node (node (lf 1106053) (lf 1098983323579875366) (lf 1106053) (lf 1106053)) (node (lf 129205167055019) (lf 91266713518118) (lf 129205167055019) (lf 129205167055019)) (lf 8389369947) (lf 3473729)) (node (node (lf 13624270987) (lf 1044957722384859206) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418967) (lf 945863681135755332) (lf 135801968418967) (lf 135801968418967)) (lf 15638257831) (lf 3375485)) (node (node (lf 1220629) (lf 7305757404690416893960) (lf 1220629) (lf 1220629)) (lf 17248559293) (lf 16443662515) (lf 1966192)) (node (node (lf 121508719730837) (lf 76973062357004) (lf 121508719730837) (lf 121508719730837)) (lf 120960038027460) (lf 2023647) (lf 860285394758287372))) (node (node (node (lf 4630683653) (lf 122606955888682) (lf 4630683653) (lf 4630683653)) (node (lf 11745419407) (lf 9002902918560800620594) (lf 11745419407) (lf 11745419407)) (lf 138553297944780) (lf 3293515)) (node (node (lf 112710479126669) (lf 134153237332048) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550665754) (lf 1098989367538090058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040943819) (lf 105562780467216)) (node (node (lf 12416376969) (lf 990866690986868744) (lf 12416376969) (lf 12416376969)) (lf 1630345) (lf 135805928259766) (lf 105565599039546)) (node (node (lf 1269911) (lf 801722102901522452) (lf 1269911) (lf 1269911)) (lf 5436465229) (lf 3293443) (lf 1098983321835044876))) (node (node (node (lf 9597689991) (lf 1004410481391730744) (lf 9597689991) (lf 9597689991)) (node (lf 1378164162030911539) (lf 101162318168120) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 942183) (lf 3473761)) (node (node (lf 13892722831) (lf 134155384815724) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 9003056058540317540434) (lf 35738222026781) (lf 35738222026781)) (lf 7584211023) (lf 8855364976076177129488)) (node (node (lf 6107144219) (lf 747674511205515276) (lf 6107144219) (lf 6107144219)) (lf 129207314800843) (lf 2072701) (lf 7084387489496965791790)) (node (node (lf 532513) (lf 9002893894868871446548) (lf 532513) (lf 532513)) (lf 14631461010) (lf 3391773) (lf 1004413777510744084))) (node (node (node (lf 9731907719) (lf 891820491177246788) (lf 9731907719) (lf 9731907719)) (node (lf 16443220153) (lf 9003002003250161090620) (lf 16443220153) (lf 16443220153)) (lf 7315693637) (lf 3244397)) (node (node (lf 10805715085) (lf 747672310303211528) (lf 10805715085) (lf 10805715085)) (lf 1135012671898730652) (lf 62129856946257) (lf 131951865233436)) (node (node (lf 51131384569877) (lf 882782498147827724) (lf 51131384569877) (lf 51131384569877)) (lf 59928551710733) (lf 1153060609606975708) (lf 1004410478170505224)) (node (node (lf 1324114369164197927) (lf 1098959680724369428) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 22951804950) (lf 3309867) (lf 860290894061338662)))) (node (node (node (node (lf 1204359) (lf 882810541734133802) (lf 1204359) (lf 1204359)) (node (lf 128654538793098) (lf 882798990822244394) (lf 128654538793098) (lf 128654538793098)) (lf 761933) (lf 3178821)) (node (node (lf 1155085) (lf 1004418179181199434) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 9003002007648207601732) (lf 1515577) (lf 1515577)) (lf 16577781927) (lf 3359103)) (node (node (lf 10537312389) (lf 846751503984590856) (lf 10537312389) (lf 10537312389)) (lf 1459221259950268420) (lf 16846315699) (lf 119859250413626)) (node (node (lf 8117414157133615939732) (lf 8560280119092047478796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 990904631520952460) (lf 9445859000902036996286) (lf 882810539720867852))) (node (node (node (lf 13221568645) (lf 1004410480989077554) (lf 13221568645) (lf 13221568645)) (node (lf 12953444497) (lf 990889780731052082) (lf 12953444497) (lf 12953444497)) (lf 1135028616763637916) (lf 3211601)) (node (node (lf 918813498284261508) (lf 1044957723190165586) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399583387) (lf 1098989367538319434) (lf 103916399583387) (lf 103916399583387)) (lf 15772246187) (lf 138548129792016)) (node (node (lf 12416458901) (lf 8117513223126915891208) (lf 12416458901) (lf 12416458901)) (lf 15637979273) (lf 8389615731) (lf 131953878499386)) (node (node (lf 1237135) (lf 7305757411287486660628) (lf 1237135) (lf 1237135)) (lf 62127843434513) (lf 3227913) (lf 860280997248581652))) (node (node (node (lf 13355835527) (lf 1004418177973239864) (lf 13355835527) (lf 13355835527)) (node (lf 12282388627) (lf 8117450201319434911804) (lf 12282388627) (lf 12282388627)) (lf 1925349) (lf 3162467)) (node (node (lf 13892706439) (lf 7231754255613330292744) (lf 13892706439) (lf 13892706439)) (node (lf 1423205656265465914) (lf 1099005860212736104) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 16175194347) (lf 100066027552796)) (node (node (lf 12550643867) (lf 7231952416195958210572) (lf 12550643867) (lf 12550643867)) (lf 1053962173263995018) (lf 68727329366077) (lf 9298239989218691383372)) (node (node (lf 1319057) (lf 909808495837659156) (lf 1319057) (lf 1319057)) (lf 6241804357) (lf 3359007) (lf 990896931314827284))) (node (node (node (lf 1187977) (lf 122608700489796) (lf 1187977) (lf 1187977)) (node (lf 134153036562610) (lf 909834882237677636) (lf 134153036562610) (lf 134153036562610)) (lf 16443580645) (lf 3375473)) (node (node (lf 5570207763) (lf 765686708812726280) (lf 5570207763) (lf 5570207763)) (lf 516151) (lf 16175194345) (lf 8855301932278463594524)) (node (node (lf 85837127663781805736280076) (lf 882782500026875916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 59929625501773) (lf 1153060609204125884) (lf 945860934235734024)) (node (node (lf 127005338427527) (lf 846767994779959334) (lf 127005338427527) (lf 127005338427527)) (lf 12765696388194831515674) (lf 3162419) (lf 1004411579695415334)))) (node (node (node (node (lf 872488965) (lf 105014769614890) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 990885382684540970) (lf 25841409253391) (lf 25841409253391)) (lf 6241755165) (lf 3342661)) (node (node (lf 9887797105876965343236) (lf 1098989372571549770) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515703) (lf 909835981749305414) (lf 1515703) (lf 1515703)) (lf 1621357445551800420) (lf 3506559)) (node (node (lf 1237139) (lf 8117450172732132589576) (lf 1237139) (lf 1237139)) (lf 1468229558850871302) (lf 8389566579) (lf 131954281152576)) (node (node (lf 270359) (lf 1098955282677858316) (lf 270359) (lf 270359)) (lf 12322920481182758551566) (lf 141304157569216) (lf 909832137485139980))) (node (node (node (lf 882786900221427845) (lf 945860937054306354) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12886327440) (lf 1098976173398786098) (lf 12886327440) (lf 12886327440)) (lf 23623073872) (lf 3424599)) (node (node (lf 1171471) (lf 1044956072647655516) (lf 1171471) (lf 1171471)) (node (lf 138001260109979) (lf 1098993765584617552) (lf 138001260109979) (lf 138001260109979)) (lf 68727060930637) (lf 131951059927056)) (node (node (lf 1515669) (lf 7453151215494289850380) (lf 1515669) (lf 1515669)) (lf 50033081294923) (lf 16980599027) (lf 138551351017536)) (node (node (lf 1826959) (lf 8560136008302017871892) (lf 1826959) (lf 1826959)) (lf 12396716465226540220432) (lf 3244301) (lf 860288693830090772))) (node (node (node (lf 7305658333200028598407) (lf 882810542942093372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089973376620322962) (lf 8560199080687033729084) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1990891) (lf 3309923)) (node (node (lf 44531361882121) (lf 6936642379230459625480) (lf 44531361882121) (lf 44531361882121)) (lf 106115557187741) (lf 16040943823) (lf 119857237147676)) (node (node (lf 12550627467) (lf 828739304498331660) (lf 12550627467) (lf 12550627467)) (lf 51132727140427) (lf 14020088513050138345532) (lf 860268901815189512)) (node (node (lf 2392164) (lf 1044916484390387732) (lf 2392164) (lf 2392164)) (lf 5570600981) (lf 3227941) (lf 105013293449236))) (node (node (node (lf 2885804043) (lf 107764958199876) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 9002920942854914785348) (lf 1499191) (lf 1499191)) (lf 1892455) (lf 3424627)) (node (node (lf 12013707411) (lf 7231952413996934955016) (lf 12013707411) (lf 12013707411)) (lf 1564855) (lf 7852679251) (lf 9298140883638609985564)) (node (node (lf 103914386186381) (lf 909804095912099852) (lf 103914386186381) (lf 103914386186381)) (lf 51132458639373) (lf 2105583) (lf 122604674187272)) (node (node (lf 126456052375686) (lf 8117450189224807006246) (lf 126456052375686) (lf 126456052375686)) (lf 9224371956933029675210) (lf 3277113) (lf 122606687223846))))))
set_option maxRecDepth 524288 in
private def p19934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x672329c08315dd0be617c8b7c8c8f12b45b14645805a2c0a30ac361169103ae01980ea86130bcc184422585f20892113c2f9044d088e17c8222860b0bcc18246138c2a184a302c6150c0917d630a85f48347194c0d145d38ca6174a306c6530c89172632985c88bcb18342f245c38c1a170a2ddc60d0b750036323800c8b83191c2e046798cf619e231ac67b0c69141e34385068c771a1c31d463f8d0e18fa33ac6930d21190e34986428c071a4c301465d8d321972319c6990c65180634c86008c1719d430545ff8cea17fa316c6810c59182634086088b7f1a042df46378d1a18da32bc68b0cad168634585a08af31a842bc467f8d3615e2330c69f0af1197e34e85788cbb1a5c2bc45078cfe141a229c65d08a5196e32d84528cb3196422946578cae114a2ecc66108a516be32f8452834717640d1400d8b5e00322d4c5a9001916962d2800c8b4316840064bc5807a0c6a157c2f5055d0ac617a82b09787073c2204bb785fa2eda5c2c2fb17092e4e2c38b92970f0bf45c34b7f85462dfa5bac4ad16e90f5628c83d4978311c458f4b0780762c1a11ac30104690eb621e83ac87ff10ec1ff43a7887a0e9a1d2c43d07490eae21e83aa852b0bfc14a42cb85fa0b2a162c2fd05890b0e17e82c285230bfc148429385fe0a4a189c2fb06252b7e26d8ade880f10ec20344038876100a200c43b0801101621d8404977f00f431749a780aa07024d1c9a3134d2ef61158bbb811a085a5abc05501aa07f24fec05d09320c9206ac0d501a2006a4d2c3b916ad268e4d189a507d227f24d1c3e107ba268a546c41b174d2a2e1f08a8a8c830fa41f08a8c833f05441e186410c861a6434986490c7a11040cf83ec8bab106c5d781c90caa05d430a85d4974f073c5d3415182a214f41fac3c307e92ee60eb8148976f15141624bb589b2135c2304bb385fe048c1484bb1888214ce29986858c9a1a1c3424baf8392106c2204bad891e1292566c23109ee09024c3c3670702261a54bc9eb152e0f7c5664ba98afa16142b74a138a322ea24d3c9a714260f7c5024bab8fca22f41ef88849753042c1e84ba788822cec1834ba5896e11825d1c03915e12c1601d8b04858f0bf41634ba1834a06bc0a44b9f870e0c6a5cec1ad037605225cdcb8b173307440d78196972f04041e94b9584be006c106815f05912e4e2bf85729723014c0ff4b8f88760f325c6c4970926165a5c5c1d102912e2608083d0970f1514163419d8b3206725c2c59b0625199e03486670b73191c2dc4b8382460a525c0c48f03f52dfe17d81d905d20c4a5bec0c1044d0b2617e82c896f70bf42a282c889cb12dc04a821889c31394270846096f301ec105498193022de44b9836713312de64c08b7906ca25da5bcc36b130326144c0837d12d916f657985bc95df12b45778b7496ef0db41b48a9496eb020c105461d8c8e18722e5c6470b952dce27c84f70b2d2b8624c8ae096e30c5c25f849e96df0dcc237831696db01ec3374b6b88da155c2644b6988e212ac03d8b1f04122d9e57985da96cb10f41924b63810608222fbc68b0bed2d8606780f096bf11cc2388a9c87ab042c1ea4b5d804a0c5c03285b50c312ce61798b3896b7009418b4b5981160d4a5abc3bd07661b222f8c6990be12d560d581bd01e105ce221817316a7192c2e7c6930b9d14fe2a0853f08c102f62088740817302e400880bc96a3022c1aa4b4f92fe2a1c5a48a7692ff25fc1b48367131d25fe556838112fd2d3648d893306ce24a25a5c47709492d261b7836712dd0ea621e80d907512d1e0458356968b246c499838111b12d0e5a18a8706fe263a5a1c37d070625ba5a0c98b15860e045414b3f839e2ce459ec44316771844328c6530ca12ce60e78308966f00e407d801a833b135c2cb419b833606940ce4b2188a62c842644b3588d6078a599c1d701e12cc60f08b2f80ce179e2ee85b58d1a16d22d1c5a30bce07c2596c04900d12cae0b383f10a9e10da594c5450b2d2c9e2cc856e964b2c442ef4b238aaa0e0c264466f803e0dec06f809e8b57186c27885ab0cde1312590c66b0d16195a58fc02903c92c7625484c4963700cc07680b6963312ac2624b17816605ec0c281c0962b0c5c2648b138c362c46340866e961f087406e84eb048503ae0c380eb016517ae58785ea8c5318a4587c68b0c2d2c360b680a0961718a434585da961304d409481c0960f1164582c38d06352c0e23981e48baf07240d184410bae1a643244af1811202ca265c36115e1131e2658449098d2c06254836b09912bfe25b809506a92bd6226849e800b001457e40fd811208a410b40fb81fa03ec0e0457795ea179a1d4c4e7075115d62ba857b0aed2bc60018af095fb14041284afb82460a7c0a44af9887a0ea2312c6470c4919de2bc84f50d2e1a6433b4af78d1618a2310c5a30c412bd634586628c6319ec3184af38d1617aa315c6230c55199625582088bfb0004241831e8b4f169c33245ad8b5a17f2311c5a70c452bc625483428bd317a434685f895df0d0c2d885ee95db1324575c6290d1619aa574c68d0bd118be23d831a8b6316c43174ae78d16179a2f6c6810bd92b9632785c78cf6171a092c127024a006a571c121023e006a570c05d03fd2b7e21d834707510c1e179830695bb06a40d8819895b7015402c81c095b3008c016802911a1) (ReplayFast.packedGroup 6 0x30ae405835b0fd21fc40de880518561e241c487f90fde30b623881e5164a2c023f7c1bd100a028c3d985550fdd30ae60f8471037a201405187b31782177c58884c90d021fbe2ad87ee901f0c0417d823e8fd306f44028c2b0e5106f60de87f108ea00c40f285e30c3a1fa418b47ef8fde09cc40747e9837a1fc43f487fd01461ecc1ba835d0f121fe401c818d164506f63f487fd01461ecc2c981bd178a115c4058c2d06f60d843c487f916a20c9c1d54c2d8ffa028c3d9880b0fd2108c40484f1183e2f142318c19898a19cc2f281de8fd31ff41ad87e90fe20e1c1c6880b0ff21e242388c1f00522f0403e88018bb6178c2ef8af70b822c441a1809f076e13123f4c35b0e5311d401884d383ca178c30e8316884711e45e242ad80fa178c2e080a081471ff4051880f0846202c60f845707ce201415684d31012177c58883e1100211cc27884c506b60dec1b087890ff2112e1fc8b468847028c40783e7100a0fa43f882ad0bc616e40168b051831028e394802d021e06e40d580a3100a0f943f88335055a178c2e5811102de1fbc137814881471ca401680a3055a176c2f185f70b9604446188c2d04de09943f787e9059e0b54129844b09fa108c2944c3188f61fc440582ad0bc618740168b6f0ff930b60878c2d0fe20f7c400850d044609d42b68528985f020c2568344985b0ab42f185b9005a304c60cc3350f1230643b142ad805a0ab40f24c2b86fa202a614c19105fa0bec60ac56d05dd304e23d8b0498070b4c39740a38146164c2c187e786020bec60945f5837206ac0a440a381460ab6238880a8147028c01682fb03ca178430585f5101e11dc3f382ad08460b6c3f782ed0dcd108e01681e50bbe2c4421187ef02d605bc3c48805160a202c3f88c1f09920dcc3fe44238ada202c4028c1f084613223f3c54f055b028c2fa82ad101d1d3e2868528855b11dc294850d10020f7c156472981ee03d440082230fd117d605184d387d20ab619987f084470bf417f810b8216146412f417980760c6a051c7b31016028c139880f08e60ab40bc82230f110ab6139880f05fa0bec2a7855505de063c40241798f66202c60f80a304ce1fa4139880f0a020b342c582fd0b060bc418082fb012e062c61282ef0fce15bc20487290e5e1b9c15682ab02f21734239865d03be134c60140a381461fa417e82ff01fe097c22c845d04d6203c23987ef1016307c2ab85f50bbe2c4426184eb094917d6407847303bd088e60f8bc10bea2d0a051c7ef05fa0bc418082fb101611c460a878900522f042fa85db0bbe2bcc5888c1f0992307426285530fce13ac12380dd0146088c3a74c1f8956307c3f34c15982a1fba611cb11098510de1fc8436814711c45e08c1f0bc6177c2e08b110bea028c16984c88beb0e043f884791845088e26882230af317d42bc4c1585fa0bec3978c251829309e076823e984b0bf41808c1698470d6c1c08bc50fe1308603d80a0983f0bf418084a70952086c04a87f8983b0a9c5bcc4ab16f1306e2df85de983301ac06f87fc982f02241094c15854e1f9a609c4fb0481304602981f8981f0bd429d865c8a27145c289455f8a76157a047c08f010a0e4a1cfc1cd01860e7c2224c0d815e074c0cc4c0b804611cc604c069180f179c0f1415582c6153420140738192032c00d406d82aa054c039806d003517262e48308855f053429d82ae980b103c221433f881a0cfc1d78aa897bf07341da8bde980717942ec4125824a006c12b8292966f022459b4b3d967a1102600cab30e9610443784ab3881e10843764a799302150453c838115650416084810503812ffe151814897fb055c170819297f70bf40ab81c097f3055c1644beb842e137c5f54bd989ce03641d542e585ca2f625fbc1cf060d2fd657280e297e700cc0594635896a08621cfc39f0c6a193a581c441160615725f8c157032d2fbe01c80b28cb3169c32c4add8b4e1862037c19b15ba0664078803500de2f725f6cb0308812fae25b8af897d318fc3264be78b3215ca5f2c4e5071d2f8e321864a97c30c1c0bb85d30c212f7e06180e2822f053408b4bdd82a6055400d411785a6045a5edc50d17112f660ab8b7a97af15f42c2857297ab028426485c30ce5144e2898596844b13541124bd38b4e1772598c2d5060d180616986008563108422141178a760ac2089c117022514e60e78b3089e714e4279466d8b4e19b25e8c5e50c3d2f3e5728444979b17c42e24693836e05221d0c0c7074119d62a684068c9304741f746018a76053417a84210392192432586010b9e19d415882af02ee157c2ae869300f612ac280809b098a19ac57986570412134c32e4bcb82460a4a5e4c0390169044e089801a978f123c5c1c05303f92df626e84fa96ef123c0fe4b7182b210125b1c1b101e12d262388bc116872c942644b41868e0ea259fc1630a9a10122e4c5c90c212cf65a9817696632cf41834b23811602ea29cc67d08890fd60a7853907e919f6328867c962f13541134b038cea192a577cae501c91a861cc8393068e10ca34fc65d0c911a7602780510381068e0d186608d37136c1d5469989b613ea34bc4210881181630286548d271574236855e8d2311945b8468d80722c5a345c2ff170505ce0e481728d0f008c598468188da2c8a179c2f3167d19ee5a18b408a830dbc5bb419d8a82)) (q (ReplayFast.packedGroup 6 0x22da33ec67d09e91ede603806a8f2f10ec3cb47af87d20f7c3d887a50f5714345c7479b832610c23cbc101079d1e2e3ce89fd0f151e562a6816305911e4620c852308821a1429a478f85c62e1a3c6c59916511e1656e849e8f0304141e8476d834a2d8a3afc04d03e11d6e03e84a910011cd615984e48e57163427d46e58a860ffa348c45b03f9198625b83568c1b11943cf860997a607822a9c37b09e21312228c07d06de027a225c37b11c50fde0a2813303810bc6217843902b2101a141c4a909e21fa2129c4bd093d081603e84a9040909362418049063d088614281fe840b0dbc1a142038a4e15c20dcc1e505b218242ef41ab803202ea040c3f9172d018e0318081035620d43e2802d01ea06e410185db0fe2078a101c0a315ce17dc128844f03e6011c026876d065e21ba0f5c4730a02078c12881e98bee176a0dcc1b906021c020dcc063106a028c140884d0f2e309440b80f5005a07a4137888308e614040f185db0bee094c10185a08357020403180a3006211d40d5878f0f0a03d40f581b90f2107ae1f4826f0f5d06e614081e30bb62b9c2fb8251089e07cc023804d0eb60cbc3cd41ab85fa0bec0d587bb07ca0fa442081b9109106ae23a803103d606ac10283e507c60f5c3ed87e30fa611dc28685290a9e1f7c255837d043f2d0c0f1420583d606ac16680a305fa0bfc17d820507be0fa411088c5117e22cc23b850d0a5209bc176821e84430fa41ef80f503d611d401880a303c6176c61488bb04f2051c3c080470b42020c44f83f90896117c1e642058fb61f5c61487e301460934243832d0f9106ae0518485044206ac3eb8191040a1efc126826f0fc5093623a80310a020f740f187d30bb6195c25384ad08961f32102c0a3090a11d4018828103c6176c57385f703e600241288501040906ae051848508ea00c41f187e304de1efc14081e30bb62b9c0f981ab009a1d7c19787c8844311d401880f507ca0fa40f185e30b9608140b38110840b028c23a803103c6177c58882cd05fa0bfc17d82ef040a09bc2b6821f90b20a04395872d0dca0aac0e38be0840b0bec17e82ef0a9e233425584c309e222ba0f5cc2505fa0bec3db83e507d2209c41881b9832230520b4c47500620792040c08110be1e540b48c25102505a63e183e910da0f7c432850d10d600c423a81e50bba169c2ef8b110bc6187405184ab02d2153c294847710ce1214348416989920dcc431408180c605a43cb878f0f0a00c423a81e50bb6178c2f085cb0c3a1eac2fb8af30102309c3c641a381ea04420b4c06303d61f14016883510fe11c40f285db0bc6178457985f70b9605a4040c60b01ea0a9c0dc808082d3309440b408181ea028c17882a70956081c105825305b20934110821f0102140c0b48283034507ae018847504f607942f185df0c3a2c440f587bb103a0f7c1f2883f10821434102883d0a51081622b844b108a309c41d41eb806211d40f285e10c16176c2fb8af30bca207c57682a703d6081c102845105af002c12941eb854e1f7c25581eb0416002c12641eb814607ac141821f04420a9c17884ab04161764040850307ee0b5c16c81c703450fde05181eb04420a9c5ba87cd05fa0bc4255855b0aa6082c2ec87d70cc20204282860d0fa60fdc1fc8734903f2074153881e83730bf417d81b90221207e17e8704903b00c423a81e50bbe2c442f1861d184a0f941ef84751046209c2868c3f0a52153c416881d09920dcc40f481d894e12a4225881c987f11d40188457089620b440e8c2786ce0c5a41ec54f108a12ac264837310792bb661287b68d13184c344444b8716112a39cc2d50e71203e22b845f0a51018e03184750fe311c443f406380c6203a3d1c013003202da3bbc015016d088e0098019016906e616a871480c706e4031878501ba028c076875f0437011c34340638146037410d80310446078c2f185b900c61e8c1ef80ed0eed1e8e11183df0f45086e0dc87970f8a203c06e802d0146078c2f185b900c603b43b64063808e018a0dcc26b15da117c13381b90f2e086c40b81df0bc6177c2dc8b110fe21db40118c3f10be220c18082fb048a13ac613887e987f028c0238c3d81ba018a613c5570956130a0dcc13d0371086e17e8301043506e61358223014606e40238031181106e63bb83dd0f0106ae0dc81ab00c205223f8c30105f6309a340c4ab0d011f9e59284c48147164c2c180a30fcd1e7e241862b89e2127a2fec0a1082a2c02265c39d099618ac2fe478d8f1a1fc43cf4c3b8906127a336c465090613c424f866d098930e628683d0986f155458a4c2d8ab630b261ac18b017530ce31285ae98630094615c61f0b7601a260fc0f90b412bb617e82ff01fe097a405c3f9079920260168c08900b0124604421b8112086a3fec07b013d1fe62d3849e8feb009402487568fe30bf418084b7012a086a3f7c02316691fa61b084c48f672f4c24f41bd8956195a051c1bd01451e2625683428ec7176c0f147578bce01a22c5c49900ba08020dec2ff06022e02051c1bd100a1ff405183771015028e05187b30fd21fc43b1803d0636028c3d987e90fe21d8c5df87fd037a162c2c9858308f2202427d880b0ade13c43f787568ec70d6c4058471183e1fbc57687e90fe230ac01487891016307c1c487f900461d8c001835b0ffa0d0c1ce832b0fe9) (q (ReplayFast.packedGroup 6 0x66421a87e10c5a1b243cb88b88c5b10f424284830c591b2621d843d08d61f7436484a706a20d6c01481e10bc617742e085a70ffa127c1de88ac8fbb00a4377c46b0ec51b2632b850509fe211c13588ce886b06641b686c90efa10d41c1837b0702229c3f48876886b12ac014846b08761f7c2f185df0b822c4461085530992059c2a784350ddd1b260cc80290efa11ac1ad86c902ce30842e085e303c11b2636481988ddf00a423588a7104a12ac21084c88d930d6c255807b00521df423586c906b612ac23588170aa6132437788a68e6f2c4c18b46ef88762aca0ccc36d10261df42c885890b0206d43dc882f03321fec3ee82c9102a13ec41084f10dde1cdc16984c7102f2c945e047dd902600a4417877d03321fec40b88290fba11ac41084f10842131c412c6730bca078240bc8130f2e188c4128833102e0e1c1ee8818902f10ec21847fb88760d6c1c1843110511f76014846b087610f43ef85e30bbe170458880a100f20d6425388130fb90666014846b102610ec21e81670332063c414838303c2178c2ef85c11622028403c8359094e1f762a988208333059c014846b012e06b40da8199102e204c2e0861d0fba0d6c1c3831710311f76409843b087a0d4c1a8807908ae02845e28381103119c621d86708f7f0e743ee46c98f5207821e3c46511621bb4102c283073a19ac57b820486db0db41e386c90f7e0dbc254807d00521df423287fb0f5310ec2f185df0b821ea23fdc77d0fbf00a459a47bf8d922f043be85dd0b4e1fec232862b11291ea658880a109921e6e0b387da8da3121402381f08ce30f0c368445188ca1dcc3ba82830cd619c457b85c1040a0ed422846c9805204f43bf877d08d607842f185b900d2198e21e8049008e18b644889fd1019188e0c7843b0fbd0f260e7830916762f0a1e3c77d0f9e0f1c1e487c708d200ac1b483170c2e2bdc3e8839d040a1f82290c30b04910f2e21d879b0ada10ba1e4c77d0d9a16442c0843b087a1f441b1839d07961f8427d8465095213c4102875915ee16c418c866b0b5e130427e83c90a42153c5c7852913cd0f2e3e883cb066a1d821e5c097037e06b421e806101be03c436443c78f9e1df43e58623078e1f1c3f0843d13fa1ed41958761008e007c3dd87d500fa1b3423284a90796198c31587d0879716841e58656878f1f3c311877d0d9a11a40158369062e18743f084a90b5e13f45c783c70fa9188e3e586230f8e0cac3b080970efa16440df8581035a10ec3e880f10fc213ec06f84f10da1188e3be807d08d200ac1b483170c2e2bdc3d4834486db0db431687d90f9e1f9431183e30f8d1b3621e848509061ed44fe87ca8c471df431187d507e61b323d4c4a90fc11b363e88097037e06b421d843d064e0cd43e5876101e21efa311c07d08762e3c1e7845d01e6005c19a8b650ec21f2c3e8801f073a01242d28623049918b61b68097037e06b421d843d0c5a209c3cb8831064e0cd407887a91146222c3bc839d01be102c36647a986da18b4413883107b222c404b81bf035a0c9c19a889301e21e0c1ce80df0f5120c63be88a10a6204fc42948278c5a0db441888268ff710f424284830ff627f4443483187ae1e5c1f188bc905b04f43bc482b876a030c0e68bcf01c9209e3be88850a6204fc4274823887a1214241881f8fe627f44384755863a0cea376c43d102227f4449462d9132207c3cb88b50efa16442c0843b11860dbc45384fb09e20f0c3aa45fd887a12142418391900e27f4446436d812e1df437688230c5a0db443d839106d21eac45a843b07861d021b6c62d0f560db4413882b08d200ac1eb83170c3617f445c482b86da1eac21d887907e61d02413c097072118b63d5889711320f5c43945fd8c5a16fc2fe4823977e207e04b83948ddb1eac04b81ad036a1f643e781950faa0fcc21d841b0dd917f6588807d09520d1403e85fc8f37304c0d681b508762efc3cd47f187162d623eec04d090e0c7a3ddc43b079e2e3c00b845d16c91ea621d843d07861b323bec8c90fe221f423787a911360d9c25487bb0fba1e5c45b83c3027a1df40128b5b0c2e187c57b85bb068a001c034481d8b12160421d838d085e10c40c885708fe30cd43be88c9064e1fc444745b78b6616dc3108b11063e111c26447f188e21f8e01188048f7f037c1ce86cc8f5310ec3d488b7087a1efc1ac8019079d1efe3d488b708be2e3a3d4c43b087a1efc3d48b5907160e2446083d710f91efe409882b00f61f8c3ee88c9095610ec23880290fe2207440f854f0f7e10c41ad8387162a21f23dfc54f1192059c21687bf17a9207e40e843b023210ca40ec8691192025c2c48581035a06d446085730332156c0b886f08fe31f8c3ee88c908761fc41ad83831182063c21847f19192204c41587f10b82205e2f18bc0902710ec21e8801812a12dc1ac47f180521f8c3ee87fd027a1df406f88aa8fc70f7c3f1887c8fd30e1c3e947e38fa60e1c1ed88c08fbf15b421947db8a9e10ca3ebc01501651efe21d842f086223242c485810f7e21f43e9889b06de1ea40c88c130ae11f4e21d843d06a60d44008845706351efe3df836711351f3621d83d48f9315cc137856e844b031c11247c58b1216040c78bbf0ae119f60e4867d08851f0e2c8858109f51efe21d843d16b21ea41c088c88f770fa41ef88cb0f56) (ReplayFast.packedGroup 6 0x85a40bc45908aa0a14110801704bd20562388c188f031eac3c0475b86c21d6a315c4650c55154e2328552873f0ed41cf441183921042408c0ed17e5203601681e28f1b0bf43c647c5885a1f123cfc4650f3d0a0e2328282900f07645ff43f588260fd23ffc4750ffd0abe16982ae838f071c59842b183920ac2402c0cf0d35200e2cd8b7e8fff00c418b47f788d22d6a3fac03b07122c8a3f2c3b50e45199603d86648fbf0fe41ab406f83a601ba3e1c4890916165a3d4c1590805015e02b81c08ec7074c06581c08def0f8c1f489e883e312140f8441188221102379c6f707661bca3acc4df08c11d1e28785288d7f022410c46718a8a095417182c7035e0a4232cc1d50625189632a8613167112b61b0839d0ea50f16461837b114d08161e2820511020f1410284ad10ed16b60c58ba2895b0f1410281eb087610f424d84ad03321e6430684cb10e620545ac84a706b619b2256c46b03d61e7c33485e508a700b459a420583d60814228c0230cb1081623d83350f5607ac21d843d09361de410281990eba2c143fd87c30efe1dec3b9877509e20e741f98758878b0f1424d845308a2081409e843488a707ac23480250fea0782228c49b0eba08140cc43c583d60f141028469093610d43cb803103c61fd441643c583d60f141028469093610d401881e30bc616e409e8b2d0efd0f160f5849b040a10d40188469088e11443b183c50cad114623484a7095220540f187f5027a1dca1e3cc1310390d063228b670c8d08161a0802d08d608140f583c708a220143b744518f5600b423583df100a1de21e3c3410f5600b42358447087a0f1c1ef81e30bc6177430e85a7062e127c03b835b134a228a1e3c02d08d608140f185dd0b4e111c24f887709e222021a0c02d08d608140f58447087610f41e387f3110a0f8443c83d5079e2e3c41b80f30032005c22e84fd08be0d6443983410ede2e4413f81fd04a216b42298229095a20621e3c46b040a043c223843b087a0fa45d5881107aa0f3c5c7884b01e6006400b845d09fa117c1ac88a1078e094413f81fe868311ac02481e10bb618842d08657068209321e3c5ad08a612a4467420583d6114422c8b8f08f619c440e87e9040a0f841e34451866a11421e3c8a10f620f1c467420588d61e9444b88a3040a22e2228c1eb0c4a2c140878ad90fd21afc3ae84510efd1afe0878ad90cb311ac40246258c4a19641ed8779114611ac011804900d216ec334879f11711966453846b0cb216ec334879f118519c633888c707c222d2338c3e707b622f2312c43b087a1eac1e78b8f0032117c1ac867107ce1e0c4508625116119c63bd88a7113218961ce87ef049a18942f146598ef617f60108b2c8797195c3b141eb83d60f2a28cc43d103d0f2e24d81990f1610d423586bf0fca111c21d843d0f2e1f841e589fd0a3221c41eb888d11220634218835b0fbe222228cc49b03321e2c21a87970fc210f423583cb13fa111c3fd8891110e2224254862b078a19621e5c49b086a1e5c3f081990f161afc3f2844708760f2c3f983d7100e20340c6843106b61f7c3ff43cb864e1fda0f5c6bf0fca008c235843d03d61f841f083df07b61bb41e589fd064e1fca1e5c871111a0f2c60987e906b61e2c443889103c201f425487a883d7146421d83d50f560f3c5c785fd0dda005c22e83e703d60fa45b2888d04fe21c43fb8b0704021e2c10e822911222da440d451981ee03d433887e10a3217f235fc32f1112200c2c88581093613ec21e8747076a01dc35f4803865e13c444846cd83ca178c2e581108ce310ec07980f707a61f82316c18b17dd17f621e8670888f120c242849b0c5a051c3f287eb090612142fe86ed08fe1b3441183270fee18b4223844f087600840f085db0bee205c1f087e110420f3a2fec6cd10460cd42fe46cd8906121440183e907be1b343764821802e07fa40bc27f050a20e407a8250900718b424d87eb827e10d2366c7ab0fc1186e30d84c196221302338c83913fa1faa316c62d0ce21b322fec3270bf91f8621e880313fa222a366c6cd102e126c13584348d9b121424187e10a621bb2338c10f173918b640b87cd09060cbc445813d0d9a0f7c19a88228bfb120c3d5888b090a1f942c881bf0b0206b424d83df07b6208c2fe8c1311121e74078862d09f619c240bc8170376163c1498483090a11fc5ce832f17221fda40bc1bb0b1e0a4c2428483088e11fc09e87e50046078c2f185b9102e1fdc034804103fd205e5b2804100d11f9621e877113fa1d923f0c43d10a227f43f6478b887a1e2a2d9cae70b651ef604482168cb722641ae88a68b57011c60444358fc21df423581990f0e10ec21e85ab086a1f9432d87cf16b21fec1ad838b0f8e1f640188c368cb710d43be846b0fa216ac36687e50f7a0d84278865a886b16ac21a4815887610f404583588b5712a425587cf10261ee221ac43503321e1c3be85910b0210ec21e85ab0f8e304c3ec87fb0f9e0fcc27d87d109e21d641ce83270f951fee21d843d07122d622d5c46b087610f401887fb0f9e2d641ad87d10b560c5a3fdc46b00620d9c18b861b16220a0c3e8465b8cb62c4429184c08f7b10ec27f85010faa0f543de47df96b62b7431541bd88ca06f23eec28103dd1b261da87488ce313c406f8670886b1eac3ea436d890a2c820ccc36d0efa)))) (q (q (ReplayFast.packedGroup 6 0x14442cb43098a1614242cb41cb83961a2418440c7818e2c5a072c1cb0b9203924c2c2e70cb125c6299895f839a0ef422246f785c22fe2320c4950b2d0bde17b86410ded0c1e0e5830691cb048c0a446cd805a1b32441c61d0ffd0bde17b8a9a90a7143c12f483f89660d4240fc2e7054619623f2c5870af613ea29fc4a1094614fa102c2050ef91f2607b80f514511cc616886d88e431b6c60187208deb106c20586f48e5f106c3f2406d83ae04640368192833f102c0cf43a189aa0e82396c5431105126624c883e8c2b139c26d824086c72d3c30a83628e471c8c396837306f6255a396c9590702290a391ca4f14920dd44af471786fe0dc44ac46e98e761cc437443638e2e0d8c1ba8a7c8e2f25dc1ae8984823b01dc08e468f91ca1c3a2ebc3e112e10bde56783df13d9080e42983b90e45047610188b70d1e080c0eb80f109ba02fc597823d0eda0a5c3e4829f027e102408e85d705da207a08ec40907921cbc39682f70239175e1e486e6829f053c0a68716823b04742eb496d84aa2eda49cc70705321c0a389c71905321c4a429c8530e4d23961d9870a8c2b18541bd837312d91c8e1d987228b7b2db42de866490ff073c0e486da8f13020c3c4468f90061a3a3f2c40b0dbd076e0ed82e917091a3e1018241019a2cca26ccae31771080e10180e901de13645c7803b0b26161c2c8857f0d1e15c42b782e3071a20e40d581c10266048c3f28b0710fd13665c785870b1a164c2c88b730676136426d857f0d1e15c42b782e312711a1602389a28c0b23845b189a28407080c2c3857f0d0a18141c688e48c0b27945a6856d0c0a2dfa5a6c20309121a1405789e511720ba4120833b09220b8c27380cd01de24e24f2c2030b0e15fc472c5730ade0ba429288e48d0b080c0bc868513ca2d340c080a50156080c24485250b26164419d875915b22b8c3b14b4d84061a1429287590a7a122419d8491118924ae5a6835d06e624aa598c46b08e211d454c49e584061a1429285870afe15cc17488e589c20902342c20309121a3c2bf85870a7a15c4174833b092223142738240840703a407788e50b261644101803b063220e40e082e30a4e11643f28b9102661a1249cc8c50b26164400a801700b614f40e0842702c92396598845501de2d9c101832d11ca00e413687e5025a029c55988b291cb11540778b6701d21164293857f0b0e15bc34780dd1272109c4f288e49273116406e81ab07a223965d588e19272238447283dd11d124e65e183e907be24e25e1c92507c224725d5c4630436268a5cbc5bb00c906ae00981aa8c5318a41a1478f82c61e3a5c8c7e5053e048c5dc4b8f8a4e14945da4b87974e1c1a5bfc80304812d9e118824103f60ba414e8b848fcb04fc09681190fc92d8e0238b6296cb11ac3434b6388e21a1a504c049008e28225a1c02d11c12cee23881e280d7008c03546058b0e15fc2b882030c092cc6293847c8d0b1a1413c47c98b0e15fc3e448b783ae03c443388b6965f161c078876d0192232417182c88e630b3c3984b29820a0f3a4f2c5930b2220c24e4c9e507ba2722377cae70ddd29e60e7844516762fda4c0c347074d22be5db88af170d219e0d381b701e11f960a487e5023602ea342c86704bd181629284e0822f0ac430281168a6b1a1429a46c78d4a1b1a361c52308322c0a2a0c98114f215041c1837f14f91a9e02681f28d4b1a9435382d30d85157e25f855e964b149413d4b23806602d2352c2d105aa1a92344c6890a69269e0e78444917f164c2c888bf134e0802590c11917152c56219838e9617046413e48bb84aa22ec1634aed84b609d256ec32300bd224e210889290cf164c2c8810310cd104617a841095b31244192436986d2273255bc0cf074d2ace065805e93d311c440448bf80b222fa4e5c9d313c20d9c4e248bf8b26161c2c8857f117d233625783548fcb164c2c886b3810e02140e043af8fca0ebc35948cb807602ca1d7c3af0d6123262588216918b0c9419d48c18122070245fcb8d040122ce57188b3003522f60bd80ba8f2307243c848bb835e0a4a29ec00f002a02ea208c53d082122e62c3857f0ae122de0a48115023601ca459c115029113a622e845f09d122be0af82169157055c1708255058d1a3e2c3857f05da15c22aecc0f0a760b4c347855c89131224252475989c61d6244fc1810175226e21384048e87105c20c874291272fb42af488f82b210a4202488388562dc23f2c3bb0fc90fb608e83ec90ff097c13c487d931a14c44c8486f88420b54182486d84aa1e3a435c0670b4b16d42d24869880a0ffc0ae83d08f6f008c3db4867820e0702432c47708f22492431c0230fde012459745a38b46176a42fcc230bbd1d7e243875e90b304645f74853875e1c92426cb0b0689212e15982788407161c2bf8202908f0acc177484580b207fa41ec087107921060b182ca907f01740fe4577890a1b442bb849e8d9f1b3c1d786ca8def272c37b89ec8faf003c3eb483d82fe02ca41dc36716b520e6043817f017520d615b82188d3f064405c430597862cec18245d7829a175a29ec53d0d3d20ce00c80b2906304141e946858d0a1112417c38b16a120b6383871105a21c12413c089016d208e54e8ab706d2267a410c033016d207e0e981928f0b1e1418b481d8e221b5416a87068d071a0c29a481b802a) (ReplayFast.packedGroup 6 0x106437f46fd8f9a104c21d843d08361bf23e6c43b087a102c37e47418e8210ec176874a8e8310ec3a0874b8832102c3a54741881216242c085728df31e5c43c847500620c5c19683390c3e222c3bc85bb16590d7e21d835f08161d0205ec0bd08161be20f5c047009207aa3bbc00f0eed13fe27f850110f21f3441b435f8fa60d7c1bb836b11290d7e44e835f11591f4e21d843d16b21f4c5c8888107061e625c8c37d06fe1eb245dc29d172222ec149857b17c52fe612f82610f292bae1418aeb185d015e02d805697eb07445d0819297e3079c5c6848f040928de06b801a88570bb40ac842b146d2fb60e881af032622f605280ab15c520be619831e891b123c246805f0035190604388bc89230554417867487db1244320415182a20fb25e8cbd116dd2fa608e863c8bf306cc2fc48938392224a44dc54311350f0615083c09607022c581496d85c625b2495c0890a1522fe18a892a8f0314343c04493892622fa56ec0d715b9033e0678af897c7069c1894b8583b22e1231ec59909f5054631e8150972316142be82dd17220b1a227c76d01562f72036c0ed00d9093e0f9844f049d2f8616382c317bf12d43de4bd5845209025e7c18d16bf022c5e4461b889a186a5aec96314c605b44dd4a7f880e10042a1843887d711d45af43c387860faa4d9c2df0cb1261e23a8b5c9047208c4c38a7f06de25e20e7c53b039e26ca2d2c5a500d10fb61e183ec934f0f7455e46258c4a269a577c1cd15dd2f362ce898495d30b845f845f9836a165a243c28101f217e45748486978703dc36643cb88e212a41e54b5b80461f9e23887e703c12c4e2548367098920ee237883a8d4f11bc2628b1316b5121e24386a681c707340714443839a2fd422143f5884207241fa8be308812eae14481fe9723069418942eb83aa0bac5c24b3d95862a0c53dc3671551292626d83a4844b2f7c5e68224946f074408c81969463075417381969097212c13e4a2d83a22fea4d9c2d10d8526be20d816090df278c1ef8abe8d4721bc351463387f210ca1d0c6330741267e28683d28ff3177422687f8918f169c30648c386ea00ac18b48c18fb2266c3ec88c1131922d61b988b491831f641b98974916b0d8453d48a78e8e09d244cc02b108b11a4242878485af0a9c16b820a907f136c56c4689891e108a222c1cd0889108e091884487f70fe41ea43c183b22392040c38106f602045134253812a12dc10b424d8a120f4a0bec3fb107d02661fe817d08610206126809906f60dbc1c1835b146e26bc5188bc5177e108c2318459147628e40408483146a13fc19a88fb0fde1a242ee86570b4e094a126c37b064e28b204cc37b06de0e0c1ad824d0026006418d845701320f0445a424d849a0f4404cc899004e0dec4538327146a28b43f780f70092218c2ed80990b41093644c835b08be116418d8011049922d651b8a310fbe28d2126c37b06de0d6c4538a310fde0d5419385db073628b4310824c914f0ccc51c489986f60cd447d488d8a1a05de1fc83d2829b0534169817690f7307440dcaf30bb62f020f6c5f70a0203d432b85a103da2bf2348c51304bd068611781fc81cf08a434880fc81c303840d080e683f307ec0fc845b10350236109808d1181210e4d983df14911d6e238875a8ff71fec4cf897906e62642128c37906ee25da07cc0f904a107a607c81e904a120a623581de8ff71fec1ba838115951fee54e837b15111f663ec837507022b1a3ecca9906f62a121b8c37306e1027601481e5183602723adc0290eb51e9e22d845709491dee5ee81928d7b009c0b580a08cb711c43f38bc08c1b121424f4371862a19ec1ba837113310a0e25584c8813f01ec2d04067914e196c3be809f10f61834446832b0ef61fbc2ef8b1100ce1fec44c82831185183632d877d00ce027c43d87fb1132230c45384cb0c19196e04f833310f5170e23a85a996b60f1630f83918bca05a204fc4750062019c21d843d03c2178c30e831706b62d6432d406780ce1dec3d3809f10f60cac44688c3178217742d383370efa1e7c453409f80ce1dec3d3809f118e1eac45a83df0672066204fc3e907ba2e443ec4067813e231c23987a7072200a40f085e30b722eac033409f813e0e4621e804700920e4204fc7a7078a1e9c2e18899102620a403d87ab116a027c59e80f90b521f622e1c7a700fa170c43d809f167a1af22d4c26b1085027e01485a90b7e027a35ec0610f4e06fc0d6843d03320ca445380f1111a037c1ce86bc8b8700a423a8b5b0c3e170c04fc09f1757037c453462986ba18a43ff4b918f2e22d259ec0f701ea210c3e688b496070e2401d80b48b47168c0f0464388420724581463d8c8618f20b0c1c9167905760b0815c96ff0a644374b6782c619d45098b6696db058c5b3c54d058d2d3623b852882bb057400d434d869a2d32271c32109c60eaa5b1c3a5156e136c1214b4f8362101a5a6c427071d1d6e3ad8bc08ceb058c33a45478a8e152c2304b3389b62be2597c0cf07552c5e114849895b7022c01c80b6959f022c05b4a9b831a2fba00fc0df003d29f6042808b15f128a623a802518560c5a128c50504a127962548344803f007c03346898bb61fba33ec04718611986267841b076619f21f7c44517d20fba31ac55708da130a2e4c0950cc1144656d82008a170ae431a45098a2a)) (q (ReplayFast.packedGroup 6 0x192223c447095a279c1f189c6895b0f5c1ec89ce888f27244f5443d81b21a6a21dc53b05a6190a1aac35506a612cc201405788e2077a013c02700ad0fb601383ec849b009c1264435804e28b21fbc02707ed0236013808c878f009c34843c5804e2ca21dfc0270d650e7601385088613009c184435f804e14421aec02716110d0e0138762850b009c3e1421b804e2dca102c0270f1907ae01385128383009c5fd41bf804e2cda082c027020906b6013869c833b009c3464199804e067207dc0271719039e01380fa80cf009c2cb4065804e0702017c0270a1220c2015c3a917d5009e013847500ce00bc1ba802b09a500be017806501ce04f43c340e7805e019c0138065050a06b419881990f9e1f2c1ae839d0ffe185c3108af70f7e1e243da87b900a6039a0d6c02f086a066609e806482db13c458c402f804e05a42f1861d08ea00bc0338b6f11861ca43d6835d050a2272033c02700ca04f41df402780ce009a04ec16b0139009e032832f10e221dc0b68873004e221427f888108da0d84254839d00ca0ce43be84470b5e20bc2d88007068505b643b8065004e221427f8813050a2064440879909560ce43be8447037a19ac2a9402782da019c032877d065e21c4013879911020a1443985910b0210f443b84fb073a13c4393402780ce06fc0b68199004e06b20dfc07d00f60d7a0d6c7ab00ce21e407b8065065e21c40b68205009a1df42d085db08a505b619c806480cf0cd4032c06502da019c0d6810f0efe11c40df819903be1d742f183c7050a18743b788bf0ffd06fe032877f06661dbc3ba81bb806206d65e8816880cb019414b816d00ce10ec0dd842f086206d43e28b9c836b06d401181bf02d2178c2dc81eb165a16520f5c3dd07d205a42f185b908ea008c2d58b2d0fc21e5c3dd87ca83770d6c39481bb037f21dc01181b5110a11cc0f185e30b72086c3be832d165a21c20ddc1b502da019c1e38387064e187c011847303c6178c2dc8c0b0b562cb4331878b11121d6c44341b5887605b403381b50862019414b81bb164106d61ad81ad036a05b4033843b03d60a140c684330a9e0f143be81bf043621da1e2c023065a1ca4440887310e221dc254839d009216dc59641eb86b606b40da816d00ce188c135839310261ca440c886111021e6443d8836836b0ccc37f41ad835a06ec0328297029101960da80650d521ca41ba88ac80cb07ac03281b5027e1ebc3c341b580ca06d43f58333027e1f1a0dac1eb078a06d425687990f5a0ccc193877d0f3a1e843f78bd30f3d12b6256888106660c9c3be88910b1e22b2256c35b00462f042f185cb0b8212b40b380a100160442256cbc10bba169c1ad816d00ce10ec25683330fd21df421984470a9e18ac5a484a9112912b61ad816d00ce10ec3ed8bc10bbe2c44238828316922064254881310e506d6087816d00ce06b40da843b085e10c41768192878b07ac0b680670eba0f143b787e90ee61dfc3ad8774878b0f14032813f0ec10f161f483df0f061eac3bc41eb83d60f1403244118eae1fba1e2c16d00ce0f1c43b813f077f1f441ef88a30f560fa445841eb83d60a143b9816d00ce0f1c43983bf06e622721dfc16d00ce0f1c14285c310e50a160b68067087610f43f841eb82da019c1e381eb0efa1da410dc4470ede1fbc2ee85a70c5622020f5c1eb02da019c1e38065065a1da43b7887100460e7414287f311020d84254847103ca176c57b87890686206403c821a850b008c3df86270bca2cec440421b8b1206d41148b81047e084c142830b058d07ae0b68067078e0374256835b03d61dfc3c9888083d712b40b68067015e0d6c06e83c703d60cb41e2876f10e2008c238804904361fcc1df8b970c710efe1ce843b087a0efc27584ef0f4e03f440c86530dd610443a243c582da019c1e380dd095a0d6c0f5832d095211bc1e2877100620e7418b86290c2e186404186210c6e1d9c3df83bf0eca13ac3d380fc83d71df459887290ede07ac34344ad81ba05b403383c70b22160421e87410ea21df43b484fb166213c43b784ad043614623a8c74106c203740b68067078e019421e832d0f4a1dbc4388471073a086c3f983c90ea20a7411b8b808f4b1d041b08728878b0f1441d474181ba1d041ae877f0f27198c4c3476986ba1ca23a0c16d00ce0f1c44046fd8bba1be62d38c3a8ddb1164252461f916222843d8875b119d1656376888508ea16aa032c1bb035a019408781488b1f037c43140658ed2008c0b680670b2a16240dd85810b1e1f0437e884f08ea1be442e86ff065a2144135885500920a4c2d587ed17e2187c03280dd01be07fc3c980151535187e01185bb0c3e2dbc42d45ab804616aa37fc77d040a179e2f387ee8dfb05b40338333078e06643c946f98f2e0f7442b46a987021ca22f3c5e70cfb008c023806888170a0407c435f90e6204c40c416d86be0ccc3e6816d07b6162437f8581081215cc139843486bf05b41eb83db0b121bfc2c084090ae61f3413987c682db1f343d5835f06b605b443c83e50faa04f43bc86f9037f1df4102867d0fed05b63e687ab0dfe05b42c48581081215cc13987d482db1f343a086fd0f560d7c19a8779114605b43d28389112e0e74193888a82db06fc0d6843b012e05b406f80f108161aa23e6c6ff081216242c0856e8dff1d04205843b0836) (q (ReplayFast.packedGroup 6 0x162228bc38b179d0afe28b82be83cf0fe41c3845706ae006422c83d280c7079c03146a789561a9a371c7d307251b6e1b187128d67044c359468587b61dc4548435186a20d4c31dc45b002a07f21bcc7170c760de44ab4651820e019212dc25b058918464ee83e91589181630286108c771c5c52246058c0a1c82308c6e30e621b6a2f9c45f096a1efc0334545952e1dbc54584468857105c20c841b0df510361698892878700e461a42fd8072046405d42d584f20b8c12f423d81260d4a11dc4ff03f9031e251846080df155c49a406d814a02ac00d402f847608f401782cd0e0e01b40eb82d50e22166403786d5059e1c142a2825510da1b9c14f8bb302c6116c0638b830e1a15c42b985f315f61474204863b021e0f0a037c2cd0e7101b611e87070e0601b436a8299167218443288bae80db00bc11e870705aa1c44166811900da10ac5f68b8b0e1a0a5c1e48409081a01bc38442d583ae0b3416a82d10daa1c1408c82fd02ae2fb43424739824601b42c446e784aa22ba342c5b717f9181616787388b2715142b8456f8a86019a037cc0d015e1db2017c23d0e0e00bc5c38bf7081218443288baf082e1b5438480af00dd15ae394890c8a8f299c4b1838114a910a608d81150035107e01d838d0ca510761b9837b12c1031e11d80c70e0100be0178077047a1c1c5d3826d0d0a106c36a40c783ce126406388050e150f5e48e80f911f10c16184827885ef0c140b086e684db1c245c3841d083e1c4417686d481f72f743ed40cb90be0792051c149117a219a031c0a301f500be017826f0b320a5c11e80cb0a7e018c2b740cb97d200ba039c17f0b6d00be14b823d047600bc03b8333027e1f9403980cb05de098417b840904da0e2459f8c0085ef0f2439f87910dcd032e14b80ca80e708f414b807284db1db41ca82530595032e2b580638812018a039c74300c70c14383402f847a08ec06e826d04de01dc06584f709f2128c25081d702660a7c5c08073012e03a403183f7011a05fc3e5802f086618141eb407389f213dc136803f0eda2d5407880730f2e0e741e687bf0a8e086a065c26f00ee09b411e823b01ba160c3f2833b0932075c099842901961ffc078808d015e0bda214c13303ae0cec24c826f04da037421480e90b6e164c0bf82f78f960f1421982f6885304cc0eb826d007e1db43c38b6101e21fc4039845d01921e343cb878510160f34204842906c62e9c39d482f82ba1002227c44f032d0b0e12a82c28f0f075c3c346418c821a7215fc2bf020e097a342c0af10ce2c822b5c0af0eda15aa17bc2f70d0a23823c3c76d16aa2d843c3481985de204e12a877885ef23845b282f68e37106c20c86e2817b105c05e471987921c6438d833f0e391ffe00787ff004d1fae19d83ed11890ad617782b50fd51ffe41c876c8c8319043b647178e2e292c1ba895a8f1b1e343dd47f38dae0a6436d459381121ef40468beb00b7116c02d45838b06164c27d405b80b60c92395c57d0e551fc63b68b5501e2009c5de87ed88b60c923f5c25505951fa61b089828fc300c442247db82be0bba3eac45508ba14a23e9c35907fa0e623e8c0ad00351f3e3e584328f9b02b40538ae28f970bbc130854c8f8f12d403347c58592097a3e1c09100351f0659087888f7f122c29747bb83ae1e745dc45718b3215c23dcc30903d609ea3dac52b17951ec619c85948f5f024441a47a1974223943d047ad897211823c6c78d05dd1eae04882188f4b02b405384d88f43123c1af479d823622ca320c0390c811e6612a82ee8f2f0984136810c8f1729f405d46ff8b0a1e2a046c6ff01191e4e521853115111e3613082ca857312d415c478b897214aa2a6c54d10811e261df80ba8f0f009c19242b9857208523c2c145027e06521a5c34b15f115ae0e981948acb15942b5478390d20f323bfc46b0d991df62958066856b161415a82928ef30a7c5e5477581f607fa3b9c06701f614ac0ff477187ca111a3b7c44707d22a5a3a0c45b0e811da65658531158d1d9e1fc88008ecb0f7c1f489948ec704141e84761927a25241ee89428ad715ac033436986d2275a3aec93d128e0d9c49f475783222bc2319c2b702fe0bba296c4390c660e4a295c52d0a5611823a8c547080b057420247458432117c12f46cf934a1b3a259c4b300cd1b3e1dd86ce8e83117c29743d787ae1d0422343d795a22a741eb8ad48e830fa41f38a948e4f14bc03346ff856e01922c7c30115c6163a375c1a9036e16440a446b383a2064a34ec12d02720192349c87d12b11a460448be10425021e04380b28d1b166429f85708cc7125c5d54653810e227a321c1b10352065a31cc189030201921cdc39b15fd18de04484b709ca12441ac462989d630ea313cae30869188e23487848c3f050409783be828704c40a180648c330efc05b461797ba01922e1c0ff003516de07780e900c9135626a839e8b63211c13c45af8a8e0ffa2acc55b0ab22b2a2cbc4a90cb5144e254884c82bf057c09ac15b003504a601c8129026a0efc28980b502f606b22cac1a90d25164608a811b01a9163e0eb80cd00c90eb60b184e4869f0d3c2a58b4f0759162614f8b208b03095416e88ba8aa72e941c94519841a1e52289c3bf0072044c05a451181aa08d2284c22904a5119e233868689ff016402a806489a7284c5d944ad82f6) (ReplayFast.packedGroup 6 0xd5420041cf8d721aec0e786c081b7021406d46db823210e236bc327074d1b4e453827c8ccf0eec333432186421c4a367cb3508d61eca086cbdd021915be5e386ce82db0dec0b644b185f615ba119c4b1046519062048250889f04f432041d383a6113a367c5f50f41108e21181488d9707f4363c32306951b163948a828d6b1b4401186ee8d631ca452a416f82de1cfa2e4c09b0e110b963d180b905ca097a109c5c9042514ae29588e0846708cc5dd46ab81ee03d451a46a78f262a12352c90b11fe0f7448246a38b1a1442333c6c70d4a1b1416786aa8be70f9c56445838c0a2444534857f13ed0f662c183e707b2276a0b7c16f16b9175e2c18ab90b470f844ee43419552287c562834113b9160e4f18abf07b62b122bfc4730b550426084801a87570ee41dd86d2869715041d541fd803615041a54171906a07f20b7c16f02e225022bbc13f04f515ce36786ca832706c40d481928a9b1ad4373454181a628da28dc4af078d0f161e2851a8a5716ac4d144d5890a168a1cec39d1711054636b86df02a21b62269cbd915c2084a203c7490e7a0b44399437982262e2a0cac7370989009e1bc8119004e0652136c59d047d06561bc8b9b05ce07445c58ba1032a02a4166826c83071d843b285d712f1009e013818309a60de40e8805f005e1cac3ae823f0d1615fc2958119080e2ff427244d389a6060c02f84d489a7060c013840900be0d6c41f4183804e0de40e8818d11ca24e4013818306f206342fa81d10b2a064402f84eb047e08742bb8b3104fa1c24371878106e620da0c1c4d306f1009e17d837903a21fc40c1859d00be009a1bcc05f06f217cc401837889af011c242866689ab1c8c35843798ae608e42ce83790a9a017c01784390d321c242a0833d09a90de602f854d09ae1cac345893906f1135e0ec859d09ad0de6353854d0b0610e41bc87088b07153402f802f09d60d6c2c186a28d4f1534353837907321c22353c43900be07642ce84d70a9b00bc2a6803917de021c042859184821a722a6c05f0a9a16442f9c599108116462a6857380be1cac34587da8a9b017c2fa859d005e1f5c3f286990fd514ae1c986da89bf01244f444d381522c82260c2ef04ce1532203c6eb04690c1626085de8387004c41941a5937629541ef8a6080bf137c27b832d047e09041828123034a017c47241a5860a134c0d2868b0b0a128c29584f709be08fc0d48235096e101c10781d11766070c16682ef04d22ea42048ba70e3a067c38a41c3860a1a2c27b85850272070c12084f9093609f42b9851d08122ec2182c24109be08fc19684f7109a0c14096805f8b22045408d805f0d4e08d2182c24109ee13e425184a109be08fc2ca82350be611840f58304909b13dc27c82410946128426f823f035208d42f9846103d60c2409c8278815302c40548ae2908f04b4422c3bf17dd137e40187f105ba13e440f802f09d6137a421c37313120f7c4a045738ae614cc13e4841805e1d7226bc69909ad1f1e31287068d6f12ac3f346af831a2f22351c6af0d461ada311cc250f8e1afa2c1c6230b051ac601784eb0b06188c358483f805e13ac2c1862307921aba311c83f0c46037c47f889911d5188e4698957004a188c4a5483f920e037c4ae43b5876a1c2a311c4850c4520ee06f86ac8c47257431189568aef293452189f5120611a42bb44d58e021ab426a870a8bd717ac46146e3948e23fc2bb89f28b07293452189f51132256226bc4fb09ae0e4c2c180930dc5160e2c1802789f60cec013883e907329e4383461b862e186c31148379086294a16ac2d504f9199e333849e816b0efc05a453386122d32222c533088920d600b879890631c3c38884bf0e1108ee031823a9017063405c480586120fb23ffc59d0d311fc60ec859d06251f7e24280470b451f6e38386d50e062dfc38847d389b600bc53e8bee8f8707d411f46018956196a26fc6ad0daa1c44382860109bd035e1d580d716ed18ee0c580b8842b11e45d6421389ce036411a41f9845207e411f8581042a18ec10941f9845207e21f6c06707da14ba3ccc01502ca13fa3cbc23f0492033411a479183aa09223c7c4af04bd1e3615d81648f0f022405d4785847212623bec2eb04911dc6107823e8eb3022438bc22d1191033e3ac80ce84830bec12046598b3a19621bcc3790e2e290a09ac2c5058e083409a467b86ea296a120c301047f090411f437189ca0ea2128c67b06e2094454a837b12e51dbe27d869911991d9e2398ad68ebb08fc5be8248848300bc12046ff895e2e5230ac615046917262e483a88c2b185456c46a78f8601921a4c32106921182342c3b50e7919460d786a682ff061c0bf80648a8b163437f44af82061942223c545088e0f9c34243698eba0da41b78381138505de3ef845f02ed0d5e25783568adf166c2b744b389d20c22257c4af09651d4e1fc83ce8d97269436583b50ea51ad61dd83b90d69182623586088e631cc412942ff85fe1df239fca63131605ac4ee473b84aa1e3a39cc2e30b3d154e22d845708be154a398cbd915fd1c9613e879904f11c861c9876707311bb622e86ec881b1b54388840d0e091c4e3ac83aa8df7161c1d546e78e4a0ef435846a7834e064a0b6c46502d91a5e1c086a6892b1254297454988e20a0a12dc54904b5137e0e48696869f137c1a745898246))))) (q (q (q (ReplayFast.packedGroup 6 0xbc01588e502921e940908151046e08a4053805b15da212c13a84950ec6147415e80670b3e159c0aa82130406076a02dc4e504322be402d40a783ae052408f88e50e2e00bc28580a7109616c410c845f05a9029e053859f1009029e2b4852507d900ae15d801d01121c5c612802b054208dc18887bd17be1c52015c2bb003a022438b80e9184a0fdc58b8297064e075c196817115f608fc04881a5014e00ac22a845b08ba0c8413d86bf0a522bfc0b18173017a1c620d2c78104f5029e0eb8afb005e309413d81a50b3e1f543dc852f014e0fb20d2c27b184a2c942938173071e0d2431b41738ac2159c1f6402b811214f4462802b075a084a0b8cc2501120adc3d7863309ca2bec22d845f15f223143b1852f002e05720b0c0890e2e08dc1888bdf0bf1057615b856509ca1b940b2415181121ef45f587ec829f159c2b085f881f70adc2b28be4814f0b04311401d81f604fc09682bb0072007419980e903ae00bc05382fb046e113c07383bf0dda1e9c08e880306b612341968b8908c21e741f5804115662e0413f858102e226040a782670e52126c01780dd0d0e2194491890d0aae1bc43a686610e91053e1f5835b0e520374343886512460f5c47a85fb1622148c2a440a7803a047407d812d057600e40eb86ef03ae0aec00e80fb027e0cb409680a7029e1e743e18ab2829f007407d81d705760ccc09f80a707d600bc06e86ed17121e7402089390d0e1a9207dc0fb05760074199811d03ae052408f85f511ca03a401786ed0ec60b543d28439088d03ee15d801d02660ccc07d811d805e1bb423b8529175a047207dc0fb03ae03a4120802f0dda1d8c1df80dd053e09ec2578bf9088e10c421980ad023a006c5d6804108c61a1c47040fb83ae03a4120802f0dda1d8c185829f04de1efc07d8acd088e15943e740fb84de0c2c08e87cf088d01765d381610de5007607d82bb01d2025c0eb802f02ba0cec120805d046e126400e810f025a1a741df880302961eec56e871b0daa1a3c0b9401d80ba0aec07d815d0482075c47281491742047c00e831304fa09d42bd850f0f8900764018ba103ae0524472823706762cc4074809701ba0b3416e81a50f021e9421c814f0802022c571801d0856078c2f185b900d6239c48f83df126d053e3978151029e26ba0d2c4991662098413c405d857603ec0ae8241067603a40eb81a5007204b41df80e700ba047411f86a30fb5017602e801a834b0cec0eb88e50292048411f8ae10c29057607d82bb01d2075c3fa824102ba06941898b850af607ac227838d07ea0ffc509878104ed07ae13e827508f61d1a0d2c15d046e090415d80e90dae00bc18781a508f612cc4018528834b057418782cd046e090415d80e90dae03ec04b81d7005e0b740d2869d029626bc36a41a591ca052413c811f0a3613a412f415d84820aec01d83270fea03ec07481d7047e05743c08c1308f60c6c05387a50f9a163c08a827304d61eec55981f704b5057611f8241057603a401d832701f6075c017815d04fa09dc0968115089e1a741df801b071a2acc0fb8575046207d42cf81eb057e1c9a0aec241057603a401d83270fea03ec04b81d7059a0b140968115089e1a7413383bf0e3a006c1ad8319029615140d284c105ee05720d2c2cd03ae03742a782e30f320fc40d282f7935e1fca162c03b0fea075c472814917421e9408f831b08b21d8c16a8a7f07e9096e2d78165176e096c29441a5834a2424478890108e22baa0d2c06b0b6a177401187ef0dcd057660082f681f7075c15d824101d203ec09f815d0f020d04151833b01d208fc0d283c506760a7c1328ae1046a161c1628604878b075c57d8ae10239069611f81d7005e06943478afb09a50d0615d80e9052e00bc36b82a30d1e1f1a0aec0fb027e0574598833b053e09ec5708261942614aa0aec13303ae0aec12083bf01d20fdc07d813f0fea0c9c01d841f0dde0c6414f82a304f608fc50984af057e006c1ff8ab303ee1e64118825b0f5903ee09f81d715f60c2c15d80e903ae090438984d304de098407d833b08fa27f411a811d0b1a161c27087cb078903ee389821d057603a412083f702960c2c13784d3059a04cc09f8297012e075c01787f5064e00ec20f86ef06b61c7423380fb02ba0b8c1a086e1076717cc20d83b30db91b864d78150868318941a04467843a134c233802f0d1d17ce38f8a8d0dc1119e13781d701ba0d0439986f5002e01042a782e30f320fc42f9846b08ce28945758aae88cf0f9c2334733954a24cc4318ac688cf119c471471d823a2acc07d46d78fea1b5a2f9c5f313bd13ce3e880bc85770aec45b41db805e1b5427981c90a6a076c49c43f58e221b541fa870c89e71c44384870b0daa1c3c26781c9097e13ca08ec02f100604743cb45438a8621a215dc1d705460332048c091095e0aec3a246f58f963002312c6250de91a8e351868a847b0ff411e471588be0fb21bfc37f12ea266c1be899686ff1c5454c837f15a51c561c18381152515162a287788e270c2c11f4153886a09840cb8153053e097a377c2410f11152e048878c82ab055427282190a960ffa066c0f1019a08fa373c1e316761d9a33dc53f0fc9103e2078710883b107433d46e386e6237233dc67b12d11b2650c807b12ed1b0636486c08d7302e40c48618821b006c08680b286ab) (ReplayFast.packedGroup 6 0x18f40ce417182e20dec3f4417182e226320b9c47102e502360d8808c821b0904086412f848204ba106c46f162506862348c3a81570dcc05540b380aa068201cc039016607ee0c28241095907de18086fe83eb119430d419588de06520f9c381108507ae00786c683b7090442241d7803a1ab20e9c6d50b921ab20dfc0f301ee0f4455d41b5804600b447141b388d611d4542402593c627bc01281bb139d0096199802482e70dbc03e8bc10a2612a41b780c9082a2d22012c02513da05cc4f1419d816e29f42b940258e1e278c0ce88e90366273c01281b513dd06ce0ce88e9005e06cc4a4883b13c506ce01781b3135a00ec41389ef06b60e244ec84a9033a23a42758b5a8367278c4f784ab033a23a401784eb16b60eec35641af803a14820d5c46b09e20dec0d2caf50cb506760ce8335139d06764f7801d0e521aa41ad8367129227640bfc033159d05ce27889ee82e30dbc555416d889623420b0c4850d9d04463e4811082ab06342ba4153849208fc26e8234829f0e9411983a6811b06bc0d9808c828300a43fe413b805e1c3a048c41d0a8d018e2c2857d00c6024209ac7f1048504be0c6810c81432f042f185c10bb62bdc01484a900fa0d145a480a107e21e6a078c471005203c42ef81e482530074405411d80121b3207dc0190022083428840b5803a04e409680b4810305ac36a40599476020451e805913e2121407d88fd0cfa16ec334862b147d04263668167102103ee51f80fb010228f451d802912aa00b44d88031145600744248129071228cc265832b145d03ee02c89f1010228f4242846b147628fc2788609093d0206040833911f9020608e805913e2011c51d8a2906e628fa02cc0fb147a01641148a15045e08744248081147e11c409788fd066e042451d8a2b12aa17ac332412f81f628f451f812f042a053c515412f80b203ec51e8a3f004608a450a84ab09d628ec09a811d866628aa040c0590452285410e808112aa047447e8a3f04ee008c23884ab03c2176c2f18af30c3a191c1048a3300f204bc1e18278825f008c1c48a3b16de28aa08ec08112aa03ec51e8a3f066e28ac08e8728810303ec51e80590452285410e812f11fa0cdc5158a3f0cca020444185ee825f03ec0a98a3c821b04e40aa40fb81f623f402c8229142a08743f785db15e611ac51f84ab0412001c05340fb80b208a450a822f043a212451f8161021203ec4aa410980a600cc076813b025e050430f810d021201920b0ca3f00b208a450a822f043a21240b080fb12aa09dc13c80ed107a0d720b0c03316d2255207dc66515e619ac07d415d88d61bf43f74059847e016447e8b831822115422d82a10f69016602c8a3d093228bc3f788630bba03742d38059147a11ac24c8a2f0c52090a0aac01d108d0166424848f03f62ddc00a805900aa05544aa823f053a09e400e819c829f053c394415b803a090a0aacbc711fa054e51f847102a62ddc0208a3b01be1a1a0a9ca3f043a08a450a85bd147505462e0866e829f0dcc51d413588de0dcc0ca411d86b60d9c58d808b146503ee0b68a3a81e301ec2f685bf16222de405082d3050503562b38561050a1292065c471019503360138248819300a41568b1e8177007412440af8a761b0a056ca8714ee0dac54140ab86fa29ea053c0231811028e5718219042e035421a4091851207ea03bc3d90bad0176024886a80b712140f9401d8482017403b801d00b602bc05581d7117a1f0202ec01d00b601740eb802f027e04cc37687a7012203a42db84350c72054c3d5811d04f5024600e809100b7007403b88670eda0d0c00e80770eda075c07880c90d66219c02d837880bb01dc02e4091826601ca02ec01d0232017409f801d03ae024405580af01d2028c18d845908f622f40bf863902a609ea051c09101d200740578297005e0cec099817f0c72074c19182a304061f1a048c01d03ae03c402d819280bb00740eb80a280b70c2c066401d80ee0072015c37109a50076015812d0576007461280e903ae06fc0fc8ab30d3a113c073813f15ba0c9c0fc814b01121c5c6128097005e016c11b8091014e058c2728219071e115c22f834d081214a4302805d0b05029e2a58801052209dc1c784330a4a05ca048c089056e1ebc319834d02c9016e60b823f04a6058c4018b14805700ac15d801d011200bc02d84d90076024411b87bd0f4e0cea048c2bb003a022402d84d9007600ac3d2873103ae0524090811f11ca3094074809104fa09d43c0850f04be19d400e802f05761cc40448717165e13cc2188203167a1b12048c2bb003a0224285805b09b200ec0eb88e500561c5c612802f06761bb43d387bf0d7e1ce4033405b8576007461280e907ee016c150823702c21d043de405b803a0aec044871700562cbc0eb80e9184a0fdc053805b15f602440d28637026600bc5ea8ab3047e0a5c19d86ed0f4e15dc3df86bf169a0b040b1815b026a053c27980ad0e31016e61287af15f6116c22f87630a5e016a053c2bb003a022438b80e9184a0fdc099829700562cbc0eb802f0fea00ec20f80bb0632029c5ea8ab3003612bc13d851d0d1e21fc29a40a782960a5c0448717165e3094074809703ae00bc166808d056e1ebc1148afb08b62acc3a886e10766189202dcc25011218cc07d81ab02b900ae15d801d01121c5c61280e903ae)) (q (ReplayFast.packedGroup 6 0x2c403681a7036e2e645e2815501ce115c22c83d3168e0e9c05b406d80da00ec00e8827042a02cc19040b7875e1d0c05b40b3835207540a9406d803a01cc0368215007618bc0bc8455016603a40c2827b0eee0882074c065038205ec40b827a80e701b410a803b026601ca036c215007601b43178b0a80db085401d818b030e01cc0db81790c5e115c22c82e104f21afc188825f024e01b40db82e704f20a2c0a940b795722b142d1813f057902c60428431007603a401d80850c5e2c1c00e8827032206340c08189064610bc5bd80b0810b0074042803b016e03a60db81e6816f021410a8191031a00ec3178b070312209c3ca8323016309f413d8311050e097a052c2fb04450216146833300760c9c0bc8459014a0a0c05b8777105e2dc404287e50f2202c2052c15901d203bc05280b10f521bec1aa428d807602e429e87f501d203bc202882f0a2a02c2039c073030e0c82142c02d18590a0e01d828284af299c11bc55514c5032623880c8846b0dcc11b419783aa065a056c0ad0871054606f8471163e1a1c2f1800702a108465618557158900d601a80ed0c5a20f4042828483d311c432285550609044e0118b42815b2b7c21940ab926a15544994055815602b201cc12d02720b54086803900aa044a0cdc1e900ad064e0448bf280270bb4009404f957a27841ef8a868027149c027826b0326194421a850f06821664027819b176a1584033826504d6095c009825f05fe0bac0c9842d047e08d4108828d0c5e006c0388026851b194403a8b208027004c00b82a084af0a3424b81ff002e0bc20cdc26b0335013e287804f04ca0a52027c50f06822ed42cc856103122c14132806705ca0a3c12b828d06460b54013804f0066006a172c189030210b42cc82fd004e00cc41382e486e32b944af434184ca1df214ac11903a20bb45eb8b990c862ba45cd82d5068200cc092805305290d962b4856300cd05560c5815483f711dc162846080a3014402781fa86c3062c086424f8502093a16fc7e5164d065e0ab82df032d0d7e504806886030cb419980d70672009a17ec2fd06010d7643f8bb086af1a1435d421f88e2087a1a1c34306ea0e045074343929e0dcc4a6424197ae2e4c1d284b10631079e12081e6868309043c740d58482035219bc24107390cae12085328647090431c43218482186218cc24106ad0c4612084ae861309043f54073848201ca0a1c24102850c06120877485fb090427f42fb848216da126c24104990bde12083f685e309041e342d584820efa162c24106110b06120835e850b09041ae425984820a1210dc2410435085e1208780820b090408241ad848206b20ccc2410331039e12080e680cf0904033406584820192066c2410ee502c61208762814700740448859101e1afc00e80a301621b4c16e808917e6232c07e80cc8163007404480a317e6232c160880f042e1afc3ea846308ee02c416e81f9019902c600e808917e6232c00e87d704ea09540ff835b0e3602c41c583a9118902c6394891f0b5627fa051c2c1101e1afc04480b101460b8412c82748583090400e87a31872022405b803b00ea0bf405c80970e2e0b0429984f908ee167c18786d285832e8400e8b3102ce07e40138249106215344c28a310af61024178833d05821ca41c286310c9e10fa160c9cd17862a3a15fc42103920ac45a9814c85130f9414442bd94962b142988ac0857711ac26a42b98a4a149c23042ad8482074430b42a183a21dea0eec6070c162bcc2f081df03ba1124001820a837300b40dc40ab81562ab41b28ac2853b2f6411f414f97b2094c0a740d789b62f6406b428387122b3a11dc283136a08ec19989be847726ec14e88df0fde270415089bd06ee13c423885df0bba2c442d38b190f3e183411d42a1938226ec150893b035706ac5e98bc0854326ec4e084f105420ab44dc8283136a007401d8ace855b2704278829d11be12a41b08b5a85430a0c4da89c106b60e1c1c689b90b2e24ea14ec283066a26d2148c37309e21f82102c2050c450a261f180248507270439483731375098623c831a847726844db8b17135108661208218811b090411482b9047e0c34187808d0475096e23885aa80230e1c0084237895606520cfc6d9033e1b7a119c373122108c61b78b1c82d725bc0b58a548433187c58d41e78ca616dc35c41bf803a2bc20d8c7110e0a10ec36a4177806e0dec1938aa2806f02d41ad898d06ee265c01b89930023079c18d8011002605da01bc1b1128a0d6c0df899d0c5e00dc46d8471064e25f4101c049101106fe0d883e1128906c61ad8bbf133a0c9c4be833511b606760248c0a82e3080c01783ae816b05c40ce8367016a0d8454240b5836206741b0835b182600ec4548ac9066a2c1c582832708ae06fc4ef818d016906fe4988aa30092008c32285db0432288404181bf0b41086645483e115761e1c5de8230842709fc10041b1833a0d841b58ac0833b2aac1ad88b502e20ddc558819d18262ad42368213025227540d8816714be155c01d802d03ca17842ef860b16220b6c16c8303054a0c9c10c83ab09d618d441384ab143908c60c48762843300bc55b840707621d3210ac01d0171084e0b8837715620d6c00e869e836305c41bb8ab1033a0d6c21c419d803a0d8445a83771562304c1ad819d0d3e22e20cec03b06b6) (q (ReplayFast.packedGroup 6 0x25bc255826714aa2dac1ad841702522a0a03dc04100f60994521407b80820a9413589c5018e2a14287800d12de114c2f085df0bfe2c4403d808102ce0b4c167854906b60a6c13f825f0206041c0524081808209ac2388081018e2a14020826b138a12ac016809d019613b403d82a908a6176c28e824b10ea127432f850703790276238804100f60a9413589c5018e2a1422985e10bfe0b440408a81021609fc14d40819786271203dc26914a90106006896f08e2289c02089c5005a07942f185cb00f614740638a850346059c040847103ca177c58884ab0fce152427684250ab901ee5138041138a00b423881e50bbe2c44006896f054e29541528a8907ce2a0c0c8807b14860c2c177854f0a9202061ad821480f70a5c13c4041801a25bc153836114a900360068a89010209cc040800d15122f042f185cb0052271402081a304d2289a020c081001a2a2403d80ef14862f042f185c1138a01042b684ab0bb62bcc104821d0bc217fc2dc809702ce09a404e8299144e066c2968a80813b27145138a430faa0a6c13f828113f6162c5c18a730bfa246a040c07b001a2a240778bc10bc2182c04b82a508e2295415380f1144e09ac4e2816b013a020406e801301f20c0c32c82db097e1c3a07cc82d14a903be0068a8901de29541538265144d03be1378a88808300a404b8a8304a22c32006c00d138a0104513826301dd03d606e868681df0104513800d138a00a4255847110ea290c0f28b690bbe2c441338a55055218d426885310ced010600689c500f600a425584710a0207945b485db0bca08742fb813f148603bc54085d9183e102c07c847f0082084c4fd40ef90f6295400689c5005211c40f285df16221a04541818f0daa04042f185c10556025c52180ef02ea07140a0875306c503be014847103ca177c58886810bc617042ed8b6910f6025c25585cd0ba2174c2f886790d2a03d42a780ef098a0d6c21b836281df13442af84f50ffa03bc17c40f5819614c4102400d88e212ac014807b16d2053c10e86450bbe2c443408a830bb62bdc04b800d144e0fec1ea8a7706c6054a006c6450bca178c2ed85f701ea2bf413f8501001a17640f6804108fe08044fd414f87c22a020a2c3fb04a104d6011825b0b5611d411f821d02f1035648989f904b629b2069c6670dd1031e00e80d308ee0ccc09a832d01aa1d3c0a78721018e0e3c21684270386267a063c333026a034c00e847701aa1d3c196814f0e42022428684b7174a031c245822081ab0cb4199813501a6051406a838f0732053c31b41458942051422f8158828b12841998135067200740698477018e2e942a9838f0a52066421681f91746051402f4135865a00740698477033e03545a5813509160e3c1cc808b0445067e19c80d30a3a126c25084f709f2056419582c503320d34401852f0b1225b41ae841b033d05962c8811502c905160a28afb0a5d088e110853f0435088624487a7048609245ec84b106b1034e19680d30442088c1198439086215842b383f9069e096415c423381a608cc40787d502b20352119c32d04422f6411f82a305d5088e196822117b22d8a110c171003a147424d84450d5900661fc888d00320d4a069c0d3026a128411080d3803a034c29f83330e1209445f382ed0171034e00e8709066611dc111859b16961224069825109160154258808b0631088e00e8709065a0ccc3d38251048e2f642b98b5100a9034e2cd832d08ee2d2c24485730916138c1b280d3048108864078158840b134427a41fd85c6164a0fdca1115921ad449a41ef950a27ec368891a8257046409541eb854608fa0acc4f902b102ae055892e83cf27444ef845111c5072638b84fa838f0a640f7414d899e0e7a06ac47701aa04d206bc49901ad04de1618604826b1f545a540af91ae1b8c5a24065881204dc03280af0e12109c0eb8135012e1c4405787090daa07241de83b50e1e0d1c52484410caa184c0e387070b3a1a6419486a0826b1c4405787090daa072400e86ad077a0ed4387834714920c74220864d0c96195431f85cf0c2619240a681c70e061c142c08706815f0eec1dc813b0d59019609b86d508120194383853905e60b3c40e87050e7624e2032c8030daa1c44158864d0c7e00743568137039210e403282cd05ba02bc3824065854607643f881350e1e148c21d89710e0a126c2c081630f2a1464381822b00ca2d9c5718649070e01d43aa41db87521c2a09bc433081204dc3838ba70e0e1b54167870507920a5c49c823f0ce208a44b64137900610ca095c01d026e04ac0ed4125853e04920eac25714d1070657b836b13c906de2cc820481630e3405840c986de03220d4c4db03f900e600e8038822700c40894017802e07aa050c36f014100de4cd803706fd025604a8b328317022446541858672017a0bdc47308e22b2a0bcca0314ea248c3af85b306bd049e07680b880a300cc0c985ad00a2049a063c4a1018d056627b81fa82ab00c4014896e812714343c14015811e024c032400f802a003c07580ed107a06b2059c0b30cad054e1f88c2e826b007409a4127974602240bd81850b86006c348822b01cd03be2fb8ae705022bf4004805a81d3245c48682330ad502de00e8282816714dc28f865d0d0502161bd803680e70ffc3d48b0280db00ec3178333064e0854039801d010a) (ReplayFast.packedGroup 6 0x208203dc253144101be1f483dd13b500f65528499141d00d62328af50195004e000800306660cd419380350006004c1938335066600f2028c1190fe2207201ec03d00972b1c499804188a22a9201ec55b158224bc2288aa08037001411b8a688027000c01e83330036004c23d8c13173e010455580a1131901060018013007a11ec5cf8c1300360c9c0208a9f014225ea020c003003600f4009847b173e304c19a854f0906114446c892900520102023c4ab143501061e584fd0a51004e0018001003601042ab8333159211941938aa7066a1f8c0094041864e0cd41998035922229942288a5c80370c9c552833512660ccc2288ac6800b15641084001827e0464086800300020ccc1938273022a04e408c82cd007a001400d8047006a01041c3834b0132124a023c1190daa043c117859102961752020c035070e2e7c11e8455058100d600e82bd0e36200c16f8244803701941ca82bd0636006c05e84590a8500160968119003a099c199827305261cac0028248803710e421582bc800b0ba438d8065057900060018333000200145068335064e23bc2288a06800b0c9c09f8333000a2b245268aa317b609ac55d84871471001619a833308d6001449a8047004607ec3438b0f02c100161938335027e2f6c13585e7125a240c47d8487124d000609f826706c2000c199801b000200a44ac894d12a6263414080050bd2016a00dc33506660c9c00d89310a62240a00dc47303c6178c2dc857f165a281a009c93300de2442007c3330005003619a8002801708fc2ce81c880072a1c007896f02aa2f042ed8af70082002c01a8003142e13941598a27003606bc521400b950e003c4b78bc10bc617042ed8ae7006a1c3c00581b3150a000c50b8a55001a27140b580c914ee094c28484e5043a27ec15281f10372001c25f86bc801b2a1c007896f1782176c57b8155001a290c009826b144e006c020ca7707260d8c254817300fa03241a2821f16562a0a00dca87001e25bc5e085db15ce002c5428003142e094c284821d13f612143ee401380f60036543800f12de2f042ed8ae7006a1c3c0aa800b150a000c50b826304e2289c5448501093a0f2c53b8253027a002c001800d142d003e0018a1700162a14007891b0fde176c573801b096e004c020804b0ada203a025c003142e003c0058a8512361fbc2ed8ae7003612dc00980410322117c22b845b0096014409789c480a32a240288003142e01ec185877105dd01ee00586a680a3117c1a683e1079a2a02025c19100162a1434f853d01ba033c431832514e501060018a17001e002c542891b0fde176c573801b096e004c0448a83071e0f0c4e2804107ce2a22020c003142e0224007800b150a246c3f785db15ce006c25b8013071e0f0c4e28a83096a0f6c0498a8080272a1c52a800f1236008c53b8013185a2a0a009c05114aa2a1c53b84a900820d6c0258a8714ee12a4020835b025e2714007891b00f600740058a850fde178c2e580230172059c009811080f700743d18c3880a329545438a77095201041ad804b001e002c542891b0fde176c573801b08be2a2409789c507c22a0400e80b90f461cb41e9404b950e00d44184041950e003c0058a8512361fbc2ed8ae70036177c58881b309922dac2a7880f1511006e0058003142e1ef407e8040801f000c50b808900162a140768033032620840288167138a003c52a804b071e06040c481ad003603cc3bf404b950e002c0d98003142e0e2c2728a83054a156c0dc400f8006285c0768051138a02244108033001e03ac3ab801b15060e3c129822b07b604145404041843a07ba01ac04100162a1401a891b004606cc0018a17043a08a43ef89fa806b002c395802f09d6000c50b804b09ca00d43ac80890c4600cc41081b70b3a0e3c416875714a9012e030802f0006285c020821d045208b411580fb047227ec02580330c4e064a025c00b150a1214543896f02aa2f0438386ad0576176c0258ae7038e0392020c4eb0016000c50b8253047e167427d8759006b2a1c53b84a912de0d8c32d400d843a08a40f7400b8672246c543800b04b627ea005c00303f2285a001ca87095600340058041123600d452a807b01da01fc54480c7150a20a40ee85db15e6082c5ba800300f229dc28b8a830ab6087c16c835b02ce2c8a03fc4ab08e2155c03f8af30416000c03c81e50bc2177c3058b1105b22dac0b3835b179101fe2ab86070cd60b645b5816706b6049a03dc00d010100d600680810082246c01a800a8083002c00684ab08e2008c03d896f03c2176c2f18af30b72082c00380790082295461e862c808300340118471013a290c0f085db15e62dd453b80410956081c268820b000e17dc573800b00f625bc43a807f144e09ac052407f841601fc003820705ae093c28180ef8af2089a052c02308e207842ef8b110bc2182c544855716d60b641ad816701ea2d7a04ec00b00f604ac4b7407b801a01ea040c96f00f7206c5bc40418046002c00684ab08e207840658b5b0bb60d6c5798b79041625bc03c813b0c761abc52a855b1505002e00684ab08e22714016800b123607942ed8af30416001c404400b938a00b400684ab08e207942ed8af316f2082c4b7800b00f20422006c04100f600340408a131501020654483e11389003603d8a8900ae177c5888041001a)))) (q (q (ReplayFast.packedGroup 6 0x1bdc49c86c106ae073c29181ca801f074408c800b001e2f34017817109b601fc5fe83390e5608fc345802a803301d40388bdd0456050a007c053179a08fc117813100ea0ab2006c06f10dd001600281d48017002c007800d054600645e680648033003401786ad04721c04060831500321c2420b8251012e110a00cc00b005e003411c82a30fe2076418a84f907320e3c045862d0ade009c4c28810801b1f1c0058707047e017c04b802f0d5a031c14b800d01c2171c3078307059a09f43468050801b002c49c8297047e017c18a80c700c2009c2c480390e4a14fc0328b268017002c0178ac7001a08e426e805f0c7a00641ad80b502fe1f1c14b80808033006c006823900320a5c014401b801a137431e84190e210066006823900162b1c39584eb149a24e43458229144212ac40a400d80162b1c0f5800d003201ac0058ac709d6205200cc00b158e02d40058ac7005e10241c1837d006e0a0c001400d80162b040328bcd047d002e24d87e5001608e426e863d0032003400d802985e61c1a00dc939103a22ac416400d8032126c00584dd0c7a00342ad87108033126c005823909ba18f43838711083214e2008c31500261c42005c00d093613ac00d8069007a000c03d801b007a000c034800d09d600d4005816d02ba0c9c4e8400b803600640068035070613ac235803d163e177c58882310bba169c2ed8af3000600a4034804f0196002c5bc866505ea14ec02a8929125e004449680f7013e0314306849f090203ba02ac0350036018a005c01b001601a403188f6809f006c00c846b163e17742d384eb15e900d600d801908d62c7c2ee85a7001a13ac0d2401b803600d40018169005e11ac027805509d600342ef8b11041a1ca41be835b0f4602e4001816707be01cc494892d111a24ba039c11d014d015624d809700c200d400184eb02d217742d381a1005e08fc35687010b3a038434c85c507421c2a027c035000600340278729000600bc1ad837d00aa2b6c4ee404f806a000c275800d02d2177c588820d093600bc048835b1016013c4e94047880a2dc43eb4035803611ec609802f0506025c006849b08d61f9411f86ad0e02167406084fb0d3213345da870b039a038c27e850d044a17142e38073095617c4327870d05f2301419f836c8037006c19a801b00060034017872906b60d9c0bf80b900aa063401a401b8016022400d804700060a243084047803606d4006802f09d60a0c02384ab019602ac5ad835b00d9011e4d58a25143e286c254836b03d1006e006846b005e13ac00d800300260a0c04c84a9008d026626186730bca20a200dc031001a00bc275809909561ca4065835b0c76006a04cca25143e0df42aa81f4811304bc24d81b5001a11ac2758b3b0bc6177c30e8b110162000c18b820d06b600d4027c08b04da1dba01ac00313960fa4557400b893600d4044800a806b003424d846b09d60064034803d00062c7c2ef85dd1622169c1188035093e004c22684c504a6274c0318928801b0034027893280430464086400d80420032027c021000613ac0ae80988043008404e8297062a013c1978026809f008404e849b009e1da2010c09d149e11ac04d8a0f007a13ac3f0835b043204ac499802113c10276552846b09d630ec1c88668809f00f4197804f00722782027c933007a0c54235802f021e2024027811d1872059c0e1409b8f0a1f1a04cc3271549008601084eb09ad01ee009803480c711ac00c80a70f6e026c08e403580322f042ee85a70bbe2c442ed862108e200a401a84c7098624c41ad8177016a11342558049063e0e6c510403d862a018c01e80c70ff61ca2031c063007b017c00c84eb007a11d42758b1f0d52177456386f9154900f623a831d163e1aa42ee8ac7118e00f2031c72900f611d418a8069168a25fc03185ab0685018e128835b00be035c031817d043501ee18a806900be006401380d70e520d6c1c0897f04a20d441fc89a680d30ce4034406b895212ac03d8aaa80d3017c275801900d6003418a847507021f640b485dd0b4e01a2035c05f003201ac2758099158e196c2548253155502662358029166a177c2ee8b110b4e183424f844d08fe13145c18a0e80d7017c2758019005201ac5118a2108d62cd43fc865a80d701ac3008ac680d711ac58f85df0bba2c442d38b1900d330ec306803c80bf01a419980990006017c00c8069018e01ac27c84dd07d20f7435489e1066e2af2035c4eb159624d434b8a2480bf01a404c8239045201ac02f4099867201a2048c729000501a611c87c700d2137431e872b047224e403880750246049440980d1055a2064302833501221ac2034c4dd0c7a08e403487c7010320e449c812316422072035c2970f8d01a614b82390f8d006604e8991010201a400c84eb012605a42ee85a703420262034c09302d2178c30e85b9062a055446c806900d61fdc02186410885027604e88d90a3a024c1f48941027e06744bd832d0d25027628e814706721a4a00cc15b00320874387832d065e23644c6809308ea263c3f785ab014e1ca42ed894d000e12f45798b170412254200cc97b0032031c19c8991033a236200ccbd901260c5419d8147131e024c18a87290d260d6c4bf8251003204f40f94099865e25ea049c96f066626344b78335064e2364228897a8103031c4c6407f94fa) (ReplayFast.packedGroup 6 0xabc301867e801b00344618182804f02fc2ca8061004d00be08c8064805b018c0eb814d0e1500a61cc8038804b09f442982748047036427380e70d95004e1f587290025006e2d2804500920fba00cc021002f0a8c00c815705ba005c13e89b30af6028c164401980aa085416e80190f2a2db45a0820f1426124200cc01700c600641de81d68033300410a835b000e10cc362401394ea27341018922801f003c03180610e16075c0618026801f006402a400780d20cd400380210369001e19a806900da0e241c68013000e006c499892f11c624a4142800e8037001c009801b064e01a4063806d07120e340118b3b0bc616e45968aa114ba27441428a9e80470104563400780260c9c19a806900da0e240038aad13a624a426f8a9e800f01a400d847b04d201b401d8035064e0cd40638389000e24cc498892711f611c42548b3b090617942ec84fd0a0a14a4496889b05da00dc1e94007803601a40098327018e01b41c68007001210440114007804a2a9455089d108e22cec40486cd0bb6104c00381c0804b01242288023958e27a44ef401380360c9c19a8069018e0c54036838906b6004c025821f094e12a42558aab1252286c2f380fd1415006e18a806900da0e241ad8029155e2b2c254801b027a004c49a8023043d006e0148025005a00a4034802f004a01b41c68389155e0d6c01d817b101a176c57b803d037e08a400d403d959612a45628a25043e020c2a7806a805f00a40128069159601b41c68ac507122abc1428a6900b601a4014806d07122abc012838d158a2b2c1428a69005a00ec59d85db15ce2bdc0178079010600f45128077030e006c115892b020a011c1e7402f805201a45288a11159601b41c48aaf09520e34562835b068a0fcc55f832714260ccc5538059005e2b22014c02100d201b41c4835b071a05ec199806f00ae229455489dd1582077c254802d0bb6205410f84ed064e2a8424185310051015e2aa83e713a62c0433985e500ad01be4f083e7158501ae207834480d30c9c028c05117b20152033c2a30029005e40180148017002c00b401b8016006a031c00b0e1d017e00588308073002c01c405b801606ba02ac00b02b5005605d800b80160054028405382322fd2028c3b503ad013e1d186ca80670ef41b880e28057046c01f4027877a2bbc4af4019865e2f6200bcbd90d1d005600a84db100618f411f832d0879005600a84db002e0064019872b0fca1ffc01585950d362ccc2718327004e142421181a703a202b45d081ff056a2f2c09b8a130476100c6008a5707be29aa015c0330ffe0064099823f087a036417b829f15c200ac269843502c60adc0568c01103a0352019c30105460cb414e4019802a051c00c83310f621a6a00cc7ff047e0cbc21e401589b6046408d80550f16136c00b80150b32015436d80530b3a014408d81190af6002c2158bc504c2116400c804f02be0b1c16480ff04aa2e54129854115f100664b280330031015608d84db002e04540d44053802a166408c80530fa61a82029c0150b32046c08c84db0db61e2c00a85990b3a014408d81190af6136c00b800b00b6014c02a804f04d6057c163405592ca295c3548a6c80a7136c00b80150b32016c2ce80510236002c02a805280b7046421540558232013c08a815f0a821642029ca6f09f204fc00c85311481014600a859d0b3215ec26d801702320bbc08a84290236099c0af8541012a0b2a00ac4db002a13ea00ec01d015e0dec4914015827e0c04010813d0666009c2478119018e002c08a811b16ae164402881710b2204e4096811907260e6400a83fd02c90146005816303fa10cc1cc8170803b02bc1ba8b448037007400d4047803a011a027c01d01a5013600e81d2807b00744654039803a153201bc01d038500d600e883c806320942a4402f8502013402d400f81d20ccc007401b848a065c60b400f8032244448b84f10e1e244401a801b0fca00bc48b803111aa00ec413818b001e0a0c058888f0e96244a018c1ab003100be01780191222245c278870e8037245c488890d0062006414888ed06e613c400d4035803224444798035121a00c448b84f1046900d648b88f3122212ac01a80190cda0c9c487403592220d6c1bd806d11a900ce0d5846b066a245c06f87b6801f003c017803501720e343eb8033006e00e45bb81eb004d00e601b80330946003c01780350cf6166405c842707161f5c26e80c70ae20cb401c8185011a12e40664039805e04bc26e80670386093405c8239071a1f5c33188e1026a268a01bc3390067003c01780350cf602e41c687d70b321a645be830901b600cc0438142801f00d421680370432003a01bc0370546166401a8191047e2df4063868c806f00d421682eb047e01b426e8027045e0c8c344863c806b19ec59380c70cf62c9c5c7863c805312ec059401b862a065425588f3162e0cea00cc019066a2964532872906e629c200cca710052006405b801b0e1e299400e81d7076e076c121402988e224545328a5906e616a200dca6514e2006c0dd8a58803729c400e801b0952297c1418018803700745328a71003613ac5ad89148037021414180b4803329c44b38a6500320cd40a889148033259c3548a58801f002c5e6802f00e201d45ee800f066a0ce41978143011e1f943958841047e00640928599087a)) (q (ReplayFast.packedGroup 4 0x2a417481b08003000400a830f00aa087440f82dd05d21c4436a870500ca103401482bf16d2045a000c067001e001c1998315002a0c3402a800300c60c9c0eb805117b200040da8093039a009c016870b04f2079c10b807d10561aac00d40038006001c0028003002a0a8c004c01500aa003c0298803064e1b54032800b002205ba002c2cd002a0b7417382e90daa1c4438281d70a760714361400380ce000c002801504d6143c02a8003001e1bac40381d90782047c0908313004a15ec00b803f03ed001613e8021005e00a413e802f0aea0014388400384ce09a41f58003012e003c0318a1303ae23840198043014d000e02d800308ea003c08981e10e52178c30e8009028a0032004c36907d2208a001c3eb001e044c0f185e30b7200d4196800300260d8c00e87350072054406f801f0d9229d4004805c802700d4001832d07d6003c08981e30bc616e4009803102a200e2018c035065a003c00980030226092c46b875b12321cd447a80310d6d00d601a87fb0e4614c44604035806a0fac2d5803b006e1c2201dca01140a14c44f94039927a17f44b54037801e11f401f833b072627f4027825d069100d600788d7124624840d58002803b00745a2403187d6078c2f185c10bb62bcc007876b11ae248c49288f509de00c45bc8c210aa2) (q (ReplayFast.packedGroup 2 0x54010804d170a00bc38d805f1331000e0338001000609d400a82dd05d20b9c002400780ce000c13c82770002046400a82dd05d2001602f840c8003000c033800104ea00840178009072e0cf400a800304ea0084007800900aa076401580230059000603380010006005401082790a3a0064186800f0292) (ReplayFast.packedGroup 0 0x700ce000400182730232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19934 : (runProg 6 (evenMask 217) (s19934,get4 s19934 0) p19934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h22 h26 h76 h82 h84 h86 h88 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4189 u20 20) u22 22) u84 84) u86 86)
  have u81 := (R (R (R (R Z4190 u20 20) u22 22) u84 84) u86 86)
  have u33 := (R (R (R (R Z4191 u20 20) u22 22) u84 84) u86 86)
  have u97 := (R (R (R (R Z4192 u20 20) u22 22) u84 84) u86 86)
  have u90 := (R (R (R (R (R Z5194 u20 20) u22 22) u26 26) u84 84) u86 86)
  have u42 := (R (R (R (R (R Z5201 u20 20) u22 22) u84 84) u86 86) u106 106)
  have u43 := (R (R (R (R (R Z5202 u20 20) u22 22) u84 84) u86 86) u107 107)
  have u48 := (R (R (R (R (R Z5204 u20 20) u22 22) u84 84) u86 86) u112 112)
  have u60 := (R (R (R (R (R Z5206 u20 20) u22 22) u84 84) u86 86) u124 124)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u59 := (R u63 (R u60 (R u43 Z3024 43) 60) 63)
  have u64 := (R u63 (R u60 (R u48 Z3270 48) 60) 63)
  have good : Claims4 f s19934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6270,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z969 u81 81),Z7359,(R Z969 u81 81),(R Z969 u81 81)⟩,Z2343,Z3589⟩,⟨⟨(R u1 Z211 1),(R Z6564 u118 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1343,(R Z7748 u104 104),Z1343,Z1343⟩,(R u49 Z2595 49),Z3854⟩,⟨⟨(R u65 Z441 65),Z6821,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u127 (R u79 Z1599 79) 127),(R u49 Z2921 49),(R (R (R (R Z5193 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z706,Z7012,Z706,Z706⟩,Z1943,(R u127 Z3251 127),Z6026⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6324 u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,(R Z7471 u104 104),Z1142,Z1142⟩,(R u48 Z2364 48),Z3642⟩,⟨⟨(R Z272 u22 22),Z6628,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u76 Z1426 76),(R Z7778 u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u100 Z2679 100),Z3886⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z6845,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u100 Z1797 100),(R u60 (R u42 Z2968 42) 60),(R (R Z5267 u20 20) u84 84)⟩,⟨⟨(R u15 Z728 15),Z7057,(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z2002 u47 47),Z3317,(R Z6076 u104 104)⟩⟩,⟨⟨⟨Z88,Z6434,Z88,Z88⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z7639,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R (R u48 (R (R Z2477 u44 44) u47 47) 48) u64 64),Z3733⟩,⟨⟨(R u15 Z308 15),Z6692,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1493,(R Z7827 u104 104),Z1493,Z1493⟩,Z2774,(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R u76 Z608 76),(R Z6894 u104 104),(R u76 Z608 76),(R u76 Z608 76)⟩,Z1887,(R u127 Z3152 127),(R (R Z5385 u22 22) u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z7126 u118 118),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2083,Z3378,Z6124⟩⟩,⟨⟨⟨Z141,Z6496,Z141,Z141⟩,⟨(R u90 Z1315 90),(R Z7712 u104 104),(R u90 Z1315 90),(R u90 Z1315 90)⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3774⟩,⟨⟨(R Z376 u24 24),Z6738,(R Z376 u24 24),(R Z376 u24 24)⟩,(R u90 Z1532 90),(R u127 Z2847 127),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R u79 Z659 79),Z6982,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1927,Z3209,Z5960⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z7156 u104 104) u118 118),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,(R u42 Z2146 42),Z3493,(R Z6164 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6282,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z7368 u118 118),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,Z2348,Z3601⟩,⟨⟨(R u65 Z226 65),(R Z6576 u104 104),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1376,(R Z7753 u104 104),Z1376,Z1376⟩,(R u113 Z2621 113),Z3864⟩,⟨⟨(R u65 Z450 65),(R Z6827 u118 118),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1631 u24 24) u64 64),(R u113 Z2940 113),(R (R (R (R Z5199 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z712,(R Z7016 u104 104),Z712,Z712⟩,Z1957,(R u127 Z3255 127),Z6038⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z6336,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 Z1156 88),Z7591,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2383,Z3661⟩,⟨⟨Z282,(R Z6642 u104 104),Z282,Z282⟩,⟨Z1456,(R Z7799 u104 104),Z1456,Z1456⟩,(R u49 Z2706 49),Z4763⟩,⟨⟨(R u76 Z593 76),(R Z6856 u104 104),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u100 Z1847 100),(R (R Z3012 u106 106) u124 124),(R (R Z5316 u22 22) u86 86)⟩,⟨⟨(R u79 Z744 79),Z7071,(R u79 Z744 79),(R u79 Z744 79)⟩,(R Z2027 u104 104),Z3321,Z6092⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6446,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z7650 u118 118),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u49 Z2510 49),Z3758⟩,⟨⟨(R u79 Z328 79),(R Z6704 u118 118),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1497,(R Z7831 u104 104),Z1497,Z1497⟩,(R Z2778 u22 22),Z4868⟩,⟨⟨(R u76 Z612 76),Z6900,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1900,(R u127 Z3163 127),(R (R Z5396 u22 22) u86 86)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z7133,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u43 Z2095 43),Z3397,Z6134⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z6524,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u90 Z1321 90),(R Z7717 u104 104),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u49 Z2544 49),Z3800⟩,⟨⟨(R u88 Z382 88),Z6747,(R u88 Z382 88),(R u88 Z382 88)⟩,(R u90 Z1539 90),Z2855,(R (R Z5079 u22 22) u86 86)⟩,⟨⟨Z683,(R Z6990 u118 118),Z683,Z683⟩,Z1931,Z3216,Z5984⟩,⟨⟨Z934,Z7167,Z934,Z934⟩,(R u42 Z2156 42),Z3500,Z6242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6292,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,(R Z7382 u104 104),Z1065,Z1065⟩,(R u48 Z2352 48),Z3618⟩,⟨⟨(R u65 Z237 65),(R Z6596 u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1388,Z7758,Z1388,Z1388⟩,(R u113 Z2632 113),Z3874⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z6832 u104 104),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,(R u88 Z1650 88),(R u113 Z2952 113),(R (R (R (R Z5207 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z717,(R Z7021 u104 104),Z717,Z717⟩,(R Z1972 u104 104),(R u127 Z3260 127),Z6054⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z6346,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1162 88),(R Z7605 u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R (R Z2396 u106 106) u112 112),Z3675⟩,⟨⟨Z291,(R Z6652 u104 104),Z291,Z291⟩,⟨Z1471,Z7812,Z1471,Z1471⟩,(R u113 Z2739 113),(R (R Z4775 u20 20) u84 84)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z6866 u104 104),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u100 Z1854 100),(R u60 Z3086 60),(R (R Z5354 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),Z7106,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2033,Z3326,Z6100⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6460,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z7672 u104 104),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u49 Z2518 49),Z3762⟩,⟨⟨(R u79 Z340 79),Z6713,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,(R Z7842 u118 118),Z1504,Z1504⟩,(R u63 Z2815 63),Z4895⟩,⟨⟨(R u15 Z634 15),(R Z6939 u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1918 u97 97),Z3182,Z5717⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z7138 u104 104),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R (R (R Z2133 u97 97) u106 106) u107 107),Z3455,(R Z6144 u104 104)⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z6536,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u90 Z1330 90),(R Z7730 u118 118),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 (R u18 Z2548 18) 49),Z3816⟩,⟨⟨(R Z401 u104 104),Z6781,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1553,Z2871,(R (R Z5087 u22 22) u86 86)⟩,⟨⟨Z691,Z6995,Z691,Z691⟩,Z1935,(R Z3225 u118 118),Z5996⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z7331,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,Z2295,Z3536,Z6254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6312,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z7451 u118 118),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u48 (R u42 Z2360 42) 48),Z3633⟩,⟨⟨Z251,Z6616,Z251,Z251⟩,⟨(R u60 Z1401 60),(R Z7766 u118 118),(R u60 Z1401 60),(R u60 Z1401 60)⟩,(R u113 Z2636 113),Z3881⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z6840,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,(R u100 Z1750 100),(R u113 Z2958 113),(R (R Z5259 u20 20) u84 84)⟩,⟨⟨Z721,(R Z7032 u118 118),Z721,Z721⟩,(R (R Z1976 u104 104) u118 118),(R u127 Z3292 127),Z6064⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6416,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1217 88),(R Z7615 u104 104),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R (R Z2400 u106 106) u112 112),Z3696⟩,⟨⟨(R Z297 u86 86),(R Z6668 u118 118),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1482,(R Z7819 u104 104),Z1482,Z1482⟩,(R Z2750 u118 118),(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z6873,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R u108 (R u100 Z1864 100) 108),(R u63 Z3127 63),(R (R Z5362 u22 22) u86 86)⟩,⟨⟨(R u79 Z752 79),Z7120,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u48 Z2044 48),Z3357,Z6112⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6478,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1267 90),Z7694,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2527 113),Z3767⟩,⟨⟨(R u79 Z346 79),(R Z6724 u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1525 u22 22) u26 26),(R u127 Z2837 127),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u79 Z648 79),(R Z6975 u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,(R Z1923 u97 97),Z3196,Z5829⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z7151,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,(R u42 Z2142 42),Z3465,Z6156⟩⟩,⟨⟨⟨Z194,Z6548,Z194,Z194⟩,⟨(R u90 (R Z1338 u82 82) 90),Z7744,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,(R u113 Z2570 113),Z3829⟩,⟨⟨(R u1 Z426 1),Z6808,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u63 (R u15 Z1573 15) 63),(R u88 Z2903 88),Z5160⟩,⟨⟨Z696,Z7000,Z696,Z696⟩,Z1939,(R (R u63 (R (R Z3247 u47 47) u59 59) 63) u64 64),Z6008⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z7349,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,Z2326,Z3555,Z6262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6272,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1037,(R Z7360 u118 118),Z1037,Z1037⟩,Z2344,Z3591⟩,⟨⟨(R u1 Z213 1),Z6566,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1355,(R Z7750 u104 104),Z1355,Z1355⟩,(R u49 Z2597 49),Z3858⟩,⟨⟨(R u65 Z446 65),(R Z6822 u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1606,(R u49 Z2930 49),(R (R (R (R Z5195 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z707,Z7013,Z707,Z707⟩,Z1944,(R u127 Z3252 127),Z6028⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z6326,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1151 u24 24),(R (R Z7472 u104 104) u118 118),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u42 Z2366 42),Z3644⟩,⟨⟨(R Z273 u22 22),(R Z6632 u104 104),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z7779 u104 104),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u100 Z2685 100),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6846 u118 118),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u100 Z1798 100),(R u60 (R u42 Z2977 42) 60),(R (R Z5277 u20 20) u84 84)⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z7058,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,Z2015,Z3318,Z6078⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6436,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z7645 u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R (R u48 (R Z2478 u47 47) 48) u64 64),Z3735⟩,⟨⟨(R u15 Z309 15),(R Z6696 u118 118),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1494,(R (R Z7828 u104 104) u118 118),Z1494,Z1494⟩,(R Z2775 u22 22),Z4838⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z6895,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R Z1894 u33 33),(R u127 Z3153 127),(R (R Z5389 u22 22) u86 86)⟩,⟨⟨Z758,Z7129,Z758,Z758⟩,(R u43 (R u42 Z2084 42) 43),Z3380,Z6126⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6506 u104 104),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u90 Z1317 90),(R Z7714 u104 104),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2541,Z3793⟩,⟨⟨(R Z377 u24 24),(R Z6741 u104 104),(R Z377 u24 24),(R Z377 u24 24)⟩,(R u90 Z1533 90),(R u127 Z2849 127),(R (R Z5072 u20 20) u84 84)⟩,⟨⟨(R u79 Z660 79),(R Z6985 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1928,Z3210,Z5966⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z7157 u104 104),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,(R u42 Z2153 42),Z3495,Z6166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6286 u118 118),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z7370 u104 104),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u48 (R u42 Z2349 42) 48),Z3602⟩,⟨⟨(R u65 Z227 65),Z6580,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1381,Z7755,Z1381,Z1381⟩,(R u113 Z2622 113),Z3866⟩,⟨⟨(R u65 Z452 65),Z6828,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u88 Z1643 88),(R u113 Z2943 113),(R (R (R (R Z5200 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z714,(R Z7018 u104 104),Z714,Z714⟩,Z1959,(R u127 Z3256 127),Z6040⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6340,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),Z7596,(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2384,Z3663⟩,⟨⟨Z284,(R Z6644 u104 104),Z284,Z284⟩,⟨Z1464,(R Z7800 u104 104),Z1464,Z1464⟩,(R u49 Z2707 49),Z4767⟩,⟨⟨(R u76 Z594 76),(R Z6861 u118 118),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u100 Z1848 100),(R u127 Z3057 127),(R (R Z5340 u22 22) u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z7075 u104 104),(R u79 Z745 79),(R u79 Z745 79)⟩,(R Z2028 u104 104),Z3322,(R Z6094 u118 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6448,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1235,(R Z7669 u104 104),Z1235,Z1235⟩,(R u49 Z2511 49),Z3759⟩,⟨⟨(R u79 Z331 79),Z6708,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1499,(R (R Z7832 u104 104) u118 118),Z1499,Z1499⟩,(R Z2779 u22 22),Z4873⟩,⟨⟨Z618,Z6920,Z618,Z618⟩,Z1901,(R u127 Z3164 127),(R (R Z5411 u22 22) u86 86)⟩,⟨⟨(R u15 Z766 15),Z7134,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2102,Z3418,Z6136⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R Z6526 u118 118),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u90 Z1324 90),Z7719,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 (R u18 Z2545 18) 49),Z3810⟩,⟨⟨Z390,Z6767,Z390,Z390⟩,Z1542,Z2859,(R (R Z5080 u22 22) u86 86)⟩,⟨⟨Z688,Z6992,Z688,Z688⟩,Z1932,Z3219,Z5989⟩,⟨⟨Z935,Z7169,Z935,Z935⟩,(R (R u42 Z2159 42) u44 44),Z3517,Z6244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z7387,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u42 Z2355 42),Z3619⟩,⟨⟨(R u65 Z238 65),Z6600,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1390,Z7763,Z1390,Z1390⟩,(R u113 Z2633 113),Z3875⟩,⟨⟨(R u76 Z486 76),Z6835,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1655,(R u113 Z2953 113),(R (R Z5238 u20 20) u84 84)⟩,⟨⟨Z718,Z7024,Z718,Z718⟩,(R (R Z1973 u104 104) u118 118),(R u127 Z3261 127),Z6056⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6348,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1171,Z7611,Z1171,Z1171⟩,(R (R Z2397 u106 106) u112 112),Z3680⟩,⟨⟨(R Z294 u86 86),Z6658,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1478,(R Z7813 u118 118),Z1478,Z1478⟩,(R u113 Z2743 113),(R (R Z4776 u20 20) u84 84)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z6867 u104 104) u118 118),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,(R u108 (R u100 Z1858 100) 108),(R (R u60 (R (R Z3092 u44 44) u59 59) 60) u64 64),(R (R Z5355 u22 22) u86 86)⟩,⟨⟨(R u79 Z749 79),(R Z7116 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u48 Z2038 48),Z3351,Z6106⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z7676 u118 118),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3763⟩,⟨⟨(R u79 Z341 79),Z6719,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,(R Z7849 u118 118),Z1510,Z1510⟩,(R u63 Z2824 63),Z4902⟩,⟨⟨(R u79 Z645 79),(R Z6964 u104 104),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1919 u97 97),Z3186,Z5793⟩,⟨⟨(R u79 Z786 79),(R Z7145 u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,(R (R Z2134 u97 97) u106 106),Z3456,Z6146⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6540,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u90 Z1333 90),(R Z7734 u104 104),(R u90 Z1333 90),(R u90 Z1333 90)⟩,(R u49 (R u18 Z2550 18) 49),Z3817⟩,⟨⟨Z406,Z6782,Z406,Z406⟩,(R u63 (R u15 Z1563 15) 63),(R (R Z2883 u24 24) u64 64),Z5140⟩,⟨⟨Z693,Z6997,Z693,Z693⟩,Z1936,(R Z3227 u118 118),Z6000⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z7333,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,Z2300,Z3539,Z6256⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6316,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1075 u81 81),(R Z7461 u104 104),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u48 (R u42 Z2361 42) 48),Z3635⟩,⟨⟨Z262,Z6620,Z262,Z262⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),Z7767,(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,Z2647,Z3882⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z6841 u104 104),(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,(R (R Z1763 u97 97) u106 106),Z2961,(R (R Z5260 u20 20) u84 84)⟩,⟨⟨Z722,(R Z7034 u118 118),Z722,Z722⟩,Z1977,(R u127 Z3294 127),Z6066⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6418,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1218 88),(R Z7617 u104 104),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3710⟩,⟨⟨(R Z298 u86 86),Z6670,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1490,(R Z7820 u104 104),Z1490,Z1490⟩,Z2755,(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R u76 Z605 76),Z6890,(R u76 Z605 76),(R u76 Z605 76)⟩,(R (R u100 Z1867 100) u104 104),(R u63 Z3128 63),(R (R Z5364 u22 22) u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z7121 u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u48 Z2045 48),Z3359,Z6118⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6488 u118 118),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1268 90),(R Z7695 u118 118),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2530 113),Z3769⟩,⟨⟨Z349,Z6728,Z349,Z349⟩,(R (R Z1526 u22 22) u26 26),(R u127 Z2840 127),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u79 Z656 79),Z6978,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1924,Z3197,Z5954⟩,⟨⟨(R u79 Z792 79),(R Z7152 u104 104),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u42 Z2143 42),Z3488,Z6158⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6556,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z7745,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R u113 Z2575 113),Z3830⟩,⟨⟨(R u65 Z434 65),(R Z6811 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u127 (R u79 Z1589 79) 127),(R (R Z2906 u104 104) u118 118),Z5164⟩,⟨⟨Z702,(R Z7002 u104 104),Z702,Z702⟩,Z1940,(R u127 Z3248 127),Z6016⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z7355 u104 104),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,Z2329,Z3557,Z6264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6278,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1044 u17 17) u22 22),Z7361,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,Z2345,Z3596⟩,⟨⟨(R u65 Z221 65),Z6568,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,(R Z7751 u104 104),Z1369,Z1369⟩,(R u49 Z2598 49),Z3860⟩,⟨⟨(R u65 Z447 65),Z6823,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1628 u24 24) u64 64),(R u49 Z2932 49),(R (R (R (R Z5196 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z708,(R Z7014 u118 118),Z708,Z708⟩,Z1948,(R u127 Z3253 127),Z6030⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),(R Z7473 u104 104),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u42 Z2367 42),Z3649⟩,⟨⟨Z275,(R Z6637 u104 104),Z275,Z275⟩,⟨Z1447,(R (R Z7780 u104 104) u118 118),Z1447,Z1447⟩,(R (R Z2695 u84 84) u124 124),Z4756⟩,⟨⟨(R u79 Z550 79),Z6847,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1817 u97 97) u107 107),(R u90 Z2998 90),(R (R Z5282 u20 20) u84 84)⟩,⟨⟨(R u79 Z742 79),Z7062,(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2024 u104 104),Z3319,Z6080⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6442 u118 118),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z7648,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R (R u48 (R (R Z2479 u44 44) u47 47) 48) u64 64),Z3739⟩,⟨⟨(R u15 Z317 15),Z6698,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1495,(R Z7829 u104 104),Z1495,Z1495⟩,(R Z2776 u22 22),Z4848⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z6898,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,(R Z1896 u33 33),(R u127 Z3154 127),(R (R Z5392 u22 22) u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z7130 u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u43 (R u42 Z2086 42) 43),Z3392,Z6130⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z6510,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u90 Z1318 90),(R Z7715 u104 104),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u49 Z2542 49),Z3794⟩,⟨⟨(R Z378 u24 24),Z6742,(R Z378 u24 24),(R Z378 u24 24)⟩,Z1536,(R u127 Z2850 127),(R (R Z5075 u22 22) u86 86)⟩,⟨⟨Z669,Z6988,Z669,Z669⟩,Z1929,Z3213,Z5968⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z7159,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,(R u42 Z2154 42),Z3496,Z6168⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6288 u118 118),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1063,(R Z7380 u104 104),Z1063,Z1063⟩,(R u48 Z2350 48),Z3613⟩,⟨⟨(R u65 Z232 65),Z6588,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z7756,Z1382,Z1382⟩,(R u113 Z2623 113),Z3868⟩,⟨⟨Z455,Z6829,Z455,Z455⟩,(R u88 Z1646 88),(R u113 Z2946 113),(R (R (R (R Z5203 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z715,(R Z7019 u104 104),Z715,Z715⟩,Z1968,(R u127 Z3257 127),Z6042⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z6342 u118 118),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1159 88),(R Z7598 u104 104),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2394,Z3665⟩,⟨⟨Z286,(R (R Z6648 u104 104) u118 118),Z286,Z286⟩,⟨Z1465,(R (R Z7801 u104 104) u118 118),Z1465,Z1465⟩,(R u49 Z2719 49),(R (R (R (R Z4768 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z6863 u104 104),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u108 (R u100 Z1852 100) 108),(R u127 Z3062 127),(R (R Z5341 u22 22) u86 86)⟩,⟨⟨(R u79 Z746 79),Z7081,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2029,Z3324,(R Z6096 u118 118)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6454,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z7670 u104 104),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,(R u49 Z2514 49),Z3760⟩,⟨⟨(R u79 Z334 79),(R Z6710 u118 118),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1500,Z7839,Z1500,Z1500⟩,Z2806,Z4878⟩,⟨⟨(R u15 Z621 15),(R Z6925 u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1905,(R u127 Z3166 127),(R (R Z5416 u22 22) u86 86)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z7135 u118 118),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R (R (R Z2130 u97 97) u106 106) u107 107),Z3451,Z6138⟩⟩,⟨⟨⟨(R u76 Z172 76),Z6530,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u90 Z1326 90),(R Z7728 u118 118),(R u90 Z1326 90),(R u90 Z1326 90)⟩,(R u49 Z2546 49),Z3811⟩,⟨⟨(R u88 Z391 88),Z6768,(R u88 Z391 88),(R u88 Z391 88)⟩,(R u90 Z1545 90),Z2860,(R (R Z5083 u22 22) u86 86)⟩,⟨⟨Z689,Z6993,Z689,Z689⟩,Z1933,Z3222,Z5990⟩,⟨⟨Z937,Z7171,Z937,Z937⟩,(R (R (R (R u43 Z2212 43) u44 44) u47 47) u59 59),Z3521,Z6248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6308,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z7422,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2358,Z3620⟩,⟨⟨(R u65 Z239 65),(R Z6604 u104 104),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1392,(R Z7764 u118 118),Z1392,Z1392⟩,(R u113 Z2634 113),Z3878⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z6836,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,Z1712,(R u113 Z2955 113),(R (R Z5247 u20 20) u84 84)⟩,⟨⟨Z719,Z7026,Z719,Z719⟩,(R (R Z1974 u104 104) u118 118),(R u127 Z3262 127),Z6058⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6410,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1181,(R Z7612 u104 104),Z1181,Z1181⟩,(R Z2398 u112 112),Z3684⟩,⟨⟨Z295,Z6660,Z295,Z295⟩,⟨Z1480,Z7816,Z1480,Z1480⟩,(R u113 Z2744 113),(R (R Z4781 u20 20) u84 84)⟩,⟨⟨(R u76 Z602 76),(R Z6868 u104 104),(R u76 Z602 76),(R u76 Z602 76)⟩,(R u108 (R u100 Z1859 100) 108),(R (R u60 (R (R Z3094 u44 44) u59 59) 60) u64 64),(R (R Z5358 u22 22) u86 86)⟩,⟨⟨(R u79 Z750 79),Z7118,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u48 Z2039 48),Z3352,Z6108⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6468 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1262 90),(R Z7690 u104 104),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2525 113),Z3764⟩,⟨⟨(R u79 Z343 79),Z6720,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1516,(R Z7851 u118 118),Z1516,Z1516⟩,(R u63 Z2826 63),(R (R (R (R Z5057 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z646 79),Z6970,(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z1920 u97 97),Z3194,Z5808⟩,⟨⟨(R u79 Z787 79),Z7149,(R u79 Z787 79),(R u79 Z787 79)⟩,(R (R Z2135 u97 97) u107 107),Z3458,Z6148⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z6541 u104 104),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z7739 u118 118),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,(R u49 (R u18 Z2551 18) 49),Z3823⟩,⟨⟨(R u1 Z414 1),Z6783,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u63 (R u15 Z1569 15) 63),(R (R Z2884 u24 24) u64 64),Z5143⟩,⟨⟨Z694,Z6998,Z694,Z694⟩,Z1937,(R Z3228 u118 118),(R Z6004 u104 104)⟩,⟨⟨Z960,(R Z7336 u104 104),Z960,Z960⟩,(R Z2318 u47 47),Z3543,Z6258⟩⟩⟩,⟨⟨⟨⟨Z35,Z6318,Z35,Z35⟩,⟨Z1129,Z7465,Z1129,Z1129⟩,(R u48 Z2362 48),Z3639⟩,⟨⟨(R Z268 u22 22),(R Z6624 u118 118),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1421 90),(R Z7768 u118 118),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u60 Z2652 60),Z3883⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z6842,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,Z1765,Z2965,(R (R Z5263 u20 20) u84 84)⟩,⟨⟨Z723,Z7035,Z723,Z723⟩,Z1978,(R u127 Z3299 127),Z6068⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6422 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1228 88),Z7631,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3718⟩,⟨⟨(R Z299 u86 86),Z6672,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1491,(R (R Z7821 u104 104) u118 118),Z1491,Z1491⟩,Z2756,(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z6891,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1871,(R u63 Z3140 63),(R (R Z5365 u22 22) u86 86)⟩,⟨⟨(R u79 Z754 79),Z7124,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u48 Z2050 48),Z3372,Z6120⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6492,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1271 90),(R Z7698 u104 104),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2531 113),Z3771⟩,⟨⟨Z353,(R Z6729 u118 118),Z353,Z353⟩,(R u90 Z1527 90),(R u127 Z2841 127),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u79 Z657 79),Z6979,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1925,(R Z3200 u64 64),Z5956⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z7154 u104 104),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,(R u42 Z2144 42),Z3489,Z6160⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6560,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z7746 u118 118),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,(R (R Z2593 u82 82) u118 118),Z3831⟩,⟨⟨(R u65 Z437 65),Z6817,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u127 (R u79 Z1595 79) 127),Z2912,Z5167⟩,⟨⟨Z704,Z7006,Z704,Z704⟩,Z1941,(R u127 Z3249 127),Z6020⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z7356,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,Z2330,Z3559,(R Z6266 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6280,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z7363 u104 104),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,Z2347,Z3598⟩,⟨⟨(R u65 Z225 65),Z6572,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1370,(R (R Z7752 u104 104) u118 118),Z1370,Z1370⟩,(R u49 Z2610 49),Z3861⟩,⟨⟨(R u65 Z449 65),Z6826,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1630 u24 24) u64 64),(R Z2935 u59 59),(R (R (R (R Z5197 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z711,Z7015,Z711,Z711⟩,Z1955,(R u127 Z3254 127),Z6032⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6334,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),(R Z7590 u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2382,Z3651⟩,⟨⟨Z277,(R Z6640 u104 104),Z277,Z277⟩,⟨Z1452,(R Z7781 u104 104),Z1452,Z1452⟩,Z2700,Z4757⟩,⟨⟨(R u79 Z555 79),(R Z6849 u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u108 (R u100 Z1846 100) 108),(R u90 Z3009 90),(R (R Z5289 u20 20) u84 84)⟩,⟨⟨(R u79 Z743 79),Z7067,(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2025 u104 104),Z3320,Z6088⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6444 u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z7649,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u49 Z2509 49),Z3756⟩,⟨⟨(R u15 Z320 15),Z6700,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1496,(R (R Z7830 u104 104) u118 118),Z1496,Z1496⟩,(R Z2777 u22 22),Z4858⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z6899 u118 118),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,Z1899,(R u127 Z3162 127),(R (R Z5394 u22 22) u86 86)⟩,⟨⟨(R u15 Z761 15),Z7131,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u42 Z2089 42),Z3395,Z6132⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z6522,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u90 Z1320 90),(R (R Z7716 u104 104) u118 118),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u49 Z2543 49),Z3799⟩,⟨⟨(R Z379 u24 24),Z6744,(R Z379 u24 24),(R Z379 u24 24)⟩,(R u90 Z1538 90),(R u127 Z2852 127),(R (R Z5077 u22 22) u86 86)⟩,⟨⟨Z671,Z6989,Z671,Z671⟩,Z1930,Z3215,Z5972⟩,⟨⟨Z917,Z7162,Z917,Z917⟩,(R u42 Z2155 42),Z3498,Z6234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6290,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,(R (R Z7381 u104 104) u118 118),Z1064,Z1064⟩,(R u48 Z2351 48),Z3617⟩,⟨⟨(R u65 Z233 65),Z6592,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,(R Z7757 u118 118),Z1383,Z1383⟩,(R u113 Z2624 113),Z3873⟩,⟨⟨Z459,Z6830,Z459,Z459⟩,(R u88 Z1647 88),(R u113 Z2947 113),(R (R (R (R Z5205 u20 20) u22 22) u84 84) u86 86)⟩,⟨⟨Z716,(R (R Z7020 u104 104) u118 118),Z716,Z716⟩,(R (R Z1971 u104 104) u118 118),(R u127 Z3258 127),Z6050⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6344 u118 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1161 88),Z7604,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z2395 u106 106) u112 112),Z3668⟩,⟨⟨Z288,(R Z6650 u104 104),Z288,Z288⟩,⟨Z1470,(R Z7802 u104 104),Z1470,Z1470⟩,(R u113 Z2738 113),(R (R Z4773 u20 20) u84 84)⟩,⟨⟨(R u76 Z599 76),(R Z6865 u104 104),(R u76 Z599 76),(R u76 Z599 76)⟩,(R u108 (R u100 Z1853 100) 108),(R (R Z3068 u107 107) u124 124),(R (R Z5352 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z7100 u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u48 Z2032 48),Z3325,Z6098⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6456,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z7671 u104 104) u118 118),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,(R u49 Z2515 49),Z3761⟩,⟨⟨(R u79 Z335 79),(R Z6712 u118 118),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,Z7841,Z1503,Z1503⟩,(R u63 Z2814 63),Z4880⟩,⟨⟨(R u15 Z622 15),(R Z6930 u118 118),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1911,Z3177,Z5443⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z7136,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R (R (R Z2131 u97 97) u106 106) u107 107),Z3452,Z6140⟩⟩,⟨⟨⟨(R u100 Z174 100),Z6534,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u90 Z1327 90),Z7729,(R u90 Z1327 90),(R u90 Z1327 90)⟩,(R u49 Z2547 49),Z3813⟩,⟨⟨(R u88 Z393 88),(R Z6772 u104 104),(R u88 Z393 88),(R u88 Z393 88)⟩,(R Z1550 u86 86),Z2862,(R (R Z5085 u22 22) u86 86)⟩,⟨⟨Z690,(R Z6994 u104 104),Z690,Z690⟩,Z1934,(R Z3224 u118 118),Z5992⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R Z7172 u118 118),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,(R (R (R (R u43 Z2214 43) u44 44) u47 47) u59 59),Z3524,Z6250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6310,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z7446 u104 104),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u48 (R u42 Z2359 42) 48),Z3632⟩,⟨⟨Z247,Z6608,Z247,Z247⟩,⟨Z1394,Z7765,Z1394,Z1394⟩,(R u113 Z2635 113),Z3880⟩,⟨⟨(R u76 Z496 76),(R Z6837 u118 118),(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1735 u33 33) u36 36),(R u113 Z2956 113),(R (R Z5253 u20 20) u84 84)⟩,⟨⟨Z720,Z7031,Z720,Z720⟩,(R Z1975 u118 118),(R u127 Z3263 127),Z6062⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6412,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1216 88),(R Z7614 u104 104),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R Z2399 u106 106),Z3690⟩,⟨⟨(R Z296 u86 86),Z6664,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1481,(R Z7817 u118 118),Z1481,Z1481⟩,(R u113 Z2745 113),(R (R Z4783 u20 20) u84 84)⟩,⟨⟨(R u76 Z603 76),Z6870,(R u76 Z603 76),(R u76 Z603 76)⟩,(R u100 Z1860 100),(R u63 Z3125 63),(R (R Z5360 u22 22) u86 86)⟩,⟨⟨(R u79 Z751 79),Z7119,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2040,Z3353,Z6110⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6472,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1264 90),Z7693,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2526 113),Z3765⟩,⟨⟨(R u79 Z344 79),Z6721,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z7852 u118 118),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R u127 Z2834 127),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u79 Z647 79),Z6972,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1922 u97 97),Z3195,Z5815⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z7150 u118 118),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,(R u42 Z2141 42),Z3460,Z6154⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z6544 u104 104),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z7741 u104 104),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,(R u113 Z2569 113),Z3826⟩,⟨⟨(R u1 Z415 1),(R Z6786 u104 104),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u63 (R u15 Z1572 15) 63),(R u88 Z2892 88),Z5145⟩,⟨⟨Z695,(R Z6999 u118 118),Z695,Z695⟩,Z1938,(R Z3229 u118 118),Z6006⟩,⟨⟨Z962,(R Z7346 u104 104),Z962,Z962⟩,(R Z2321 u47 47),Z3553,Z6260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6322 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,(R Z7470 u104 104),Z1141,Z1141⟩,(R u48 Z2363 48),Z3641⟩,⟨⟨(R Z270 u22 22),Z6626,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z7769 u104 104),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R (R Z2670 u20 20) u36 36),Z3885⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z6844,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R Z1788 u33 33) u36 36),(R u60 Z2966 60),(R (R Z5265 u20 20) u84 84)⟩,⟨⟨(R u15 Z727 15),(R Z7036 u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,(R Z2001 u47 47),(R (R Z3316 u112 112) u124 124),Z6070⟩⟩,⟨⟨⟨(R Z87 u82 82),Z6426,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z7632 u118 118),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R (R u48 (R (R Z2475 u44 44) u47 47) 48) u64 64),Z3719⟩,⟨⟨Z300,Z6690,Z300,Z300⟩,⟨Z1492,(R Z7822 u104 104),Z1492,Z1492⟩,Z2767,(R (R Z4796 u22 22) u86 86)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z6893,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,Z1873,(R u127 Z3151 127),(R (R Z5372 u22 22) u86 86)⟩,⟨⟨(R u79 Z755 79),Z7125,(R u79 Z755 79),(R u79 Z755 79)⟩,(R Z2053 u36 36),Z3375,Z6122⟩⟩,⟨⟨⟨Z139,Z6494,Z139,Z139⟩,⟨(R Z1287 u81 81),Z7709,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2534 113),Z3773⟩,⟨⟨Z366,Z6737,Z366,Z366⟩,Z1529,(R u127 Z2846 127),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u79 Z658 79),(R Z6980 u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1926,(R Z3201 u64 64),Z5958⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z7155 u104 104),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,(R u42 Z2145 42),Z3491,(R Z6162 u118 118)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6562 u118 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1341,Z7747,Z1341,Z1341⟩,Z2594,Z3837⟩,⟨⟨(R u65 Z440 65),Z6819,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u127 (R u79 Z1598 79) 127),(R u49 Z2920 49),Z5186⟩,⟨⟨Z705,(R Z7009 u104 104),Z705,Z705⟩,Z1942,(R u127 Z3250 127),(R Z6024 u118 118)⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z7358,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,Z2342,Z3585,(R Z6268 u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19934 ok19934)
