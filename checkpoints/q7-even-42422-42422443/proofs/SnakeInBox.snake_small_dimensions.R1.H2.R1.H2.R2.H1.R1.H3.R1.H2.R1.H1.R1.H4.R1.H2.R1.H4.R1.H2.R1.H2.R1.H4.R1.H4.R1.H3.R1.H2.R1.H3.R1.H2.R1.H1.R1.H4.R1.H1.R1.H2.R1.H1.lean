import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s35941 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178773) (lf 882806686598234148) (lf 90117)) (node (lf 10805813393) (lf 11543085080) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 1004393985495842824) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1098993770618060882) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174032212100) (lf 3342667) (lf 9003056034351061729318) (lf 79174032212100)) (node (lf 59926403964941) (lf 1116978477548503068) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 1099000914021089292) (lf 133605361377491) (lf 133605361377491)) (node (lf 1657395039200706664) (lf 972868788104249352) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 8707755023276515573828) (lf 1224988445433233416)) (node (lf 3825639445) (lf 119858445107246) (lf 3825639445) (lf 3825639445)) (node (lf 1810525) (lf 129755190755364) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 14362894422) (lf 3959660571) (lf 3959660571)) (node (lf 3959857197) (lf 15033172052) (lf 3959857197) (lf 3959857197)) (node (lf 1990887) (lf 118760075100216) (lf 1990887) (lf 1990887)) (node (lf 9445872513900345131228) (lf 7231871355800711905300) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597575) (lf 3260709) (lf 1062958370958917668) (lf 1597575)) (node (lf 56628540203047) (lf 13825064984) (lf 56628540203047) (lf 56628540203047)) (node (lf 1810635) (lf 945830694914506760) (lf 1810635) (lf 1810635)) (node (lf 68727060930667) (lf 1062970465587028060) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 3473755) (lf 1044953872215113770) (lf 11476787339)) (node (lf 16040452267) (lf 9298239962830412316700) (lf 16040452267) (lf 16040452267)) (node (lf 64327135043605) (lf 891794096455729172) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 7748434226463977652232) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 1335320) (lf 9003056050843736145988) (lf 5570453523)) (node (lf 134152768102548) (lf 131953475846196) (lf 134152768102548) (lf 134152768102548)) (node (lf 15101305051) (lf 945860936248999974) (lf 15101305051) (lf 15101305051)) (node (lf 141303956283625) (lf 1044912086343516172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1946378253) (lf 131954482479176) (lf 1946378253) (lf 1946378253)) (node (lf 516151) (lf 138555109113976) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 945863686705791044) (lf 7315693605) (lf 7315693605)) (node (lf 2105583) (lf 8707691946493453205524) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630683653) (lf 3227955) (lf 1099008059235991588) (lf 4630683653)) (node (lf 7046750217) (lf 6862963500321660567580) (lf 7046750217) (lf 7046750217)) (node (lf 14832672909) (lf 666609717040283660) (lf 14832672909) (lf 14832672909)) (node (lf 16980517101) (lf 7748263089678137262088) (lf 16980517101) (lf 16980517101))) (node (node (lf 95118293049483) (lf 3309923) (lf 9003001997752602951730) (lf 95118293049483)) (node (lf 1466419) (lf 11543412780) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 1098983322371915796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415221) (lf 7748515291257270468616) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 46732801187861) (lf 963864889196724268) (lf 8707908148962381332554) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 131953610063926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 882798991828877354) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 7231952416195958210572) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489035404) (lf 9297861653864642740240) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953868501719538221060) (lf 9150593980134220103758) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449927719) (lf 1004413780866187334) (lf 7449927719) (lf 7449927719)) (node (lf 8658067569) (lf 1044953870738718740) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 9002839861568947552294) (lf 11208302727)) (node (lf 102815948431499) (lf 100066027552796) (lf 102815948431499) (lf 102815948431499)) (node (lf 1974497) (lf 891789698409218060) (lf 1974497) (lf 1974497)) (node (lf 16175194347) (lf 9002677715489687502856) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3506545) (lf 8560199078488010473528) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 8265123224305089069100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 67626072694859) (lf 108864469516324) (lf 67626072694859) (lf 67626072694859)) (node (lf 1135043461982863540) (lf 972892977360420872) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5838659603) (lf 927843788759089210) (lf 5838659603) (lf 5838659603)) (node (lf 136351858475188) (lf 8855446063959214129210) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 1004410480989077554) (lf 843877) (lf 843877)) (node (lf 68727732084829) (lf 1044953870201847820) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269903) (lf 123154966773776) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 122605479125012) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258185) (lf 1004423676739420234) (lf 7047258185) (lf 7047258185)) (node (lf 3252619) (lf 1098969576328445988) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155655) (lf 3375385) (lf 1044936275599491108) (lf 155655)) (node (lf 303139) (lf 1008900880973791256) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 1004400582565707784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176133265261412394) (lf 122610312216668) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9664798854) (lf 3490127) (lf 8560118005998136262698) (lf 9664798854)) (node (lf 7315234829) (lf 8043708243428550230044) (lf 7315234829) (lf 7315234829)) (node (lf 1089988771729391762) (lf 860278798225293332) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175194345) (lf 9002758780282980319240) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 3408255) (lf 8707773037675025088580) (lf 9731956877)) (node (lf 64325255864341) (lf 138550143057966) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605909) (lf 134148203995172) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926621122665) (lf 8117234002149041668108) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107389979) (lf 14631329882) (lf 6107389979) (lf 6107389979)) (node (lf 8389091373) (lf 123159664394326) (lf 8389091373) (lf 8389091373)) (node (lf 1925315) (lf 1044940129259290680) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703836) (lf 9002758786880050085908) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3522857) (lf 118761349333028) (lf 1335443)) (node (lf 127005338427527) (lf 16107044888) (lf 127005338427527) (lf 127005338427527)) (node (lf 15906463941) (lf 990866690986729480) (lf 15906463941) (lf 15906463941)) (node (lf 110016824881924623630630956) (lf 1099005865245966440) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 972878686527619122) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 98967589650476) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 945837291984273428) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 8707664918298619166728) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 13087506460) (lf 8117513257211776352326) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1080962874132201524) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832853149) (lf 122610043371558) (lf 14832853149) (lf 14832853149)) (node (lf 136905641238713) (lf 6789149493632830849036) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241361933) (lf 123151745450019) (lf 6241361933) (lf 6241361933)) (node (lf 1564847) (lf 117653516222536) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 118760409915460) (lf 15906709733) (lf 15906709733)) (node (lf 2056431) (lf 972885281584218132) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 7748398214159633039398) (lf 13221568645)) (node (lf 7046897673) (lf 8043555121041219354652) (lf 7046897673) (lf 7046897673)) (node (lf 1695823) (lf 122604942032908) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 8707493781512778776584) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 3506539) (lf 8117450199120411656248) (lf 95117487743109)) (node (lf 63225878437907) (lf 136350985551916) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798001593970114710) (lf 122606686879780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389300) (lf 8707745983091911983112) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371454885892) (lf 11678277678) (lf 8560280157574954451026) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 12482838586) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843297) (lf 945860936517435434) (lf 1843297) (lf 1843297)) (node (lf 8255135803) (lf 8560117989505461846028) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 8264916043329066860560) (lf 221207) (lf 221207)) (node (lf 15369543813) (lf 1135026961187029076) (lf 15369543813) (lf 15369543813)) (node (lf 15638257863) (lf 122610043633734) (lf 15638257863) (lf 15638257863)) (node (lf 8657969249) (lf 8707854076080038838292) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208417415) (lf 3227975) (lf 8560172046994641551398) (lf 11208417415)) (node (lf 129204361715851) (lf 10469572636) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 945832893937762316) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 828737101985251336) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239495) (lf 3277173) (lf 990910677626093624) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 9298167914032467279916) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 122609103093796) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023543) (lf 9002956938666584981512) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 589859) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 14630469704) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 118760075051058) (lf 876647) (lf 876647)) (node (lf 68727329366109) (lf 9003001976861882023948) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564823) (lf 79170474934288) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 127556167467103) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121032777) (lf 1062972121162809418) (lf 8121032777) (lf 8121032777)) (node (lf 3211529) (lf 891806189405683748) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 945863679390810148) (lf 1106053)) (node (lf 1368227) (lf 98960878764056) (lf 1368227) (lf 1368227)) (node (lf 14698537163) (lf 882810539452432392) (lf 14698537163) (lf 14698537163)) (node (lf 15906726059) (lf 129756869156972) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3277139) (lf 8117450191423830261802) (lf 2885787659)) (node (lf 15906218125) (lf 1134992876326518812) (lf 15906218125) (lf 15906218125)) (node (lf 64327672045651) (lf 1004396185324437524) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952557) (lf 7453250292487068925960) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 89619861536784) (lf 9002956971651933814852) (lf 10805715085)) (node (lf 64324987297813) (lf 9297978767246163886132) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555767837) (lf 860285396503117862) (lf 53332555767837) (lf 53332555767837)) (node (lf 13872528070710259417144) (lf 801717702841630732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698127515) (lf 15033983072) (lf 14698127515) (lf 14698127515)) (node (lf 8389042205) (lf 123159932829786) (lf 8389042205) (lf 8389042205)) (node (lf 8929278100447367282850) (lf 1062972119954849848) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056879) (lf 9002812830075578630164) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3309867) (lf 127557845188644) (lf 872488965)) (node (lf 1035923583015338118) (lf 123151745351704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906463885) (lf 1044909887320743944) (lf 15906463885) (lf 15906463885)) (node (lf 13429788193594314358828) (lf 5460866824533992112136) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 8117450195821876772914) (lf 80999653353768227677749252)) (node (lf 16174669969) (lf 7896017206044386557996) (lf 16174669969) (lf 16174669969)) (node (lf 12618104422856248672278) (lf 122610043224084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880275) (lf 7453313342881852227592) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 1008895937198424092) (lf 1098997069622706246) (lf 14161240211)) (node (lf 101717107957911) (lf 9298140896832749518900) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 1044926379995160614) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956054201) (lf 8560036924712169029644) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521223348365) (lf 810727101253746704) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 1008926169741606984) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1004423676336767044) (lf 15906676933) (lf 15906676933)) (node (lf 2023647) (lf 8117459186528457113620) (lf 2023647) (lf 2023647)))) (node (node (node (lf 882786900221427845) (lf 3277117) (lf 7231925408891845099558) (lf 882786900221427845)) (node (lf 32438747504683) (lf 6862972507520915324956) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714439) (lf 765688908842614796) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 6789068426640514777096) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 3309933) (lf 972886383511781432) (lf 95118293049477)) (node (lf 92487031319405306755432466) (lf 1080958476085690412) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136354476007638) (lf 105015306240036) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641320629) (lf 8707754990291166740488) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 85771907383428) (lf 12080144436) (lf 1098999269853921372) (lf 85771907383428)) (node (lf 66524279136281) (lf 119859250413626) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 990885382885965866) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980598971) (lf 8560172032700990390284) (lf 16980598971) (lf 16980598971))) (node (node (lf 778255) (lf 100065222246416) (lf 778255) (lf 778255)) (node (lf 56630151028807) (lf 8855446081551400173658) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781959) (lf 1062958370959122502) (lf 16577781959) (lf 16577781959)) (node (lf 17249018097) (lf 801731996492808228) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122313) (lf 3424585) (lf 8560235097389424853030) (lf 1122313)) (node (lf 8633913990596238000266) (lf 123155772080156) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033483997203) (lf 122610043158540) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040714415) (lf 118756382900232) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3375481) (lf 8560280143281303289912) (lf 9731956871)) (node (lf 64325255864371) (lf 100067235512366) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855819) (lf 14497079332) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986667575) (lf 1098997065461956616) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 13825064995) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109995) (lf 16912449608) (lf 138001260109995) (lf 138001260109995)) (node (lf 942147) (lf 1062972119552196658) (lf 942147) (lf 942147)) (node (lf 114852675792889672658419804) (lf 828743699055018004) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8191210140627507527822) (lf 1134986279256752144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 860268901815189512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 122610043732050) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260685) (lf 990885382684229668) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1062957271447273508) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1135006070465789976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 129207314800843) (lf 909832137216704520) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 134154915053663) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3424599) (lf 8707755008982864412714) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 9298140883638609985564) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 1004403881905946644) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974505) (lf 8707628889501600137224) (lf 1974505) (lf 1974505))) (node (node (lf 1319057) (lf 9664225296) (lf 1098997069488488516) (lf 1319057)) (node (lf 134702591025301) (lf 113261777895476) (lf 134702591025301) (lf 134702591025301)) (node (lf 12839366271999406669852) (lf 1004410480183771174) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905775554745) (lf 909804095509135372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 16644595832) (lf 14698111115) (lf 14698111115)) (node (lf 11658900732827557789724) (lf 136354475212896) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 7047258181) (lf 891820484734795844) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 7748461254658811691028) (lf 909407) (lf 909407)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1062970465587003428) (lf 1409392645)) (node (lf 2617548809) (lf 123151745450008) (lf 2617548809) (lf 2617548809)) (node (lf 1941725) (lf 1098983321566609416) (lf 1941725) (lf 1941725)) (node (lf 139104127639725) (lf 6789032397843495747592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652997285959254020) (lf 3490145) (lf 8560181060790966075442) (lf 9887652997285959254020)) (node (lf 131953073684624) (lf 102266124582956) (lf 131953073684624) (lf 131953073684624)) (node (lf 119311441748119) (lf 1044916484390510612) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 13087637548) (lf 9003056051943247773766) (lf 29139004497941)) (node (lf 135801968418983) (lf 12214403126) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 1098983323579875366) (lf 794719) (lf 794719)) (node (lf 9445854497302812229816) (lf 7305676342096147333132) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8117288054694580748428) (lf 1134986279256260624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 1135020364117213262) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1062957271447494724) (lf 7449944167) (lf 7449944167)) (node (lf 1827007) (lf 8117513229723985657876) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 7231952430489609371686) (lf 4764917767)) (node (lf 90068884532266470469812234) (lf 8043591149838238384156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843407) (lf 828739303625916428) (lf 1843407) (lf 1843407)) (node (lf 7584210991) (lf 972858892499451912) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 9002902921859335503928) (lf 6346382602072256233604)) (node (lf 102816485367955) (lf 8265069181109560524844) (lf 102816485367955) (lf 102816485367955)) (node (lf 1794139) (lf 122607894986788) (lf 1794139) (lf 1794139)) (node (lf 136905641205941) (lf 8117477194329896861704) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 98966516703364) (lf 13087719478) (lf 8707908158857985982556) (lf 98966516703364)) (node (lf 8120639513) (lf 138550948364346) (lf 8120639513) (lf 8120639513)) (node (lf 15101304993) (lf 1098983323848310826) (lf 15101304993) (lf 15101304993)) (node (lf 16846250171) (lf 972892977628856332) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 113259361976336) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 9298240000213807661152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 118760813355082) (lf 1908841) (lf 1908841)) (node (lf 3187075) (lf 118758396182564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3195211) (lf 1098997067475222566) (lf 40133852274697)) (node (lf 24741897609229) (lf 927827290380369948) (lf 24741897609229) (lf 24741897609229)) (node (lf 102157552558725185994768402) (lf 1044912086343999500) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242088) (lf 1098953083654012936) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 3539321) (lf 9003074058645175894072) (lf 11745222791)) (node (lf 29140480991253) (lf 11677532206) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191345281055680184474) (lf 120952655151140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130743) (lf 8707908112678497615880) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598984) (lf 1335380) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004372998078634) (lf 136353267253326) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990885) (lf 1004410481391730744) (lf 1990885) (lf 1990885)) (node (lf 141304224719085) (lf 990873288056274964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509830173) (lf 774704900767711256) (lf 6509830173) (lf 6509830173)) (node (lf 57729259970569) (lf 74773166325768) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355549880550) (lf 1044950569250971730) (lf 136355549880550) (lf 136355549880550)) (node (lf 3440913) (lf 882803388063301668) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 891813885987192868) (lf 155653)) (node (lf 15100813469) (lf 94562832187416) (lf 15100813469) (lf 15100813469)) (node (lf 58829979639883) (lf 860280996443275272) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 1099000918718709842) (lf 7315742763) (lf 7315742763))) (node (node (lf 79174032212100) (lf 3359055) (lf 9003074048749571244070) (lf 79174032212100)) (node (lf 3020201997) (lf 1134992876326420508) (lf 3020201997) (lf 3020201997)) (node (lf 120410953375891) (lf 105013292859412) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507192107241) (lf 8117315064743311228936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1224996691971784716) (lf 3506557) (lf 9002902928456405270596) (lf 1224996691971784716)) (node (lf 7852204085) (lf 123156980039726) (lf 7852204085) (lf 7852204085)) (node (lf 53332555817045) (lf 129749620613156) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 14630469667) (lf 6107144219) (lf 6107144219)) (node (lf 3959857181) (lf 16107044948) (lf 3959857181) (lf 3959857181)) (node (lf 1892547) (lf 118759604609080) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975724) (lf 7748380189865518874644) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1204363) (lf 3309861) (lf 118760812396580) (lf 1204363)) (node (lf 56628540137479) (lf 688152) (lf 56628540137479) (lf 56628540137479)) (node (lf 1941707) (lf 1004418174752014344) (lf 1941707) (lf 1941707)) (node (lf 68727060930661) (lf 1098999268176199772) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 3490139) (lf 1062968270724628522) (lf 11476885643)) (node (lf 11745419407) (lf 6862972516317008347180) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879316) (lf 1004411578487455764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986896947) (lf 972875385174114312) (lf 7986896947) (lf 7986896947))) (node (node (lf 10134659219) (lf 1597464) (lf 9003074065242245660740) (lf 10134659219)) (node (lf 1499191) (lf 136351522422836) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 1004418176765280294) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283609) (lf 1062926485121433612) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1946329101) (lf 136352529055816) (lf 1946329101) (lf 1946329101)) (node (lf 516143) (lf 113255335444552) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 945863680263340100) (lf 7852564549) (lf 7852564549)) (node (lf 2105567) (lf 9002839851673342902292) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630814725) (lf 3277107) (lf 6567806593440074252326) (lf 4630814725)) (node (lf 3825508361) (lf 94568469331996) (lf 3825508361) (lf 3825508361)) (node (lf 15906414733) (lf 1004384090159480844) (lf 15906414733) (lf 15906414733)) (node (lf 139104396091565) (lf 972854494452875272) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537246859) (lf 3342691) (lf 7305793459875714990136) (lf 10537246859)) (node (lf 32439284441139) (lf 119858310889516) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191327264458147414166) (lf 1099000914557960212) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867093) (lf 972885280778911752) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83417800140907063963435012) (lf 981879287706239020) (lf 990910679370924114) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 136351656640566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 1004410480452206634) (lf 1827035) (lf 1827035)) (node (lf 8389615707) (lf 7305739392490930634764) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 6641602564839673528336) (lf 270359) (lf 270359)) (node (lf 11953940559313576148996) (lf 9298167932724164952142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663)) (node (lf 8658067553) (lf 1062968269248233492) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 7748515307749944885286) (lf 13355786375)) (node (lf 129205167038635) (lf 102265050841116) (lf 129205167038635) (lf 129205167038635)) (node (lf 1843345) (lf 909832137485139980) (lf 1843345) (lf 1843345)) (node (lf 16175194343) (lf 747672307484622856) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3539313) (lf 972892980581646392) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 9298140892434703007788) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033349713947) (lf 108858027065380) (lf 50033349713947) (lf 50033349713947)) (node (lf 1117027414004498612) (lf 8117513223126915891208) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838921751) (lf 963872585778118714) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475188) (lf 13825065032) (lf 136351858475188) (lf 136351858475188)) (node (lf 876645) (lf 891810589130145842) (lf 876645) (lf 876645)) (node (lf 70926889558125) (lf 1062968268711362572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564827) (lf 131951059927056) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 105014501302310) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642313) (lf 1044946177043005514) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 801734195516096548) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 1062950674377408548) (lf 155659)) (node (lf 319523) (lf 1080958476085461016) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 860288693024784392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040960235) (lf 127557845901416) (lf 16040960235) (lf 16040960235))) (node (node (lf 9664798852) (lf 3539279) (lf 8707691958588081111082) (lf 9664798852)) (node (lf 11611234445) (lf 8265069172313467502620) (lf 11611234445) (lf 11611234445)) (node (lf 1089990970752647314) (lf 747678908379611156) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1974511) (lf 6789167505832317108232) (lf 1974511) (lf 1974511))) (node (node (lf 1187983) (lf 3441023) (lf 972892981386952772) (lf 1187983)) (node (lf 3557072917) (lf 9298086850338686091310) (lf 3557072917) (lf 3557072917)) (node (lf 51133398294557) (lf 134155384815652) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528306077753) (lf 8707529812508821061644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 15033172003) (lf 10537361555) (lf 10537361555)) (node (lf 8389091357) (lf 131955757547606) (lf 8389091357) (lf 8389091357)) (node (lf 1925283) (lf 1044936275599810616) (lf 1925283) (lf 1925283)) (node (lf 1153060609204256988) (lf 6789167512429386874900) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1597587) (lf 3162411) (lf 990907372917112868) (lf 1597587)) (node (lf 127005875298439) (lf 16643981336) (lf 127005875298439) (lf 127005875298439)) (node (lf 13624713357) (lf 990896930509520904) (lf 13624713357) (lf 13624713357)) (node (lf 13429734148749317144620) (lf 1099005860212703327) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3277149) (lf 9002839868166017318962) (lf 1155085)) (node (lf 8781505959233624260750) (lf 810742495758942252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 1004418175557320724) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846332147) (lf 9002812823478508863496) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 89620667334684) (lf 990910678565617734) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1135006070465953844) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 990896932522786854) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905641107641) (lf 7231871351402665394188) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 85837127537679366701088780) (lf 123156241842260) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 119852807913544) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 122610043617348) (lf 16443580645) (lf 16443580645)) (node (lf 2056415) (lf 8117450179329202356244) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 8117333095634495160358) (lf 10000375941)) (node (lf 1333122668064718856) (lf 8264916049926136627228) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12322920488879339945998) (lf 860278797688422412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906676909) (lf 9002641686692668473352) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 3178861) (lf 8560172056890246201400) (lf 95118293082253)) (node (lf 92484965266054652776169490) (lf 138550008840236) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 136904298930391) (lf 105014769303588) (lf 136904298930391) (lf 136904298930391)) (node (lf 112434528969722038816768052) (lf 9002893888271801679880) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 99516339626131) (lf 13087653934) (lf 9003002015344788996178) (lf 99516339626131)) (node (lf 66524279136309) (lf 113262180548666) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337444088922204) (lf 1004418177033715754) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 16980599027) (lf 8707691942095406694412) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 95667175669776) (lf 221199) (lf 221199)) (node (lf 125357547602052) (lf 1135030259721961556) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 990900776048754758) (lf 15638257831) (lf 15638257831)) (node (lf 17249050873) (lf 9003001981259928535060) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355901063) (lf 3260743) (lf 8707745999584586399782) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 113260167282716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033618231379) (lf 1004418175020449804) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 882780298319003656) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3309941) (lf 1044953873154637880) (lf 5301723143)) (node (lf 1482805) (lf 6862999539014284247086) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 115461539381284) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147479) (lf 990910674404868104) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 1335368) (lf 14429642887) (lf 14429642887)) (node (lf 3959840811) (lf 15033172040) (lf 3959840811) (lf 3959840811)) (node (lf 942183) (lf 122610043469874) (lf 942183) (lf 942183)) (node (lf 8389566573) (lf 8707908114877520871436) (lf 8389566573) (lf 8389566573))) (node (node (lf 1826967) (lf 8043708236831480463376) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 860264503768612872) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487820872) (lf 1098989372571549770) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178765) (lf 909820588183601188) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 118760409694244) (lf 1138821)) (node (lf 1400995) (lf 963869282075574296) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 882780300131205128) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 129756868477023) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3293523) (lf 8560172049193664806954) (lf 5033271307)) (node (lf 129753983303820) (lf 8265105201110486532124) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995624981) (lf 860285395295158292) (lf 51132995624981) (lf 51132995624981)) (node (lf 1974509) (lf 972870987127537672) (lf 1974509) (lf 1974509))) (node (node (lf 1187981) (lf 878287698908119056) (lf 990910678431400004) (lf 1187981)) (node (lf 101716973740181) (lf 102266661453876) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725987057693) (lf 860288695038050342) (lf 68725987057693) (lf 68725987057693)) (node (lf 13872528070710125199416) (lf 828739301008506892) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627475) (lf 16107462768) (lf 12550627475) (lf 12550627475)) (node (lf 8388976669) (lf 131956025983066) (lf 8388976669) (lf 8388976669)) (node (lf 1876069) (lf 1098983324787834936) (lf 1876069) (lf 1876069)) (node (lf 1056863) (lf 7231952420594004721684) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 129756868476964) (lf 1409359877)) (node (lf 1035927981061849222) (lf 136347495497752) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1810629) (lf 1062954524547579912) (lf 1810629) (lf 1810629)) (node (lf 139104396091627) (lf 630578717038575624) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 8560172053591711318066) (lf 9887580933094851559428)) (node (lf 16174653585) (lf 8855247897879028072492) (lf 16174653585) (lf 16174653585)) (node (lf 12618104422856248573974) (lf 990873288258060308) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880243) (lf 7748461248061741924360) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 837764099630121004) (lf 8560280150977884684358) (lf 14161436819)) (node (lf 135802102669491) (lf 9298167918430513791028) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353181) (lf 1062954526560845862) (lf 16980353181) (lf 16980353181)) (node (lf 136904835801273) (lf 8707610877302113878028) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506840682645) (lf 9663873040) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 1135030259721961544) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1044942878508122180) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 8560181044298291658772) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3326269) (lf 7453286337776762372134) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 95667980976156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165199) (lf 860285394758287372) (lf 13893165199) (lf 13893165199)) (node (lf 7584211051) (lf 7231790284410349322248) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246853) (lf 3342701) (lf 8117459206319666413624) (lf 10537246853)) (node (lf 102816619602099) (lf 1116987273641525292) (lf 102816619602099) (lf 102816619602099)) (node (lf 16644776150) (lf 122607492284452) (lf 16644776150) (lf 16644776150)) (node (lf 139104664576181) (lf 9002902895471056437256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 98966516703378) (lf 13087703092) (lf 1062977069904658536) (lf 98966516703378)) (node (lf 3825639449) (lf 123157785346106) (lf 3825639449) (lf 3825639449)) (node (lf 1585337444088922144) (lf 1044940128319766570) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16846315739) (lf 8707745985290935238668) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 102264245534736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 9150593986731289870426) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 1062972120894373958) (lf 16577781927) (lf 16577781927)) (node (lf 17249018081) (lf 828753594659684388) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1140924423) (lf 3457353) (lf 9002956955159259398182) (lf 1140924423)) (node (lf 8633913991695749628042) (lf 131951865233436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 990896930777956364) (lf 63228026216531) (lf 63228026216531)) (node (lf 8855513644349823500462) (lf 990866690986508296) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3424633) (lf 9003002001051137835064) (lf 11745239183)) (node (lf 3557187621) (lf 102266258800686) (lf 3557187621) (lf 3557187621)) (node (lf 120410684874907) (lf 14496292900) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130803) (lf 8560280116893024223240) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330320810210796666888) (lf 13825761358) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109979) (lf 13825114190) (lf 138001260109979) (lf 138001260109979)) (node (lf 106994141370981130044981282) (lf 1099000916571226162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 882786895388770324) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1318945) (lf 8265123208911926280208) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 666607518017028104) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 990907379560972370) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293453) (lf 1044928579017981988) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 1098986069003108388) (lf 1138823)) (node (lf 1368103) (lf 12214255640) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 909801897895477256) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 134155385634932) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3490135) (lf 972888581595545642) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 8855446047466539712540) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 882810540257738772) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105585) (lf 6789203534629336137736) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 13087408144) (lf 8560280149878373056580) (lf 1204243)) (node (lf 101167217918100) (lf 12080283700) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839492374438441861148) (lf 909832139229970470) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 136905775456473) (lf 945832893064970252) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698373275) (lf 16912769148) (lf 14698373275) (lf 14698373275)) (node (lf 1423205655460020252) (lf 138553498501216) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 7047258149) (lf 909834889686761540) (lf 7047258149) (lf 7047258149)) (node (lf 115457138689183988937637950) (lf 972878684514353172) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483134469) (lf 3506479) (lf 1098999263142838308) (lf 2483134469)) (node (lf 7046750245) (lf 1008926169741606936) (lf 7046750245) (lf 7046750245)) (node (lf 1810573) (lf 1098953083654496264) (lf 1810573) (lf 1810573)) (node (lf 15906726061) (lf 7231754255613330292744) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605188) (lf 3514795) (lf 8117513246216660074546) (lf 9887652997286160605188)) (node (lf 131953073684624) (lf 837764093523214380) (lf 131953073684624) (lf 131953073684624)) (node (lf 135804250415303) (lf 1062954525352886292) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 8707691939896383438856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 94568939323436) (lf 990910678834053194) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 113261912113206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 1099000915765919782) (lf 778331) (lf 778331)) (node (lf 9187586568371679461560) (lf 972870987395973132) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 990879889489084564) (lf 85771570872336) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 8043744299713359953998) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1098986074036666436) (lf 7986815079) (lf 7986815079)) (node (lf 9445859000902036996286) (lf 8560235087493820203028) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 972878685722312742) (lf 4765048839)) (node (lf 102816082665643) (lf 8264952078723155656732) (lf 102816082665643) (lf 102816082665643)) (node (lf 1974479) (lf 882810539720867852) (lf 1974479) (lf 1974479)) (node (lf 7449960527) (lf 8117233999950018412552) (lf 7449960527) (lf 7449960527))) (node (node (lf 1171471) (lf 3441009) (lf 7748542339243313807416) (lf 1171471)) (node (lf 133603213615283) (lf 981879282807242796) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278219) (lf 107764957872164) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664461493) (lf 8560199052099731406856) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1237015) (lf 12483584058) (lf 9003056064037875679324) (lf 1237015)) (node (lf 136901614297269) (lf 1008908577555415098) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248821465) (lf 860288695843356722) (lf 17248821465) (lf 17248821465)) (node (lf 16846119099) (lf 8117513225325939146764) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 9664364560) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 9298276037806919712880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 118760812568650) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195139) (lf 990883183660941348) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4899086345) (lf 3244363) (lf 8560280133385698639910) (lf 4899086345)) (node (lf 59926403964965) (lf 85767544700956) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 1062954524816015372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657386792662171752) (lf 6272640657369000624136) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13892968591) (lf 3187075) (lf 7748524331441874059332) (lf 13892968591)) (node (lf 64324987412517) (lf 113261375242286) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675162) (lf 122610311200804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880279) (lf 9003056017858387312648) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345582600) (lf 688195) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1126004372998078618) (lf 138552290541646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876163) (lf 891813887665029176) (lf 1876163) (lf 1876163)) (node (lf 141304224719069) (lf 1044916484390027284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 2214797329) (lf 10469212184) (lf 2214797329) (lf 2214797329)) (node (lf 1477220814650114056) (lf 122604673597448) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136355549880548) (lf 1062964973599031378) (lf 136355549880548) (lf 136355549880548)) (node (lf 3457297) (lf 118759201587236) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 548869) (lf 3293461) (lf 118759604289572) (lf 548869)) (node (lf 15100813457) (lf 927836086473162776) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 1004396184519131144) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960523) (lf 120960776134748) (lf 7449960523) (lf 7449960523))) (node (node (lf 79174032212100) (lf 3440975) (lf 7453313361573549899818) (lf 79174032212100)) (node (lf 7315234853) (lf 927827290783072284) (lf 7315234853) (lf 7315234853)) (node (lf 1089990970954113218) (lf 81370236092436) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194349) (lf 8560036922513145774088) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784712) (lf 3359103) (lf 972888583340376132) (lf 1224996691971784712)) (node (lf 31339638464533) (lf 131953073193006) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057755) (lf 129757338239012) (lf 68725987057755) (lf 68725987057755)) (node (lf 2039929) (lf 7748299120674179547148) (lf 2039929) (lf 2039929))) (node (node (lf 6107127827) (lf 14631067738) (lf 6107127827) (lf 6107127827)) (node (lf 8389091381) (lf 16643981396) (lf 8389091381) (lf 8389091381)) (node (lf 1892515) (lf 122610043519032) (lf 1892515) (lf 1892515)) (node (lf 1153060609606975708) (lf 972868788909555732) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1335435) (lf 3326245) (lf 1044946171204288548) (lf 1335435)) (node (lf 100617059360903) (lf 14630469656) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663117) (lf 118756383383560) (lf 1663117) (lf 1663117)) (node (lf 68727060930605) (lf 1062977068226936936) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 3539291) (lf 8707854088174666743850) (lf 13624369291)) (node (lf 16040452263) (lf 783720897994670124) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509764628) (lf 909808494965243924) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255332403) (lf 8117369107938839773192) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 10940022812) (lf 7748542346939895201862) (lf 10403094675)) (node (lf 31339772796967) (lf 138550545711156) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 118760074952742) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283577) (lf 1098955282677268492) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129237020685) (lf 1008919577168183374) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 981897974504865864) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 1004418178778546244) (lf 7852564517) (lf 7852564517)) (node (lf 2105535) (lf 7305793440084505690132) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9463472261) (lf 3309875) (lf 7231889380094826070054) (lf 9463472261)) (node (lf 7046897701) (lf 774704902646890524) (lf 7046897701) (lf 7046897701)) (node (lf 15906611341) (lf 105012755988492) (lf 15906611341) (lf 15906611341)) (node (lf 16175177901) (lf 8117197971152999383048) (lf 16175177901) (lf 16175177901))) (node (node (lf 11610988683) (lf 3211625) (lf 7748515317645549535288) (lf 11610988683)) (node (lf 63225878454323) (lf 123156845821996) (lf 63225878454323) (lf 63225878454323)) (node (lf 9076798002144061571222) (lf 105014500835364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 8117450172732132589576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980732527781374738436) (lf 1008900885470511148) (lf 1062968273408983122) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 138550679928886) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 909832139498405930) (lf 1827031) (lf 1827031)) (node (lf 8389615675) (lf 972878683977482252) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 94567664025616) (lf 270351) (lf 270351)) (node (lf 97926681115941660810297348) (lf 1008923970718318676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1004418178912763974) (lf 16040927463) (lf 16040927463)) (node (lf 8658034801) (lf 1098997066267262996) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3162439) (lf 972885282792177702) (lf 11208351879)) (node (lf 102816082649227) (lf 837755297430192156) (lf 102816082649227) (lf 102816082649227)) (node (lf 1974417) (lf 909804096918732812) (lf 1974417) (lf 1974417)) (node (lf 16175194319) (lf 765686706262540296) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239499) (lf 3178869) (lf 8117513249515194957880) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 8855446056262632734764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357961290) (lf 111063492804644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1135041812513980596) (lf 8560235080896750436360) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159251) (lf 981886984287633466) (lf 12282159251) (lf 12282159251)) (node (lf 16644513974) (lf 688200) (lf 16644513974) (lf 16644513974)) (node (lf 942181) (lf 909824987639660594) (lf 942181) (lf 942181)) (node (lf 70926889558109) (lf 1098997065730392076) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1826971) (lf 136349106503696) (lf 1826971) (lf 1826971)) (node (lf 127007486173319) (lf 122608700391487) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121098345) (lf 1044946171204460618) (lf 8121098345) (lf 8121098345)) (node (lf 3293443) (lf 828755793682972708) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286739) (lf 3490073) (lf 1098979471933243428) (lf 286739)) (node (lf 352291) (lf 11677319192) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 828737104602660872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846266603) (lf 127557845188703) (lf 16846266603) (lf 16846266603))) (node (node (lf 1138699) (lf 3162451) (lf 7305793452179133595690) (lf 1138699)) (node (lf 15906218155) (lf 981870486714220572) (lf 15906218155) (lf 15906218155)) (node (lf 8929206034056095482002) (lf 1004393986301149204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175177961) (lf 7231889363602151653384) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3506559) (lf 8117513256112264724548) (lf 9731940489)) (node (lf 7852171301) (lf 6863008549512073887796) (lf 7852171301) (lf 7852171301)) (node (lf 68725718605853) (lf 860280998456541222) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259515448) (lf 747674506507878412) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361547) (lf 15033720928) (lf 10537361547) (lf 10537361547)) (node (lf 3557138461) (lf 136353804124246) (lf 3557138461) (lf 3557138461)) (node (lf 1990851) (lf 1062954527768805432) (lf 1990851) (lf 1990851)) (node (lf 1056891) (lf 6789203541226405904404) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 1098993765584617508) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 16912449560) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906611403) (lf 990866691188293640) (lf 15906611403) (lf 15906611403)) (node (lf 13429788193594314407980) (lf 1099008064269221996) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 15944059559941) (lf 3342685) (lf 7305793456577180106802) (lf 15944059559941)) (node (lf 11745468561) (lf 7600869300864496861228) (lf 11745468561) (lf 11745468561)) (node (lf 12618104422856248672326) (lf 118760074805268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443662547) (lf 7231952413996934955016) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 981874339434151964) (lf 1044953874094161990) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1008905279020630068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386013) (lf 990883183862710310) (lf 16980386013) (lf 16980386013)) (node (lf 141303956185305) (lf 7453232280287582666764) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86322065875085) (lf 1008926174237950042) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 123151745450056) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 990899682979577924) (lf 15638241477) (lf 15638241477)) (node (lf 2056383) (lf 8560172037099036901396) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 8560054953404329705510) (lf 13221601413)) (node (lf 1333122668064702472) (lf 9297933718055750565916) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 12322920488879339913230) (lf 747674510333100044) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484269) (lf 666607514057605128) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537279629) (lf 3244397) (lf 8707746009480191049784) (lf 10537279629)) (node (lf 92487031319406406334308386) (lf 94563637723180) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 136354476007638) (lf 93464864047140) (lf 136354476007638) (lf 136354476007638)) (node (lf 112434676543674628493180980) (lf 972886380290555912) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 99516339626117) (lf 12080021539) (lf 9003056058540317540434) (lf 99516339626117)) (node (lf 3825655833) (lf 12482936890) (lf 3825655833) (lf 3825655833)) (node (lf 1585320401457348640) (lf 118760074985514) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 16980599019) (lf 7305793435686459179020) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 98965710602256) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 8265123247394833252438) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 1044943978019749958) (lf 16040911047) (lf 16040911047)) (node (lf 17249050865) (lf 9003056024455457079316) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 9002893904764476096550) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 10469670940) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 47834460741651) (lf 118760074739724) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040911055) (lf 891787497707962376) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3342709) (lf 1062968271664152632) (lf 5301985295)) (node (lf 3825639475) (lf 98967723868206) (lf 3825639475) (lf 3825639475)) (node (lf 138003542139091) (lf 115455096930340) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147447) (lf 1044953869933412360) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 589891) (lf 14429905047) (lf 14429905047)) (node (lf 8254873651) (lf 16107044936) (lf 8254873651) (lf 8254873651)) (node (lf 942187) (lf 990896933328093234) (lf 942187) (lf 942187)) (node (lf 8389566557) (lf 747678904554389524) (lf 8389566557) (lf 8389566557))) (node (node (lf 1564815) (lf 981863889644453904) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 630578720997998600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803303) (lf 1099000918181838922) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195149) (lf 945849385739436068) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 990899676335603748) (lf 1204357)) (node (lf 1466531) (lf 1008905279020367896) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 1004410478170505224) (lf 15772377291) (lf 15772377291)) (node (lf 16040943787) (lf 129757339123820) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033287691) (lf 3424597) (lf 8707746001783609655338) (lf 5033287691)) (node (lf 1433647) (lf 8265123215508996046876) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 801722103908155412) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952553) (lf 8117333079141820743688) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 9663963152) (lf 1044953873959944260) (lf 10805715081)) (node (lf 134702591025331) (lf 837768492375031860) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718556701) (lf 882810541465698342) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905775554793) (lf 882782497342259212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 16107724912) (lf 14698111123) (lf 14698111123)) (node (lf 1423169371576303644) (lf 138553095848026) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 7315726437) (lf 1098979471933562936) (lf 7315726437) (lf 7315726437)) (node (lf 1007727) (lf 7305739396888977145876) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483101701) (lf 3359023) (lf 134154915053604) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 981897974504865816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1941701) (lf 1062924286098661384) (lf 1941701) (lf 1941701)) (node (lf 16175177963) (lf 6124949611188743929864) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 9002893911361545863218) (lf 9887652990688889487364)) (node (lf 11678351504) (lf 6863008545114027376684) (lf 11678351504) (lf 11678351504)) (node (lf 119311441748167) (lf 1004423673115541524) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315731) (lf 972878683709046792) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 837764093187670060) (lf 9003002008747719229510) (lf 1220629)) (node (lf 101717107859607) (lf 9298239976024551850036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 1062940778773078054) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445854497302812360920) (lf 6789167508031340363788) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506572181645) (lf 79170474541072) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 981897974504915022) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 1044942872669577284) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1958111) (lf 972888580119150612) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8117369124431514189862) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 98966515908636) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16040714383) (lf 801717705861644300) (lf 16040714383) (lf 16040714383)) (node (lf 7584211047) (lf 7305577260705321746440) (lf 7584211047) (lf 7584211047))) (node (node (lf 11610988677) (lf 3285391) (lf 8560181064089500958776) (lf 11610988677)) (node (lf 100617462112403) (lf 1135001672419442732) (lf 100617462112403) (lf 100617462112403)) (node (lf 136354476007638) (lf 105015708942372) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104933028069) (lf 7748542312855034740744) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 98966046916740) (lf 837769597188259894) (lf 1099005866923688040) (lf 98966046916740)) (node (lf 8120639541) (lf 131953878499386) (lf 8120639541) (lf 8120639541)) (node (lf 15101305049) (lf 1062954526829281322) (lf 15101305049) (lf 15101305049)) (node (lf 16846315707) (lf 8560181039900245147660) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 8264979093723850162192) (lf 1319067) (lf 1319067)) (node (lf 47834057990151) (lf 9298167939321234718810) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 945866978798223434) (lf 15503777959) (lf 15503777959)) (node (lf 1157563659344281824) (lf 882796790993436708) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1140924421) (lf 3539273) (lf 990910676418134054) (lf 1140924421)) (node (lf 1417261) (lf 136349911810076) (lf 1417261) (lf 1417261)) (node (lf 50033618214931) (lf 990868890211549196) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974385) (lf 1044909887320260616) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3449251) (lf 8707908139066776682552) (lf 11745222795)) (node (lf 3557187605) (lf 9150422825756193669166) (lf 3557187605) (lf 3557187605)) (node (lf 138003407855771) (lf 14967046180) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712130791) (lf 8707854069482969071624) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598996) (lf 13825065027) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260044443) (lf 123159127523406) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 882810542673657912) (lf 1892581) (lf 1892581)) (node (lf 139105067245789) (lf 945837291111481364) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2214830105) (lf 9298140877041540218896) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 1004384089891045384) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582820) (lf 990907373118521426) (lf 131957033582820) (lf 131957033582820)) (node (lf 3326221) (lf 1062942977795899428) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3178789) (lf 118760543928356) (lf 1204359)) (node (lf 3691372583) (lf 12482723864) (lf 3691372583) (lf 3691372583)) (node (lf 8634058124478159274122) (lf 1004413776705437704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 1044956072647655516) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3359067) (lf 8560199070791429079082) (lf 11476770955)) (node (lf 11745452199) (lf 9298167905236374257692) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 882786897200971796) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 7231925392399170682888) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 107212852920344) (lf 9003002007648207601732) (lf 3422724115)) (node (lf 134152768102578) (lf 119858847760436) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839492372788973043740) (lf 909818390569893926) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 136905775456441) (lf 118756651335692) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618171440365453450) (lf 16913031292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 909834883244310596) (lf 7852630117) (lf 7852630117)) (node (lf 2105595) (lf 8117396136133673811988) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 1062977062656868388) (lf 4630618117)) (node (lf 3825524745) (lf 1135030259721961496) (lf 3825524745) (lf 3825524745)) (node (lf 1941645) (lf 1099000913752653832) (lf 1941645) (lf 1941645)) (node (lf 139104396091621) (lf 7305541231908302716936) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720907) (lf 3539297) (lf 990910677223440434) (lf 86321394720907)) (node (lf 16107552912) (lf 11543314476) (lf 16107552912) (lf 16107552912)) (node (lf 119311441649815) (lf 1062930883168428052) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 9002839845076273135624) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074117) (lf 107213927022636) (lf 1044953874362597450) (lf 46730922074117)) (node (lf 9076653869361651925158) (lf 12214501430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 860288695306485802) (lf 778327) (lf 778327)) (node (lf 9445854497302006923448) (lf 8117333081340843999244) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 990879889489084556) (lf 8043483056850111528976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 8265105228598277226574) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274567) (lf 1099000917779185732) (lf 7047274567) (lf 7047274567)) (node (lf 2105473) (lf 9002956945263654748180) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 8560118003799113007142) (lf 9597689991)) (node (lf 96218878664843) (lf 9297969746852769595420) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695889) (lf 882782499154460684) (lf 1695889) (lf 1695889)) (node (lf 7449960495) (lf 8559955857719852957704) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140973579) (lf 3457393) (lf 972888582535069752) (lf 1140973579)) (node (lf 102816619585683) (lf 1008900880974118956) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978131) (lf 107758515421220) (lf 67626206978131) (lf 67626206978131)) (node (lf 1135043461982863588) (lf 8707773004689676255240) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691192343) (lf 13087752250) (lf 9003074085033454960744) (lf 3691192343)) (node (lf 12416630964) (lf 1135009369000837178) (lf 12416630964) (lf 12416630964)) (node (lf 15101272225) (lf 1004403883919212594) (lf 15101272225) (lf 15101272225)) (node (lf 9298289549712696230074) (lf 9002956940865608237068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 117657408552976) (lf 1826977) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 105012488036360) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 122610043666506) (lf 7584161895) (lf 7584161895)) (node (lf 3219847) (lf 1044926379994693668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899151881) (lf 3260747) (lf 8707854085975643488294) (lf 4899151881)) (node (lf 3020251149) (lf 1008892084880998428) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020455122562727954) (lf 1062926485121916940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200723052) (lf 6789149491433807593480) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 972886384317087812) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 11677630510) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029609626) (lf 127556167467044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880247) (lf 9003074032256896827400) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 1597524) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 14362001492) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876131) (lf 909832140437930040) (lf 1876131) (lf 1876131)) (node (lf 141304224653533) (lf 1098959680723779604) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830169) (lf 1008892084880637976) (lf 6509830169) (lf 6509830169)) (node (lf 1477237857281687560) (lf 860278797419986952) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1925227) (lf 1062964968028889170) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 990889780730806308) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 990893079265738788) (lf 90119)) (node (lf 123156108116112) (lf 94563637493784) (lf 123156108116112) (lf 123156108116112)) (node (lf 12175328519692063694914) (lf 860285394489851912) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 120960775348316) (lf 7181262891) (lf 7181262891))) (node (node (lf 9195012228) (lf 3457359) (lf 972878685990748202) (lf 9195012228)) (node (lf 59926403915789) (lf 7896134290838605381660) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380672499858) (lf 122605478903828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194345) (lf 8707610875103090622472) (lf 16175194345) (lf 16175194345))) (node (node (lf 1224996691971768328) (lf 3383707) (lf 8117477227315245695044) (lf 1224996691971768328)) (node (lf 64325255864357) (lf 136351119769646) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555816989) (lf 134153237332004) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440393833) (lf 972858892767887372) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107127819) (lf 14630469699) (lf 6107127819) (lf 6107127819)) (node (lf 3959791645) (lf 16912449620) (lf 3959791645) (lf 3959791645)) (node (lf 1990891) (lf 990893079467360312) (lf 1990891) (lf 1990891)) (node (lf 1153060609606910172) (lf 8560036929110215540756) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1597579) (lf 3424553) (lf 1062960569982205988) (lf 1597579)) (node (lf 127005875364007) (lf 15033171992) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722117) (lf 122610043125768) (lf 14832722117) (lf 14832722117)) (node (lf 13429788193594314408036) (lf 1062977062656868447) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624500363) (lf 3178845) (lf 8707908131370195288106) (lf 13624500363)) (node (lf 96218744414351) (lf 6715425585324827770924) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 7718199347) (lf 8560090965708674318344) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 10469531676) (lf 972892981521170502) (lf 12013707411)) (node (lf 65424633258023) (lf 98961684234292) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353243) (lf 118758396649510) (lf 16980353243) (lf 16980353243)) (node (lf 136905641238745) (lf 6272640659568023879692) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6241361941) (lf 119857706909780) (lf 6241361941) (lf 6241361941)) (node (lf 1564855) (lf 1008919572671742024) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 118760410701892) (lf 6778560549) (lf 6778560549)) (node (lf 2056439) (lf 7748515297854340235284) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 7453250308979743342630) (lf 10000343173)) (node (lf 7046733833) (lf 774704903452196892) (lf 7046733833) (lf 7046733833)) (node (lf 1062970471896088716) (lf 76972189581324) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484325) (lf 8559919828922833928200) (lf 16980484325) (lf 16980484325))) (node (node (lf 86321394720901) (lf 3309929) (lf 972885284000137272) (lf 86321394720901)) (node (lf 63225878470707) (lf 131952938975276) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061472918) (lf 91265840758820) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 112434676557187077582389332) (lf 8560172030501967134728) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840614172431630340) (lf 1080958479508570156) (lf 1098997070428012626) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 8265069186607118663734) (lf 3825655861) (lf 3825655861)) (node (lf 1827023) (lf 909820589593149482) (lf 1827023) (lf 1827023)) (node (lf 8255266907) (lf 8117396131735627300876) (lf 8255266907) (lf 8255266907))) (node (node (lf 778273) (lf 774698305577123856) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 1008926169741606996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 118760544133190) (lf 16577798375) (lf 16577798375)) (node (lf 8658034785) (lf 8560280123490093989908) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 8117450189224807006246) (lf 13355835527)) (node (lf 129205167055019) (lf 8264979100320919928860) (lf 129205167055019) (lf 129205167055019)) (node (lf 131956429406352) (lf 945860934504169484) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194287) (lf 801715503818375176) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723147) (lf 3228021) (lf 9002956965054864048184) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 9150593961442522431532) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961242) (lf 111057050353700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1135043461982748852) (lf 8707809033486695284744) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429642899) (lf 1008908582051905594) (lf 14429642899) (lf 14429642899)) (node (lf 16644513972) (lf 14362001480) (lf 16644513972) (lf 16644513972)) (node (lf 827459) (lf 1004413779524010034) (lf 827459) (lf 827459)) (node (lf 8658067565) (lf 8707854071681992327180) (lf 8658067565) (lf 8658067565))) (node (node (lf 1237135) (lf 138548129792016) (lf 1237135) (lf 1237135)) (node (lf 127008023044231) (lf 14497079391) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584161865) (lf 1062960569982378058) (lf 7584161865) (lf 7584161865)) (node (lf 3318163) (lf 882798990016725028) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 891820483057057828) (lf 77978150488493595035746308)) (node (lf 417827) (lf 12080021528) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 1004403881100640264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726091) (lf 127558315868264) (lf 15906726091) (lf 15906726091))) (node (node (lf 1812045835) (lf 3227987) (lf 972885283060613162) (lf 1812045835)) (node (lf 130303739125901) (lf 1008892084881096732) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995625029) (lf 860280997248581652) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177961) (lf 7305676339897124077576) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 3539327) (lf 8560235113882099269700) (lf 9731940489)) (node (lf 7852171285) (lf 100067638165556) (lf 7852171285) (lf 7852171285)) (node (lf 68725987057749) (lf 1004396186532397094) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872496543863466164280) (lf 765688905285795852) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550643867) (lf 15033172035) (lf 12550643867) (lf 12550643867)) (node (lf 8389042221) (lf 138552827412566) (lf 8389042221) (lf 8389042221)) (node (lf 1990819) (lf 1062950674377728056) (lf 1990819) (lf 1990819)) (node (lf 1056887) (lf 972875385979420692) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3260715) (lf 120960775323684) (lf 1089541)) (node (lf 1035927981531652258) (lf 5637734424) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14832722061) (lf 1044940126038065160) (lf 14832722061) (lf 14832722061)) (node (lf 13429788191944845590572) (lf 1099008066416705644) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3318163) (lf 972885283597484082) (lf 24740957921293)) (node (lf 16174669997) (lf 810742496564248620) (lf 16174669997) (lf 16174669997)) (node (lf 12617996332616565440534) (lf 118757188689940) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443662515) (lf 7305739390291907379208) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 1008892084880695324) (lf 1062968272603676742) (lf 12013756563)) (node (lf 101717107957927) (lf 1135006070466052148) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 1044940128051331110) (lf 15101304989) (lf 15101304989)) (node (lf 141303956185273) (lf 8117315066942334484492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230805) (lf 774698303697911824) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 138546787287112) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 990899676537126980) (lf 16443613413) (lf 16443613413)) (node (lf 2023663) (lf 9002893894868871446548) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221666949) (lf 3178813) (lf 8707628905994274553894) (lf 13221666949)) (node (lf 1400875) (lf 6641611578635998052380) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 860280996711710732) (lf 13893198023) (lf 13893198023)) (node (lf 9298240007368016167084) (lf 6124985639985762959368) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11611021453) (lf 3260781) (lf 9002893914660080746552) (lf 11611021453)) (node (lf 92487031301390908245950482) (lf 1008900880974020652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15034163414) (lf 122606955348004) (lf 15034163414) (lf 15034163414)) (node (lf 139104933028083) (lf 8117459179931387346952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 810733704834072708) (lf 12080930868) (lf 1044956074325377116) (lf 810733704834072708)) (node (lf 8120639543) (lf 117660227125306) (lf 8120639543) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 990896932791222314) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980599003) (lf 972885281047347212) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 810727102596153360) (lf 778263) (lf 778263)) (node (lf 47834058006599) (lf 9298167937122211463254) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 1044943972181205062) (lf 16040911015) (lf 16040911015)) (node (lf 17249050849) (lf 765703198936973348) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 8707773021182350671910) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 119857237147676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026200147) (lf 118756651819020) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040911023) (lf 909801896485879816) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3252619) (lf 1098997068683182136) (lf 9731956875)) (node (lf 31339638579237) (lf 9297969756748374245422) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439131) (lf 122609640030244) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986896983) (lf 1062968268442927112) (lf 7986896983) (lf 7986896983))) (node (node (lf 963870385950048390) (lf 1597512) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816351084699) (lf 16643981384) (lf 102816351084699) (lf 102816351084699)) (node (lf 876579) (lf 1044940128856637490) (lf 876579) (lf 876579)) (node (lf 8389501021) (lf 801722100888141844) (lf 8389501021) (lf 8389501021))) (node (node (lf 1826959) (lf 1008885487811330064) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 1004379691844468744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803301) (lf 118761350226002) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244301) (lf 118758664650788) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1044942872669356068) (lf 1335429)) (node (lf 3557138469) (lf 1080962874132037656) (lf 3557138469) (lf 3557138469)) (node (lf 14698504331) (lf 891817738707189768) (lf 14698504331) (lf 14698504331)) (node (lf 16846250187) (lf 134154915668084) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3359063) (lf 8560181056392919564330) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 8855419025868775440412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 1004400583371014164) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952553) (lf 8560054936911655288840) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187977) (lf 10939924496) (lf 1062968272469459012) (lf 1187977)) (node (lf 134702322573461) (lf 12080185396) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839492374438441861204) (lf 882796792805621798) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136905775554777) (lf 891789696731217932) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550627467) (lf 16644333688) (lf 12550627467) (lf 12550627467)) (node (lf 1423205655862738988) (lf 131956428636256) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 7852597349) (lf 1099000916973879352) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 7453313349478921994260) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3440943) (lf 1044956066809085988) (lf 4630585349)) (node (lf 3825524773) (lf 1008919572671741976) (lf 3825524773) (lf 3825524773)) (node (lf 1613965) (lf 1062972116733624328) (lf 1613965) (lf 1613965)) (node (lf 16980484331) (lf 6272523563778688778248) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652997286160605194) (lf 3473761) (lf 972886383109128242) (lf 9887652997286160605194)) (node (lf 16107552940) (lf 100067101294636) (lf 16107552940) (lf 16107552940)) (node (lf 135804250415315) (lf 1044940126843371540) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315699) (lf 8117396129536604045320) (lf 16846315699) (lf 16846315699))) (node (node (lf 46730922074131) (lf 11544059948) (lf 8707908146763358076998) (lf 46730922074131)) (node (lf 135802102669479) (lf 102266795671606) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1062972118746890278) (lf 1826911) (lf 1826911)) (node (lf 9445854497302812360888) (lf 7231889365801174908940) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 720662262378037388) (lf 1116971880478343184) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 1008919572671791182) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1062957277017636932) (lf 1892455) (lf 1892455)) (node (lf 1958079) (lf 972892978165727252) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 8707664934791293583398) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 810733700471226396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092016033906830) (lf 860288693293219852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 7748299118475156291592) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611119757) (lf 3375473) (lf 8707755016679445807160) (lf 11611119757)) (node (lf 133602945179827) (lf 8043708252224643252268) (lf 133602945179827) (lf 133602945179827)) (node (lf 16644833497) (lf 101161445556260) (lf 16644833497) (lf 16644833497)) (node (lf 139104933028021) (lf 972888579313844232) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810733704834072708) (lf 12215148598) (lf 1099008065946943596) (lf 810733704834072708)) (node (lf 66524279119897) (lf 136351925076026) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890961569) (lf 1062972119015325738) (lf 123709890961569) (lf 123709890961569)) (node (lf 16846250203) (lf 8707754992490189996044) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 9664266256) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 9298239996915272777818) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 1004418179181199434) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 909818389160312868) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677860873) (lf 3162443) (lf 1044953871946678310) (lf 1677860873)) (node (lf 3020251173) (lf 138548935098396) (lf 3020251173) (lf 3020251173)) (node (lf 102158438020456222141603906) (lf 1044940126306500620) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 1062924286098178056) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3506553) (lf 9003056044246666379320) (lf 13892706443)) (node (lf 7852171315) (lf 9297996778346138517550) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956933029675210) (lf 120959097602084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130775) (lf 9003001974662858768392) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428896601853558792) (lf 13826023502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 855786745484361882) (lf 131955220676686) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925349) (lf 882806688410271800) (lf 1925349) (lf 1925349)) (node (lf 139105067180253) (lf 118757188206612) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830097) (lf 9298167898639304491024) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 105012487553032) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 1044950575089516626) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375377) (lf 828760191729549348) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1044943972181000228) (lf 1335431)) (node (lf 30239724199943) (lf 589848) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663173) (lf 945860934235734024) (lf 1663173) (lf 1663173)) (node (lf 1941613) (lf 1044956066809110620) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3391835) (lf 990910676686569514) (lf 13624254603)) (node (lf 11745452175) (lf 9150666010240467468316) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045589) (lf 1004410478975811604) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679251) (lf 7305712368694143107080) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 286744) (lf 8707908145663846449220) (lf 5570207763)) (node (lf 134152566751380) (lf 123157382692916) (lf 134152566751380) (lf 134152566751380)) (node (lf 12839492374438441811996) (lf 1004413778718703654) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905775325369) (lf 990868890009763852) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1286173) (lf 10939433032) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 138554572243056) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1004413780731969604) (lf 7315693637) (lf 7315693637)) (node (lf 2105591) (lf 8560117993903508357140) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 1099005860212703268) (lf 2483200005)) (node (lf 7046897703) (lf 6641602571436743295004) (lf 7046897703) (lf 7046897703)) (node (lf 15906611397) (lf 860268902083624972) (lf 15906611397) (lf 15906611397)) (node (lf 16175177957) (lf 7453115184498247565320) (lf 16175177957) (lf 16175177957))) (node (node (lf 95117487743115) (lf 3162467) (lf 1098997068280528946) (lf 95117487743115)) (node (lf 16107536528) (lf 113261241024556) (lf 16107536528) (lf 16107536528)) (node (lf 118211661586583) (lf 1062972117538930708) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415253) (lf 7453367386077380771848) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801155093) (lf 927836092177694764) (lf 1098997069891141706) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 123157516910646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 882810541734133802) (lf 778319) (lf 778319)) (node (lf 9445854496202495295672) (lf 8707628891700623392780) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 990878240020267148) (lf 8264843985735028801552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910847266882) (lf 8265123242996786741326) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047274535) (lf 909835982755938374) (lf 7047274535) (lf 7047274535)) (node (lf 8658067577) (lf 990910675210174484) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 8707691956389057855526) (lf 10134560903)) (node (lf 129204361732267) (lf 6863008536317934354460) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101190289) (lf 1004410478438940684) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 8707529810309797806088) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3482023) (lf 8117477220718175928376) (lf 1140973575)) (node (lf 133603213631667) (lf 1135001672419541036) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 122608700391460) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298276040563618513076) (lf 9002920909869565952008) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838675991) (lf 102265520717882) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475188) (lf 8265069188806141919290) (lf 136351858475188) (lf 136351858475188)) (node (lf 9445746397716005191840) (lf 882810542271004722) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2072701) (lf 990910674673303564) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 119856431841296) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 105012756471820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584161893) (lf 990902975072010314) (lf 7584161893) (lf 7584161893)) (node (lf 3227907) (lf 1062940778772611108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 79791760533807327459983364) (lf 3293515) (lf 8707908129171172032550) (lf 79791760533807327459983364)) (node (lf 7315234859) (lf 1080949679992668188) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222074355730) (lf 1098983321835044876) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1657395039200723048) (lf 7231871349203642138632) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187857) (lf 3391869) (lf 8117459212916736180292) (lf 1187857)) (node (lf 3825639461) (lf 117659421818926) (lf 3825639461) (lf 3825639461)) (node (lf 9224371956382669815962) (lf 127550328922148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 666609713080860684) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378251) (lf 14362632278) (lf 1946378251) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 14630469716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 118759604346936) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 6789149498030877360148) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6509830161) (lf 810742494416699416) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857281671176) (lf 747672311309844488) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449976939) (lf 1062972121699680338) (lf 7449976939) (lf 7449976939)) (node (lf 3522833) (lf 1098976173398310948) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p35941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc206840b0b7e1364224905b0b7a43441f8857d0af615e42ba82330916470a3f1c593233e43bc08a85b1218e0f448e788610fce208c42e87e10fde40148fc801b23de43748f088590fb220ac8028209011a006c2be857504f2181c11d82570fc6416a8f7c209011a008c00980a7210e09e405c91c50432067c8d18f9aa3bf477c80251ed8af615d41f651df8c3e04548cf85d90b6a47648cf811523b643bc360d0dd013e3d1401d823b20b6477c41587d9103a1b028efc11521ba029c843860323b60824046801b0afa15d412b87e3852a08c208ad1ef233e43bc8f6857d0af6401490091fd218e0124016920b022a3e6c01f85b121da08242c9857523be08c484382950c0609ec10c881d10421f643f1882b11d2095c9048097240e43a2905c69f0d42438c09990a8a4131da424f86cca40f109c86e4115a00a47b42be85751b02361411d905b04620a8c08a5205841200ec1438218a407180431552018afa15ec18882fb1f3642a40238127005947f68028043075608248f6919f21de47f402280471e8a3e6c8e588610fce208c8e2827923c147f6802804323da467c87785930afa15ec01691fd10c21f9c41191e1008647fe104830d04ee08628fec3ab23960f1c7cd84950252438a8fdc76b0c5947e62d890050086431a8f7d1ef20b547de06c81ad036207c28f6d1ed200947d61e1862f23e721748f8c8ef119947be11d9004a3db018411d905aa3d70c348ebc76b0d99467e2c985b3200a431c1d5804323ae467c41187e710c20f0a8cfd19f200a16cc86380430412164c2be85751b0236148f582190476091c82d8eb500c208c4151811506163e6a8f1d1e3105504562be857b008e00b48d68115010147ae80285af23d30a1487651d7a00a16cc86383ab0b5e43b42c9857b0aea0fcc1fc90d11d6a018c1f68449089e43748eb91e1a10e477e2be8575047647828ebc601012e09ec8eb519fa00a16cc86380430756164c8cf83d10785467e80285af21da476c046801b041215f42ba88590fb220ac11d905b04620a7414a919f210d477602291d08d8308242c9830d043112fe381816d067d0f461e890dd014e027c8438f45097e09e480244bf87a243748ef885d0fc21fbc04f8f4523d202348ee80b487a347a41d585930aea0234013801b097e216442e88610fb21f843f38877117e233441191eb21d616a42d5900521da43bc10491db0c0218bc10c840b0d8211242b983ed07a243428f5c01b00260fe475a8117010947a601e803723d112fe1d585930aea0234013801b097e43bc2d785ab21da43ac802860107e6476c86883ed0892475e20588770fb2232c2f3862a897f0eac2c983c70af2009c01191cb093612547cd90e921c6122c25f90d107ea475c8f4ceb523a63d1225fc0270af2008c2458199091215d400d80131b0236141f684bf01ee07c40d98150a3af13641d5808d07e60fd48758eb523ae16a407f900521da476c30080b5237e10328efc3ab0b2615e40138023013e3d1401e83c723be43441f990eb0b5643bc24d849521d2479e87184eb0915477e2ba80270036477a8f2c87723c723ec42c51e1a0b60a7411851df889e0fb28eec0ff0036004c03d80851d69476e13d8287210e02747a251d98b6243b430083af200a16cc87785930af202340138023086e3d14143843321d21da48da88cb0fb221dc20684d909b6122c87151d78036004c04251d590ee23ec40e51d38036004c8e8c10f0105473e1d591cb1f36008c00983bf0786126c01e90e91e8a47360da8150a397168c02084a1078d472635b875b05cd471e24c811f029147162d283110431470e381816d098947060fc81d30a9e205448388b09007052441088d5100546fe43b88fb0fd546f638a87210f7546ee0af86eb02f21c440acc80d117623da0a9c74f09f5022e0ac801502a502260458011011146e62f886318e361cb43dd462d8c62158c31651b7a35a053a8dac6010c5d46ce2c886730d561eea8d8c09d053a09ba8d7c14f004646b408880d8a35b049409181f0a32f151c33884568f1709fc7f847898f121e743c5516f842a0c5c8b74005800a00048cb486d915e21b28c5d18b105546ae48388d6a35323ec43b48658fb221928d3c12702a9469647d882aa3470bac0ab51a190ce21e28cfc60304ad22463f18890918b16f41ed47dd8fba23128cec12902a1466e3b5862ea333008c0a848438fc6210a433c7dd10cd465e300840aa32b21ec477888ea327102c43f8830a30b00dc01a8031005e461478a919187660f2a8c7c62f231b21dc8c5c8fb119546263e0867ea30f1a642fa487f8fce21fa8c2cf150b5a3c828c1c841105b23bc41651818252055a8bfc10722fb22dc3fdc8df0ff545ee0b3816b005945e60b48165005945de3a7819109f545d6036823296a3028414f82728dcf0c4c09382e48dc31b9c2bc86e086972d441ab834b14352d465a1834914552b0e8ba8b5107022b0c2818ac496a32d4c2818b50a2eb2b048b9c381169945c6863848f21c545be09386af05c945b60eb81df037945ae0c782df06ed45a63d287a3035e06cc0f8516783b207840de51658936123c8734ecd87e60fe47665163a2c60c0c17682ff1ffd458e8b182f7061a3fda8b1d00d05e642aa8b0c04b02ad457e8af9161006200d477f5161a2be393401d8e30a2bf00cc01c803f1c65) (ReplayFast.packedGroup 6 0x12b2258c53d096112be29e84ae896714f4259444d8a7e1132204c3af081110361d7840c880f0ebc203447d876211f22a7c5390a9d152e29c854a8a9b14e42a6528984264a2293ac3a524e90f2e1d983ca82a7150c0a95241874a490291ac0cd2469495e1dc9256a3df17548f7529983fe154290fc607243d47f635c91fca3970eac8e552058b4248128f6c06323d9472610a91c8a52f16b48c851778a5645da155c3a90555115e2a3845684d7084c135426f842609ba136c21304d913de2a184f6883b0edc20e46e7842a1b9a19ec3a706790d061d3834086870e9c1a14485877212121bfc3a506fd0de61d2837886ef0e941bb4233842208ca117c211045d08d6108823484e3084c1384b5184262d42170c21505c10b9610a82e4891b0ee424644878772121a116c21104590fbe1da83ee8993151426444c78a8a131a262c54509890cee1d3833a867f0e9c19f42e9842a0ba2171c21505c50b9e10a82e684e7084c13943f1876a0fc21f6c3b507d90fa61da83e887d70ed41f5448b8772122a260c5450981130e2a284c28abf15042af44ff8a8613fa27dc54309f513e62a184f889fb150c27e5283876a4a0a926c3b9249948be109922ea38715148e144bf874e12fa94ac175252722d4405c8f510154a4680084a1201941e62ea8230902f205c0e94f839f0641e2947c0410789209e47a8826913722ec44d484991ea2122946c25b06ed4a2e0c781b69f131b2c1e2886111d53e067c08f88a5130a7c050826ea50f174c2e58736a50b18cc31e8590a50701b42ea83f0a50303e407a802c878b0eac1e2527f8b0600848cf5063a0c6126424a8fa8a0c73edc250910a9f0b287c1a68b3889130ee42444f83a0ca12847c24f819f023e0c25090629f03126424a8f80a4fb1264886527b8942126488752798b5217da409c857102549de14481aa831306243a4846b09cd49d63a883788aa714e42a943cb80920f2a939c5cb0bed49c688a8fc1093a453a330c6630cc21642937c8b511e723d4479526d8a7207e4288854ea4d70d641a78a1aa4d30d644915267819606fa718d267034e06a471852679cb6068c72252658b9617ca931c06124c3011c040525f853a09b292ec2a50d120ada88ecfcb223a125c8a5525b8f3e1e9c3c044898d7212225a1cb43145549169228a74a4b3063406081b6a0e71f3432187829f133e24839849720d912260998488a48b4914564437b874a0dea419c85510652d0e1a68b42a4af04a42455255803200840405253808e0544928c01d0101493e2a2854109a149362a185450909492e2e985cf0f75492612d8378859f083c1675247892e3b0a922c38716ad490e1dc8129091149063a8837a8fcf1f343f3523f8772122291ec047010d48ee1da85c907d948e610885cb045d46ae33f8835a35620d291bc0e1053548d6100853324610df61d2837ca4670e943a8837ca463063c0de522f8c36029c138522d8cde19ac2c843c187560f02915c20d01220962896d12d222a0fdc87e51e38502478a896c3f907ea44b2914c3f90b320f12913d1a50fd50d2e1a59227161e0d4459152278696283a912c7a70f3a1cf28c9c3af0c0e464c90f5223807a4872910c3a50d561abc1bc521f841a025c12c521d8b3e0f1a8f1c59f0c060eac1068091007a09648f183c690c322bc4304805915e201290dc6970d121eea403c855100d48667718ef7092a3b1290bd217093e124c77452179dc6126477b52158afe16043ae51758baa45d2909c5a90b96473a908c7ad0f521e9c113834303ce0aaa907c6590746038414c48d991fe240446c45518a721f242a847e18b3a00d43f0519b8b3a466a906d1a51039482e8e787cb0f75482638e872f0f75481e04b8256907f23ec41f5201a402090c11e8fd4a403416411c9000a24748042d285a12245480680c859d203547f6099848c86570e8419551f9806e0f0a118c21100da0a9411851ef865e45d28f0c54522f600b40c581f0a3bf241c41a51db8a7215440d588b31023240440851d98cfe46ac44151cf8e9a1d2c2c8519f842208c28bac21122e943be2d587290be523f63a7852b0f0d23360c184e89173196433f48778cb2087414d482b917622e23f4c04b235a00b23acc3a50eb21f9e33087ba8fc7150c1d2875b0f75070635485910dea1b8a0dfc1bf03aa07022b8c8fd0fd1027e2c9809f21d640142d490ed0b5643bc2d690c7008615c43f0c2090fb30c3414282188ae3208c3f38861103e1f84466809f21d616b486383ab200a010c2d590ef0b5243b42c9876b050a0f1c31785710c0243721e8d005061a43ba04fc09f07a23ad239fc7510f751cee39f879f0e751b068f8881e8ae3128424d84951f3643a4871812923bd0f461239004822b1da4317409fa33e43bc08a809f218e16c480290ed23b61b0408a809f23b2431a04fd19f21de20ac34f90e30ae215b408a808d0046164c2bd8579239e43a424d83d1077e21643ec88770fc63d1404f91e121b9473e8e7842121b9479e4328858a39f04548cf90ef10561a7c87185710ada023401185930af615e41e891cf10b21f6443b91e1881a136424547e38776467c2ec87e30b69477e2bd8579092a479a415d1df21da16c486383ab200a082408a808d0046006c8cf90ef0b2615ec2ba8d8507a2473c42c87d910ee22fc3f18f45013e027486e90870c0e)) (q (ReplayFast.packedGroup 6 0x4ebe58b838516911ace35b86b2a61b03b4986535f83fe038c9af8552a75b033410081bca75707f49d4c175101622d42a953a783361d6c27d53a58fa61ce2077c0ef01e200b29d1c7d327354e863268786a73f1c041a1539d8f8614142a7539b8406157a99cc1ff26714e660ff8552a72f1bc40b1832ca72b057c37584b0a72745e401682d5067d4e4632b867c8fd3027410987e8a71f14342858bcaa71b0d440ae86ed06593c1e0d381a91e0d4e2e9c58ae30a0e29329c5c5050a262922955c5e525554e260b684c8a70f07f40bc53858dd61c329c1c18b036d04b6098812d03e14e062f383fca6ff06f4918818d04e14bae3e381fd25d54df6286840ca6f70e940c781f0a6f3063c1be53778322105427e4413831a03dc209537585d64d648b15373809e05529b8c09d26df1844137536d831e4902993c6af0dc517ee45f93268bf317e42ba85faa2fb45f408151e1831e47829b5c25b06f94da60ff92e3a5c604129b3c5af0dbd4d9603c8178a3d707e48f553638f4e1bf4381924309f54d863d391c9067d4d7e225935d910e22da9adc0d724614d6609382e0a6af05b4263484d909a1e6a9aac3b9076e13e2979c417033213f2442d2f311094d4e0ca81f0a5474a8c0825351809603629a7c44d089616f4984840ca69b1fd4431534b801e20c29a4c7ad0f0d4d1e0238081a452020298fc1f902764c7c9365345832214940de53438aee161c371533384c24cca9a0c5ab0dc54cfe44f88b2a43b048490e533d83f64cee03b8104a673038c0815337a5ce0f1299ac8971162154a999c2dd0059478612d9232818f031c8f053318cb221dc41ac8350cf94cbe0c5818d00594cb63ff8874a6571ab4921532984360d02993c8d70cf94c962f3807b25194c8e0c79232a643154c98fd29302f54c763cf87a70f0d4c6e3fa88d2a633035c3269231037a1e1c0c693178e9a4c561398292a6271d443c3531182520552987c6fb0f754c3632f844a8d671acc3dd530b8cbe0a62984c87f10314c1e01e80b8a60b186413953038e9e148c3c351ff81c219648ff53018f5e0aaa97fc8b711ba1fec45891df01c2196445c89050482041297ec64d0ea21f3c97dc52d0f0d4be6308826ca5ef16cc8c852f590e622da460c8c125e7226425952f180f20412962c19125894bbe959867ca5db07fc03c92eb8aa64a4c0bc52e990161fe2973c82510c54b9603c810725c745f42a952e1a3be1fda96fc25f0c394b768bc8340a5b703b422652d98eb613fa05fc0c9017e00b295dc65725754b5e79d828721454b5620884f8a5a7172c8cf52d1832213f2967c65708954b362ea83eea597060c28692c98e8613a2963c0e30cae0414123867ea58b104427e52c38b424b0614392050d8218ba95ed2bd0895104e20980a8a57f066c3ad84fc8f231ebc263468182e6203c452467b8d021e4433d52bd8802111a95dc0e308954ae63fd8104a56f16ac2fb52b58cae0f3c22652b3a54e154a958c3cf07f94abe0c18743255b11ac27352ab8cae19fa954c54f254f20ac47052a5a3f20412951c8830fed4a8608b8088a53f179c45c529d8cbe0a6a946c10523f219fa935c89110bd49a694c925fa2fa0412924c015247d48de4308818906720cc40d522980ba017c0f8521d801e2062909c5c9240f16a42f9517fa2fe4a628ffc1030cfa47e63ff88e29f13168c7c451f78b524992466c743119947d60718104a3d71f0c289854ea3b704cc35c82e682af004400e8156a35f012c8d751c5809647da8e0c539238146c61d591f4a32707e48ed516ba0c644625a1c5a523d504562ce8114921f0e9494641898a760622486c03724511f9e3a687e69217025c8c94909a4d22662483c21124bd24161d1923692030ea492448ffa4d62d0a47dc211242523d61d5921c91df0eac8fc48df8c0e481a466c53b119923161d688c4917700fc8e248af8b4a47fa451c21323610b2e10782ca85330e8c14c4255841a095212cc20d04b1095e1068256881f0ebc2074857874e45aa1ebc3ad07ad0f761d683dc865b0e84196429b87460a6a205c3af08150ca61d08328852f0e8c14b4253841a094a10cc20904310b4610782d0859b083c16643c387560f0a1dfc3ab077d0f1e1d583c688f70ec423d43d9875a0f621edc3ad07b50f7e1d683de88ef0ec423b447f876211fa23cc3b108f113a629d84e8889714fc22544e58a76139240ac8571029213642b884c907b215c41e482990ae20a2407c857101d1ffe42b87fe83a722ec0e948899176222242ac8bb11451ff645d87fc901b22ec406485390aa214a412c85510491fd642a87f4801f22bc00747f3915e1fca449c8af1125237646f88dc910f237c443487391be21ca41cc8df1071225647a8894913323d444c487191ea21c2474c90111fd227e480889e917f241c45f47e5920e1f9244ec9071139225e48388969107241c4414847920e211a46ac8d511d122ae46a88aa90a3235442848a991de22a243dc8ef10f51fbe47787ee8ae723ec2b947d791f61f5a446c8fb11191e6e487879a919324243cd48c3921a1e6a460c90b0f3522fe482879a8c1323243044573917e15ca40dc8c30ae52066460857283a720640e948159036074a3f2c81503a5003e3f2800e8fbf1f7c00747db8fb6003a3ebc7d7001d4a6e227841c8fb308242ce87d889cf14ec27344ad8a7a) (q (ReplayFast.packedGroup 6 0x33c8e88c44a843346c0078d1107f20fd46e6541f8d5a48faa0ec5ab2321364e3b78c4a9ab70e9c6c9916f1ab55066021803717ed505e2c38272a8271c9c2f85411823e0e941d3940d05d21abc7004c1787e60fe460b4c89874a0e9c1d4826d191209aaa07d40f0b36166466d540f9b66169c67e5409a766003aa01c3a5074e4fd609382e8a7e3043c930415982b205d29f6c5af0efe1b729f3c3a711fe0d9466a53d38b0e1b7a9e5c011279300740aa53bb874e4eea9dfc3a5074e0ea4116801d05d2160411753b585c60b842c0801d04694e361d283a71b764fb46af4d3987e60fe469c537d813a09ca8e8c0910169382e9d98c109a734ecc60b4d33a766300a697c113057934ae1d283a91a4b186c05382729a43226c4614d1b998a003a68ac2eb06b9344e29f80ed03a51f6e43387da9a230e9c1d485d500da08d2686cd811c2e1c2c7054cc5874e0ea491c4c898afe006c11a4c4b8b42086436091b497fb024c9be80b897c709d415a4b4f87521a4c1488113057525ee2d59186924f1b5c26b484b8b7a0f5a41ec0970c0e10323b3c09301710e562aa84ce86db018c8e8400fa7ea25ec09a83a503b6078c4258d11072a312c0db81a31486298c1b58d0d051a212c688897b026a076c0f18395036e0e9462581a314c60dac1b683a714c20b1c662800f1a5e166c9da82eb27ea00fc10c882110a20e6c49383a914a620741048be3073a34cc9f387670ae616e42dd883c872b212c68893f527960e541b58b4e872b25ec9da8cc5001e34bc2cd82eb27ea00fc10c882110a20e941ca8b4d027628725a7c28b1a19212e5a78d39198a003c69793b5062a212a5a7ccc5001e34bc2cd93b505d64fd44bd803f0432208446a8823100a04d41d286bd28120c7ca068d21238e12640d186cd1686312c1c58d3305222ae24bdc00f0f4a1ecc9da8c8912f60c641d383650e6a34bc6898d3928120c4c688834527ea33142cd82eb074a091c5fe8d151a1a0dac59b9403143a0a440ae8c4b02ee00ec4048219108e2084196939711aa21443c78b4f0d960e54265931f16a52ff60078d2f198a091c9df8bfc9a2b502466293b505d60a2c1468c4b1a6648143b586c9904223543644d13874e503a4bdccc5001e34bc425c2451a25003e66283a9001e09d44258d0d04f64fc4699484b84ea33149ec93f327a5003e9e4800e81d306dc22081ba801f331468d803f276a0bac10c882310422144a098d391a4a003c68a839b198a4ed4175803f0432207c8f881a71a561dfc69993e70c5d003e4029411198a00fc10493b505d62f8c1d2839d074e0ea40a3814903ea2e1c5a68afd167a25ec36b818102ba2e149c6884b03a603a4072800e9a4b1d7ca0b8d159a4a346ca098d39283a34542d58cc5276a0bac01f821910461fcc1d283a90e4e1b748c88587002601341398c4b28324fa4686541d8b56125c6928d210e4e506e35686dca833312c0d18d1aa82f33149da82eb1a3600fc10c8823100a50440a483a5282b0e2c5a65413998a4ed41758d1b007e086441088d52812504c695849f0eda1b32a09ccc5276a0bac68d803f0432208c43091cb08663452a04c6a128123442a08c11f023a3484a068d10a81f1c141b2540d874a0e9ca05c1330d720ba2a04c3a5074e1a7434f82e90266348268dcd1b1911501e2aa84d6a7e31a3c15b4d1b998a4ed417583a5074e4fd468d8d1106260c5c0938d131a720ba42d2869d27e2501ca06821910422354a04940b0d955036662803b0086312c2218d14a80f0e941d3812705d21ae469093b5062e501c69c540b874e1b0c59e8351144550261d283a7024e0ba435c8d210d3a33149da83171a72169417586cd280f125468a9405809e4a5a9f8cd1b1a224ed418b831327e14f9e30193e71a19500e69987ad074a1e9469c87830ed62d62a00d1f10c514f169f080b49a374fd49e28d1aa7fb0004001825923060b429faccc504ea0a1413b93f49a3733145fe8035276a0bac9fe93cb05160a446868d3306d6168410c881d10424694428921f072e346c3b7842f1a554ff65fe8c4b27fa0e945fe8a1d00fa2d229feccc5006a0dac68693f901fe4ff469993ff851a4fca9feccc5276a0bac2d0920527ce208c40f87f323e202ec1c5862ea7f7481440f91f10b4218aa9fcc3a9278520f614b883d0f354f2e1d28ab927b24f2a9fbc10d05694f661d283a927b14fd66998d0d27e70e941d492f8a7e3344c69c87ad0f4a0e9c69987830ed64fbe5a2834d14594fb635782e2a7d74c6c05c53e9812202e29f3c3a5075217f43008273014e346a9f2c75f0dc94f8e1b5860324554f863f7881ea7bf0e9c3958360a7bb06d48b053db8d5a1dfc37253d9813a09aa9ebc3f70b7a015c1ee53d5896a490a9dcc4b5276f17241f743cb8b660f2a9dac3a727724edc68893b5161d4f4610c86cb11aa20829dbccc5074e4edc9e853d39a660a1c62553d1a7724f3e1d38b0ea79b14cc3c353cb86d634329ddd3bb06bd4f2666285a70b42345421a8d32a7730e9c1ae93b8a77f0ea408b82b4a7734ee49df8d12a78f16b41e553c58752045c9e1c69905794f063569256a77f0d3450753bd874e0d729ddc7a5074e1ecc1ae8736a76f0bbc9db53b9a76a34441798cc4a76f0d7468953b5874a0e9c17193590d5e322469c831119894ece1d383a900c208b29d8c6590cf9) (ReplayFast.packedGroup 6 0xa446804445a81a33ac24a869f0b0e34e466588e71a0223b4222843119ee339404b860709b611f48ca840c91db239c680940d19d6125434f82eb000623b442f88d50d9a1db42228cf691db33ac24a83c691cf161c69c8ccb0c06503467584950d3e0bac3b5827f10031b3447391f12335164e1d283a726b20b8c3578d071906076c0f1830f1002164c680844519ee06ec3b681a714b920063d687a50f0611143c24593861e159e3b58b2483a732dc4754143812a050c2d18cda82870254a0683a5074e336c68386af05d20b8c18b811b19d6320c24b80410b32167c2c985650ace003c10583a5074e1abc17482e3003a0bac67e8c451a022ff466581431002223423d84a70862339404b87d700b64edc67041438292069c6788bf119ed0256160800f012a169c2d28c10812b050c4768d1b03a6010ca06800f04160ea460f93f917d237dc63f8311046e02545f14cb790c2472a63fc00f1c522f74633c2371b112f8e5f188ba98af180c3154c398b0215e42fb4c33878e47cc3154c1fa7f232da603c68d0bf1074e007823703a5300e08d941083a7050c4768d1b03a52fc63bf87270db92f7e1d388558e660d920e9c00f0472074c61f810d17e1074e0078043281a082c0e98c7717be319c62b885517ba31fc188809511752f761d283a717b921561d48275056e1a3c1428c7a83a7003c11c88550622074a42ac10d10a92f76357831505c521561d38c0b187230bc394831506bd074e0078239008650340b88219021a2f7404a8c1e82e309d49ec800f04720ea408682b7185e300c347827b1865050e4768d1b0582003c6d98c5b193605c40a18239180d025634f8499023e0ec4007820b073a20744118821111a201446a847b08fa471c0a386cb0d9a1bac0af87430a1a060c0fa87bf0e2246ec47b805510aa074c3eb809509d130469c68dbb062a34ba603c10d182105c617583112719050e0b881431b6d05c61d4868f180d050e01f940d1b420b041d283a7050a086440e88231042207c8d2880511aa47c4699938d1b761abc18a82e91aea0054011801d0286067c0d38dad085e366c0b880d9051634fa0b8c6030c5e0e2c90f4143823e050c0b88083182134ce24c869f23ad23b600783a5074e4d6418988ed1a5f08dc6ba48ed874e0e949ac831305d6003c1d480431a6623b44128219046e34bc13a93f718ad34ce1d383a526b20c4c0078d33046e315a699c3a7074a4d6418982eb2806161c34e812722de5034160804b1a6634e46a986cd1ab61db48e68d4e9ab7010c60c88ae9aa7003c11b8d5a9a730e941d4937c9a67012c699804b092a126c8e68df29a67380424791cd1c4534be00782370472302a68dc23b001d0db6022836c9a2b018c0414c2b85164f6260cc82310c20f1a603c29105752ff61d283a90c224df25f5c3a90579045630181148593136c206400f97d63454164800f048e4ecc9df8c068d831b043154beb9a3610dc00793b31a7234cc69782c91a2a166c1238beb1c3a207c8f888230fe620748d48d1b0866107c6998d2f059234542cd8c2b183246d43008bfc9a7334e41648d15001e4ecc1238c329a7310d468d4d339a360b240078275191234cc69c8279050e10d46aa4d39801e09d464482c9189e09ec21a8c7a9a6710dc68dc00f1ade34e46a98d1b001e09d464482c904f234ca69cc2c91a2a091c69782c91a2a166c70e8d2f059234542cd800f1a22208c4308d391c16003a6b7c00f1ade354c7054d6f9ade34bc1648d150b36373470ec2f3043137361648d150b36003c688882310c234e669c83c29adf003c9d9800f04ea32241648d53180609ec21e8c329aa70b241238d149a5f003c9d982c9006a00ec0218c11086e2faa68dd3b317d5345600793b31a363454697843d1c4934be1648d1b001e34bc13a827b1aa534be68d8c2f1a2a35bc70e8db31b9a21748f88c17075218ac33a8d2e9c3b10dc68a4d6f8592346ca0785a10886389268acd1b1a2a389470e8d1b18ee35bc1648d1b001e09d413c8d539912354a70ecd1b086a503a6b7cd1b1a2a38941648c2f006a003c70e8219277e0bcc6b74e1d9a36208c4308dcd086a36ca6f1c0930815373616480352355345668d8c77059230bc01a85a1050e305c68a8de30126373440e8823103e46a43f9886123e2103405c862f0a1a38742198db3235750841e14dcd9a36305c16485a1001e34446e68057006a0eb410481e9074e1ecc1d4920504860bac11793bf1b1216042db8d6f05f60be47148cb727be131c9218df70d4e487268acd1b18ee34ac6a98d1b059230bc01a82870b42305c8d583a70486362468a9204a357024440e8823103e46943f991f104ae02d4315862f0cb21f048d58904982f180c3008d531a56378a164c00f2766305c1648bf700623112631c36b27f9305ea0482c9283210dc66d485b989e34ac63142c990b6336c21a83a50752003c1d3822f0afe08b400d827310b6332c0298d1b19fa34446708cdb27662fdc1fb8437188a02449df8cd1041e0eb42db8d010b2a180c14082c90cea18aca128c168593083ca1187eb0592305a8d0d1a10815509646582c98fae0b242b94c17874a2d2242dcd1b19fa0e941d4800f074e08bc2bf822d003609cc2db85991a224ecc60b83c310b61f7443187f51996508c33a85eb27cf1c149f3542387520adc15e827501fe)))) (q (q (ReplayFast.packedGroup 6 0x21644468df31bd216bc23982c71ace1abc18b86e5035237da239cde1196e375c2478de9007a16641e38859076215042a2854709ba2a445e28bb7135211cc23a80e71bf637042de83d50ae61f5c32d80910897112c44486089bf715042a2854707d62eb403183f918392a466f080ab03ba079428285071bee06f45484df7815607740f2864d037a33a41418a469be702ac30f84469bd7091c6774dcd81d632c26ddc59b007608626dbc4db058d36ce3578127062e0b9a6d6c32f22dd2bd62d38af49b434fa49a688f49b3703ac7074d8d902a22f42a64d8980b6170c1ed4d7da4de1c426bac15f03fa1f0c6b7d2950a9d35b63e391c09abf1da45e44d5b8b66356602791909aab15142a38c82822b0a0408a4d538b0e12326a7c5410a862a445e48507179535262a185471a8b029c30d841c9a7f1abc1734d3d8ebe14d269cc01b01b103ae2a08545099d039e07380eb0fad34ce2a28543191d34be35786e49a0f03b49854d018c82119a67bc43d0f0d33ae0fc8ce58fde153a670c7c925321fbe953867e8fbf1fbc3ef4cd180c248f2665c32f06b9231e4638861078533062a28543193532ee382924e996f1ab49264c9b8252121a649c70509a1323e1dc91fc9907018c1f54c7f8f9e14c49cd4c7b952231de2828a8c98e71d6c0cd837c98b70e2c50e4c338b3e30ca629c06d2599313e3e8873c8e7f1f3439f4c45825a48fa164c093059122ee14388ba987f09e474c48038506200a1eec47b00120f7260fc30d05060862608c74f09ed200e18581a3100608625fec09301692fc634d87bb17d3135c37b84ce8817024c2054be38b7a0fdc02b83da881718042054bdf8c060a049154b4f8ea21e0a5a2c6db0f052c563819388961b024413c8259241a2bd60218218956b024c300918f08152a8e6bc872b1b55210e01d80351c7520be130819706ed200609082f305a2200410c4565807e0dac08e8259105e4694421881d05a2159410c4935862e4c9a42dd26b078d210635684eb24ad206e02185a7078d200641f881c888b003c11b823b1aea2f7c6d942cb90be0f1a163c1210d4e11f212ac77f04a716bc372421f8286025400781db03c6094c62d8c53187e06dc02185a705e6047412a8219103a208c410881f104a20fc430885123e2200418d831f058e0b4434e821f18f60b2c394823b18ed0b2e2d793ed0dba31cc3af81a70731087e41f811d05a21a742b682cb234a0eac007820b074a0ea44208c4f10b646d41e1862b0ebe31b439586dd0aee16ac1398c77011a178c3eb821f15e90b1e08e83ab074e0ea41b58c4f088a294c1638a60888b0dac42d8c4f023a0eac1d383a9034e0e2c63991b518f61dfc5a28b09058f0b1c007820b074a0ea42224801823a0eac9e7880106d6206c6274801801e0e94400481b801e082c1d283a9058e2bb4222c221043e206c3eb85fd011a09ca12ac27504ee0a1462793f318f5094e0a1809504a6326c01f8d5f05e611146db85a1050a05c440e91a5107e0954420c11d001e0dac3018be90595111608e803f001e082c1d283a707522ff469f827706d60a442188935156a2a8c6cd821f012e4d2c90f4255985634fa129c0430b4e11141758171104621841298c93161a0f1a129c0430b4e0bac0b8881d107e469458a8be304a609d413b93d9191d094e1298c2b191d094e1b5884104aa094c2b6800b05a121061b58b4f1976180c420825900160b2a5f1c0430b4e0bac0b8881d107e4694007811d17c609dc1b582cb05a215b45f4c21d04a92f8e615849d0876353a0b8c00f075205c258ac2eb0b4e010c00783a9183205c610c823b04ea05c415a48e798320862222c3a5088a2f8c64982f3162a0dac4734be386162c6a222c44519262c3624e843b1ad92bae301862e888b003c179844511ce125c250849d046e2fa42d3804317c62c341428219103e47c45758aa897d32ff46ac8d491a9e16bc9ed4b0d9c5a36346fd8e111aaa1ab43958b0d1a712bae3008aea97c72f8c6958d391bd637646be85770b0e1cac3714be39a9e10bc6a24b0d8aee1b8a575c62f0ebe0a2c6ac8d3d1a9a297e39586e091cf169c0218c8f27b22ff469c8275197617f42bb85870432207c8f8919b0c5e4f94660444585e6003c1d283a707520dac575821d1619050e04a8cdb188a050c2228cd519a2239c17b8d0727be33c2473c3a5012a334466d8c45028611146158ccb06d60e9c586800f10030ea410e8aea888b335466882eb088a320c18c8d070b461a844738a5f19964f645fe8d3904ea34042fe876b1001297e66a83191a0e239c1b583a51699239e0258495093633ac67b8129239911166688135063e3354222849d19ee33c43959406908b087452f4841843a003a416cab5043a2a8a222c3a5088a4f64665836b1699111608e82eb105a15b42b288e704ea1112416c2eb023a09d45f18ccb06d601041688845108220144168149243e069c672842f19ed2f8e5fe8d391a0217f42cf844482873114668800f064a0e941d38c2b0286332a476c5770b27161c36e41d3874a0e9c59b414386d62cda04ad40d012a050c66d8c4519d6164c17581d31a0e0c5c6418c03092e2d3c6418c2b19963404301827f088b01041d283c710c6217440391f10292505431741d3812a50340a18c450b260bac66d84452806320c67584950d3e074c9f386ca91cf) (ReplayFast.packedGroup 6 0x1a7c1b48d711b6638ba162c44b001a352416484031b3611cc1628475195608ec64686030122166c1048245048e32645fa80610e0e10842b74707876246942b982570d4e0a5464b832f045915be65a86030076166c2a085430fd6232c2b793e8858b11cc225800d1b360edc2a2854323fa325c1628605883e327a162c4750076166c1d582c50786039e07383f319450b16301820910b2218c8d28573104a2f7c162920488e7112c301800d1a920b24201803b1b36166c239819f27d21fd443188d30c56091c11d85e70786107c3024473801a0b24239844a8b732f5c2838bd88adf18bc28685130a2a2f1a239c6031a92100c6cd859b01561eac3d181e505260df420f84210f0e15bc0d484731b6218bc1c8838b161915be01d93e9148229343f9838510464812239c8cb11a646944128bdf07064812225c00d1a92366c6488d49048e08ec6028cd11a1d100e14382791aad0b26211800c80b30f1c9a680b880ab15042a185b8801b1c1c00680590806112c02a82c90c02024c2398d9b0b2a15bc384920505d61b1c12387d918791c1e00680590806112c02a8d9b0b2a11cc16480930c0215bc383870981d633d22b7c5410a86208c40f87f30add1c1e6cd8055048e4814122823b05d61b1c6078c0105e636b460446c7822e196e023925102a9181660a8cd11a3116ee1fc88ee8b73218c42e87f50adf47c405c862f0a6f067c69e4473807600f42198cde80ab015461b8d9b048e341202acde9008e01549e4923c80ab024c1d78cc11bfe366c1758473062634146b88209007636ec090881d0fae014c02a923d186d01562a2854700ae0154256cdd3250634da239c2eb198237fc6cd81eb0f62364423983171a0a0cfc6b882090b3600ec6dd81210d4e200440e87d706d620fc0298d57059e0c942dd8d3688e71e8c3d88737249e3852225c40305120a0c6824403887200321edc61104e10956357831704a9083e9a683c280b3003465380590866327c01e8d9b0b320fcc1e18439197e024c42e91f10a82150c1ed819f0a6a1d7c10743db887232fc64f803d1b3616641f983c310c61fd414480b880b3003402c800d194e328c6cd80ab0a8207740f285430b3200f407383c3087232fc1ed875f036e14d21edc85d23e21664107c2892369039e2a2854707f20fac0318bf480b310cc64f400d9b3615142a3847301ce32d4653800d00b2328c9418d55191a09045fa4059998632d464f80ab03ba07940dc8059198632d464f849b07e6150c5d5405988ea126c2cb803d078e217c46a885910ca0ebc5f085450a6e150c26d84df19560ee48fe8c97041e1a8422587070e1215cc30284031186226c2b784ad09620fcc02c83da8adf15042a28547177a141c54344758a8a151c2df85bd191a4a0c651444b8d4237ca006ccc31b36165c1ee8cab0d3e12442258ca30b7a0032225c5450a8e0fa42db800d801a10d43008cbe87bb15142a1924d090e15e400a919081cf26a423980e7059233040758e1b0f561e8c2a18df10922136c21a87811abe3852164c0eb1bb9039e4d484731b3634a466085b90756166401e80e70592375c6f6848f0d3e0f1c42c83dd0ae6082467443dd8a8a151c2df85bd1a3e4a0c6e042c99b36166466082c91bd60f72164c03d091e0b248f283c687bb33049508c2281cf26a42398d290b7200f46cd8599075633040738dd71c06024c3008607093637fc6a583c710b2218c42f87f511aa22ac1ee8c231aaa37141f9844b00b63344691444b998235546e288651bae024c701856f0ada1f5c462811b08061b1a1eeccc107ba03fc349828d04820ae414e8d2287bb126c01e8599078e218c3fa814f835202ca073cd9b0eca039c60e824719d1039e23987651bda26a469485b9007a366c2cc848f078e216444688650ade15b41d580ab029e1d1c6aa8dc107e623041ee847507aa039c048865b088e187c22543dd8ada15a41ee43d588ea0f543eb48c19aaa37046c48cd11a3d053e038803d0b32123c1e3885f1156235443187f510b222342a085430a8e11dc23e800b023605840a78bbf146a07f40b9880910162e9444b88b507e6154c3c784b28ecb26a42398d290b7200f46cd8599091e0f1c42c888d0ada02ac3d185410a8a07740f287b109b636dc23e811b0eca35cc6858247187a011c26a8de10e6d1d962b68473135234a42dc848f007a366c2cc83c710be235465d8df28d8f024c0a7c5410a8a01c40238c930d8e1b2c3b282eb029e067c059851910ff038c9b445b98a8215146cf8c930b71003626d83af059221f443f88911032003423e45b99b7a33046d28d9b0b2e2f9429b88e51ac2337c10485b90c0e350c11d8247048a346460a8d790ec3018419785bb853a08b22dcc49109b61a7c2cb83af059221f443f88d511222064363847708fa16e42dd85bd0ec21d940b088c091cb124434f8db7111a23946f9c76d0d8d378618981bd029d34a66cd8d29047633d2694cd9b1a5233446e6cc27048e33d2551c061010d2a4609382e688e7366c6e68d5b08e626a60758e0888e711cc4d4848f1b56337c1228aa3249d26a665b85410a8a133c6f8447388e6024c65b89a909b636942cc803d078e218c3fa8a911acf06a405c4a91850633ba546c6110c9d26a62a180ab03ba07940d481bd15191826953867c88e732dc6eb8de11b3e166401e848f078e)) (q (ReplayFast.packedGroup 6 0x49b616b833e85fb0bf47fd501f83fa04ec94a926c950f01ac1a14a3f82be2a1c9c284992751281e80f83f5202d2216071888493f328fc4ff8a07028227e23c7d17b098d1c4e35686e28e1f1c4c3c7870ea70f0f3468253778322122a9b8c52709f9059e263816709814d76050826ea6af077c2644ce982ba33a2442c163079e1bc4442535394020d5c55447df8a564b42386c7df017105660ac870ca69b1f1c2a9534b8046007407e5345a52a1532557c2d3097d291e0b68342947f2abc5238a3e955f04e409d8aae909b0e84378884d272d4cd6169831e910b2214226416782ce122a649c023031a324a8c9c2d3248107260e49192a64f0b4c920932183be0d0a985c4fd09ee065491f52f58dd612ca972c7c90aa54b363e4854aa25b07342264ecda25a3b32962c38d14e5403e1fc83f7201d4af63db87b50f5e0d0c1b781f09be71f246f98552a55f04bc0f845c38b860f7a947c19b0326122a941c16d068149be265873ca49b3dac7a983f31ead44de77c911f07ea44da911d401103d211e423832ca43b20ac444854b0aa614040e292bca2ef04b4245512f8e6645da5a2ceef222e0fd489748f78e6617e2406c7a90f422d120bdc71311ee20340bbc17b038605da906c311094223928feca2906ae2e728f1c3591451475e0348232a39b43d475d83f92199471e8ed83428093012404151c18f8e35f28ddc06d233d3b367768ecd1d853b4e7698efb07e63b2a8d8c06b097a0fba195c1fd0dda05743e38553116a202c42488f3065605d417e870ca3573eb46488fcca31f122c264517f8026006c04351778e5616d2880c7c71f8f07f42a94d39802234e2717d0011c5e39a27b6d1f311e93a66738901307ea4072717c3f5200538b697a85529c4700cc7354e1b879e12ca707c12705c9382e1fb83f92201382638591569c03008c06c448d825a12326becd7d0aa5291e09f8a469bff1cac26b40bb8dda1c4205bc0bb000202da6fdc063247537de47988da9be722dc46e867685530aa43394ded95720e145654deb840206da6f4c319011537860a4800b0171377600d826e90031a9c4004c45996e31122b2c2f50ac9375e0fe93209ba707ec9724cb58b3e46c260ec48f18390b1604882c4900700ec4014c018b8a32d2473c1ff180123962d388e691771664472473f874a1cfa104c2091175373618c93bc9b8b00f41e34dc18b3e46d2689c3a31a2536de13f93e29b63141c9c74dad8a164aba43bc3a310ed1d1e2d387469087010c4214d918a524dda6c4c203268935e629492c49ae30eac911490d8756243246fc20d11bd228e14588a2851f0a3c9b84d678a8645da6afc95b13360e2c4924d579fc23db42508fd48b7716642dd4d558b4e12744734d3d808e055269bc063247934a638193569a4716ac39392729a3f17142e387ba9a331abc18a86e286571bb41954d0f84b631ca682c54f26ba113267dc19109f50c2618283091cf133a603e834d270d333e2c1857b0be132fe03583ea9977077c0eb81b88c27184c20e4cb58c1616a42c84ca78a52122a651c5cd07d9325e03381f0992705540dc4c91893612847e34c8d86b608ba63dc3130375319e007823b18cd310e35982e6986f08441da85d5239d307626d8db70a3a303e454888e981330246078b1b0272288a607c1410276283a604c9fb14aa04fc5364c059ce20bcc75146698cd21642600c0e122fa4a625fac6250f8219f25f2c0e30cae11325f0c6af0db9239e02188e697bf02741384bd78f421ea43c04b0d8f961cd2551c54326a52a8632b8ce0859f1a841674a878f8e07f499a939491cb0fcc94748c5862a0b92460d2a101d6373236fc6af0dbd226e63d8a8e90db0a741be476590da208a3b0c7830a691c1e03091dc8c0b012455145bf819a022a2dcc1b5011515be18991a688eb027413743b185fe0bcc6ae40e7801a310c073843d197d0ebe19782e281cf003462185b91b36003462183af01ce16fa1d7cc8704121c1c1d88cc30ade366c23a859b075e20644308605193e1d1e02183c28c0b003421b8c42876300346218d9b0762039c30285b3193d0ec61d887078c02180c6538d49192118160738c9f095b01348c843b1895a321c0068c431b360ec42dfc437193d0ec61d885b9884a329a1d8c43b0412166c23a83b100860f0c42c85730d4e325c8d48cb509b6103404b8c91048a08ec1238c99191a1d845fa456f8a8a150c34f86a11956323c64b440383fe45fa164cde909b637fa02ac5b915410036006842300a90b1613e8d6680ab00346cd82c9058a100c6a48c910b2a109c64f803d01ce01541e144039b360b24162800d1a92324465a86050c060a042ca803d01ce100a256ccb71955100e3b791b0858b0b24162800d1a92366c667842119f6100c20f8cde8807180c14080910b2a0eac01e84031a163304677848f2446478c42c886310ba0da444687f523e236cc05c862f19a6143416344738a1a112e2898bc680ab180c1408091007a0152201c3ab093604548f9922285933414162c00d1b360b2422582c5197e11cc2018cc11bfd11ce2a285470b7e16f425644038806091c61b44038a86151c104859b1a92100c2b784730bfa10740118013007608ec69b926301fe47443f988231b760bac0aa456f9a92100c01d87eb048e08ec61b8d3724c603fc8e84473876246942b9922b0d4e) (q (ReplayFast.packedGroup 6 0xaa61a28501143e185436b87af055214cca65815b16d624f49a254d383fa248aa65d4e106c921de0768876a897173c11747b58f6e1ed43d087af277a0d0433485cf28960a4aa51cb3f069a289a46fcb41069a28a2419c6071066237a954c7c9255219f2a38c64d20bd0aa62e782a8a0bf51c43d487a129ca417aa49c6010c06421282fd05f0bf2532a82fd4710f521e84a72846320bd51aea519490a0bf0adc338810b0232524c2fc9471290610cc299852720be135c3d78365264e51ac766505fa0be17e4a6994d91579534ea3887a90f42534ca72c6d70f05534e2fc94d2a9c70a0c79f546b9946006ca3554e1862a0d0aa6fc5010f0d417e15082b69d0f3a1c80594df1ced3a1e82f94df046e3a1a82fcebb0472417aa6fc243047a3f7aa6ed00b1e9609e484554db9dda3a0411d8e70a9b3044ca48949329454ff60fc813b27f9528e82694a3050252e2a69d471292641faa48d4d329214b5e96b8fef05023c72a69c281050e3992a3ad0a31ec609e4819507fa8ea41fc81e82391df151d6a3a8e7704763a1aa3ac24728e951c6a38949d2997524c73154718f5e5274a6594950226534c21c87a90f4251c2a6bc5cd08a219ca9a2c1fd2689534ea65949d29a64914a4285e929263bb4a6ad077047240c2a69c7af29264c9c1b254d18aaa1e12a67ce3907f23d02a66c46309ad532e3d487a108c610e44938784a993126c1e34e3d9c7a0fcc723513987f20fd489c4a4186d62902a63cfe704fa3c52a62c28304ee3c9a71bc2771c6d530e24d848f1dd153067418e7304763bca798cf2104723cc2830c24304724182a5fc49b11c952f611e8fe0a97752ec719827d1cc952ee71a82791cf538d671a823b1c8d52e679082411e1952de81b82411fb5528ea51904ca96b40ac7bc84992075528e11c824704f23cc27c0cf810472528a99bcaf50b4e010c99b54b38b4640fa812d02504823f5aa3acfdf048240f27cccf931f4612547cc4fdd95ea4b9c3a34fd3864251d418e4e8586420cbc18f4e639fa639f473a8e63047e39a273ece7d048a08dc7424e7d9cfa3ae27e9cfd3049208f41218fdc9fa741747e9824120114176123823920b952c62cf85992079447e2cd85a10b4e447aa57c5cf233d39f611d8e7c9f1300dc7c4546b8f6e1ed400e806b28d5439ea5784a1092e439aa57d0cf09324312750c69f0d423a82a56d4ad1ca6395c24a8e60a95b52b425084971dd152b676584991d8152ae24b902ca953012c8ce54a7a02e3f541208e6a9cf73a5c11d8e7aa94b1a7c36654a39f02090481f927b1ef552868088f730932406aa4fc6d70bed52762e2949b8b5217d2a4cc151063d416e75a90050472416a672c7c919c9525e82d90eb04823ad2a4ac6d71619524e15282b6a09b413412082471f9d41367f982392099524671b827b1c65429e13c90a6987f392461f8e76a5af09ec96b548f8b421654818548da22e455c24a9144a8ef328ca3b801d0915514e35c9452a91700fc72954898b3e448a59dcb3b14e1521e36d85b4a90b29a455e8387169152063d487a10f062034a4054838f521e843c354818da619a23f7c7c90fdd2cee5a9838715890d461a88b3a82b30d440ac547f8f9207f49775427a86e509aa3ec12d090d51ee97285e30fdd51e62f1867ea8ef1ebc2e6938d285d3ee67dc84951f554a9e96692a70cf551d609381509eab0fd47aa54738f924bbaa38c785063206faa37c6d70e6d51b636b8738a8d706740f853e5a4ea4f949205469940604ec56654678e86060c28684e6a8cb0ba418f54638b5e1b7a4e9c9d313cd50ce3db87b50c2a09cca1980a103e151862648980a8bf279c1c889cca8bb476c58a53a18a664e824e9c9bb0716274aa2dc383070a29da97dc64d25f551660fa89baa8af141453754558c921642474c8e90ee1514e099848a8a47148c3c054519d7a0fd4867544f939a27941ab89b2a25b44b4264540f85a6503c1bd52fb8f521e8497d45c380b6170aa26c0450105512e30a91b2a8930fd48985447829606daa22c7bf1735510e1c18b48a8830b4c417543f84c202a2a19c0a3286538b671683fca87b29c45a9838b17350ca60ae8328a8772c845aa838314e550e63e38b96a86f07e40fe89faa86b444c775912b87ea44aaa19c61504e550c601182e6a3fb47f4590542f8b9a0fa2102c2050abd03c6078816900dd50962ba9424a1570bd4855542d973e29cc1c58b54a85729dc2838b94a85344ac8a783f71dd51e3e9c4878ea84f289c0fa8a70a84b15dc3395133a2660fd488d409b813602640f854238022004c07e512d80ce0fb2259c6eb079e44b425954218c2a09baa0cd2a7259950461c5895c93fb27f40a08a14a81f077c19f540987f2390aa00c15d16794ff628893449bef37dc387426d8c2a09b249ecb65027629a249dc93d127616426b7c7c31add4fe62e285f4a7ef007c1f653ed8b02161c339415982ba1bb40ac53e7867e0cf40b4919ea7cb065c13753dfa7be0d0a9f1c15d203d35be0fe813f0a1e35ba9efc1df06fd4f6e305864ea7930b4c1bd53bd8422085419e53b78f521e843c148c98a7a36b43a1889f11914ece7cd85551f3919a63368668a753144409d854d25274a4c0b953978722290a9cac535088d4e3e0258150a71b1314260816b07d94e261dc83b509814e1610a83b90d72164294ac1c50899) (ReplayFast.packedGroup 6 0x1b926eec22f045a15fc6ee452b83221f7c29588fd086206f28bbc0fb0d6245daad4c8270499569e2998788ab4b14cc0df42cd8d420dac16655a38dae1ceaad0c6f90e79439e27684849f33439c7cc5509a8a62c52125c5e504953cfe79182771e7d52ce1098292a7c30a2478952b7a8a64f0418e51278b3252ca058c03b04324f8405850fda24e43f2957c57f0aee17c28a2c2132a11425669491bb25053cde1d38165255e369e37c833e99b73cdc84a901904f23d4a222ccdb088a369a6bec2b708ca0ad2422c00f074a0e9c42248f18072068c05c4847874a0e9c18982e0869f1c9c95b41c39f86445c24b914481771f1c2f4834f043a02ec6be88f10386211aacfd4550f05567698d93e8ab37045c15c51318b521a3c3275127a26212548935599a37603ec80741898a120622acbc07902e5565637b84c0ab270ea433787baab23080406581bcab1f17241f4419583320652ac6d5772ac213f2ac5c13916591066abb8591083213f2ac4c6ab0d5a33eaac3c19b0eb60deaac2cdfd092e36e2ac1c5b32322005c2c855818b561b72abfcdb9079630d2ab0c3b70b5e55820cac195005955f6a7487baaaf7011c8ce52d983364b62abcc53b0a722f1aabbc7530eae1642abac5a509221db418694a4a4d7168c93555738a7e14ec5da5571802e00a40a8519980264662ab7c5c70df616425dbc53f0a722edaab6c29d237555ae15691baaa9b14fc29d954caad3126c7035567aa7a55960d2887d2ac722ac28c460f8c1a183c27b55618c1e1642aafc03d2a7a47941e1555d861a2392342c4b51b7d103e34287ba812f14fc29d80970c0e103a313c6012a7e46343135533aa7e54ccaa1555b8fa2556637b8734aaaf00740a85555a7aa37f2aa9c53b0a7214a42978bb0aaa30a148cd51fb851247eaaa7cab50d8a4812aa6c86910ca21ec42c840900020f0aa9ec53f0a7654f2aa5c1b526a1552635082fb0599550e29d85392a8549ae24a83c524d6551e29d853d0d3e11da607c53b0a7a1a7c2489547181e11daaa3c53b0a721da42488516aa8b007491f55418a7614f424a869f2a8223d2aa1c7690a2d55069358476aa7f14fc29d8601080d212e29f853d109554f60498408aa7749aca9b5539834a1462a9bc53b0a7a047c23c5535881254ce8d488a6aa6304a4016552f80ae0f62a96c53329e154ae24788e4aa53195c2888ceaa9cf1dac2ce8628906703b4a73420d841a20ca849c6cf0daa19a2846c3a70df21eea807c06d2a5117be2f785ed0b213a3637b87369cdb423484983f71d19281e736900f140d54a62ea83ec9cdb39d473583f31cd926c603e807b1361549e37f84c68bef15fc2bb85f6aa4b1acc17153d18b4a4f42358c6b50d621eeaa91c6fb0f761ad4264501189224042815c495205554862e58232aa3f1aac35487baa53b1d0c28487709b0b03b494e4d819b0a36040f8551d8f2e1c42a8dc6f50de61642a2ac63928a94a163e892850de61b3c39b52f582be4bd2959d2b311714d960fd9364aa331f249cc441b8836115aa8bc3a706ca23fc6338cd4aa2b1bdc26355138cb20384992404d809a4a5aa88c14d01a606fa9c6c5750af24e340b3848b003a0fb2a87c3e9285e54362e887baaa17347c2f853afa75e2dc2a28c5b12321512688c94491de14366a2890d8a29b123c24d914caa1308441554df78bc637dca3c5301a6020d0aa83c5752321541624e8fc4aa07118c15e550180ce0faaa7fc385169953f69f093e8a8f31f14a3c54e78cbe4c34a73829a8967195c3e285e30cfe236c4708899111212ca2c9c5af0b26193aa7dc6ad090953e62c085f0a2e72b048b98b1a9347268c89053f78b0a4fdaa7bcabd162e0e3c5b854f58aea15fc32748858cae2212a79c1e1037553c63268788a9df1834327547b8f8a51ea8e3c16d1a52470c8dd91c6a9db0d9c25f54eb8dae1e22a74c5ef0bda473aa73c889107523064608d9aa9cb17242fa54e18b5215fc30692090be533ae3e48ceaa9b3127424b8f5aa8271714a0954cb94d62d2c1c58b7aa98f1f243e18b9ea98314442818a6ea96f2f445ec850d153552c62f3867aa957169ca5854a9836a52a2a44c61f291151163e39444a8b307eca2c54398f8a50e2936c6fd24d94b6e32f92da8fbf1d3c3ef52838e064a0a8ddc5d5237536463ab8d9087ab0eb41ea533187464cc298cc5332631527e3d487a10b8a5204a4f87829e833d247a183f31e8119963388665056d527e36d949e8fdf1fbc972549d88a2328aa40c68329394b9e9739204a8eb0a1c7f243bfa3e60efa949c1fd25253f9e2e285ad0be93cde79b828705023f9a79bcf3704f63c52853d03d214e3daa787c28904fe0a1478754718b8a19ca9a2cb8114da141c5bf52d7a4ae14ac8ce52cd878e49fe28b907b91522172406c1171019417e786827d1f9d26864d094c69347453424b8fcc934309dc1418f3692132424a558f7c921312542508f74901b1a2c11847b5a5ae51d2118c463046118263e4860925990aa6a6094b7048e08e483d4231a0be044c3d487a128e220343c1878727f21b5c49382a90866398c2e782311d9a1ed448489a31342179487547b58f521e843c186d3101a0ab4a57944b00d21ed2154c7a90f42417ca3887830dae249c40693f90f0e044c3d783650526084c30a82ad0866535c76682a92902009c93f932704e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6439d4c6d85a60d9a05dc6ed017530ae0cb943e98071f2c267873c97cf029420e4be18c1618343dd4bdd8b5e1ab43724b319f8a3ddc17d8f8e9623192c31d859095ef0c641b34aef8f961cf252cc6d90b6929462bb93d2949f06443ae4a47a02640a424b8f76938f1ab424549af8f5e1e8439e48f1a23e52ac80c8595202d23ae36786d50b211c2e818870b206923667049152908b28b41c28a1c90830e445ac482d8dee1c0c1b148039f8612848ab47d79eb212547b243f18ba21bdc1f847638dee1312365cbe1063519e602083c28b83096c1554567a5ca22d4438938089c3179c3e492b2884f07fc9a643d58ee2236433c4325864a0e7603d807d135d0c964e3807714050b3e3818a46859b113c807428f8d62122a111c5810af217c210fc6990bf1082e2d986e483a70c2c1798f9082e309fc317918b243d047ea2e84be823b1f2c343957c81d315dc2c386e4812b025422281db03c6047c65680e9023a068c0d38c6d0882381208ec11d02e24f3c00783a9043a293a0b8c11f195a0c2c678414794aa516c531411f99e20e9408e83a726b235a404a8445023e051c702843f0882109c7088c6d1bb2168401d820a828f0254222811f0b660e9408e83a726b235a417987ad0f4a076c0f185010abe05c437281470d5a1dbc6f784fb1c22110c2148c6d037a37640d484db14b105c61d2811d074e4d646b482f30f5a1e943c3864d02e22aa20a3c5010dca2cbc59986ad0a0613ec598411f9c2e0e9408e83a726b235a41798095088a003c3d687a50752047c702843f1c221e0c2b3411f8a021db43c28b11043a2bba08ec00f03d207b40ed81e3023a35a408f8cad0626074c678411f99e204746b4940d1bde051c7028493034e047c175800f03d207b40ed81e3007e052440288eb2aea385c5ee81d3846e36020a3c0950866111208eccf103a6087c08e8095088a10fc2208292823b051c70281db043e35341b583a503c60ea465681bb034e04720a3c21f1a9a0dac00781e903da076c0f182230632051c6c042239c0a1e9410f8d4d06d61eb41d28e170f0a1db45ac421f83a6087c01d828b18d9087e1d483a51a4a37641118e110c02087a111c28d03a5087e0e9827505d616846c982191c0a208c40f87f323e2087c8cd8e16843f168404a8445088231b404988f1041632b20e9c2eb012a11141d283a902e2074c6a693f31a4a4f647088dd918da00ec6c984331c09074e0b8800f074a0e9c1d4836b105905c614282771c224fcc6a6411d908a294204ac1d319e202546b480430b4e0474708817104460b3417982830432207441f91a501220dac12c8801243e15b46f78dd905a21ab4275811b091505c60b88cf1012a35a408e8e1103a616bc02185a70776003c0f481ed03b6078c1d48c6d043e0a3c6a6836b04ee200411b8def1b021ab418c86e482e333c404a8d6905e6074c02185a7023a38441dd800f03d207b40ed81e307521d7c3bf822318da087c14781711a9a20841b5827710a2200411b83991bde36040cf812906324582111ce0519e202546b482f303a6010c2d387ad03c60a0c10c952b1aaa208c6f78cad0fe64f0416284fd1a5635320e9ccf11c2e074c08e8e1104460b369ff8d4c8447169c0218c1f104621841108e05103a469414180951ad20474708836b243e10b46ec4221893637120e9ccf118da047470883a9051e353404a8d69008609dc457836b103a469490f84311bb102561d283a703a6385c04a82eb06224d646564095a81a37bc0e98e17092a2c6ca068def03a6385c34f849507760254021811d1c221e943d9822128060c4c2c0873905064f4493c8d0c844350346f781d31c2e12541dd80950b4e32b408f880283a750346f783bb012a169c1d286bd1b6632b46018497100504761dd83a5074e047470b81d31ad2503404a8db30d5e33c46f78cad05c60a1c24b82eb11c9074e6788221234a20740e98d4d0b3e010c13d8e1c844333c40e98d4d04f6167c02182f30432207c8f8822101560eec10f811d1c2e2bac13d836b0ede200490f8e051bde21046ec422183a635346368cf11b6e0bcc8d2881d2409074e0e9804319e1074e1d483a51a4a376408e8e170b3e074c6158c6d19e2082e04982890c020bcc90292c1103a208c8d487f3081a02e426c838b278220046f741d387520e946928dd9077632b417a81d30156087a0e9c59f18da0a2404981a301721fcc411821919e104766788043023a12546f7940d1ad20bdc35086bd0b3e187c1d5800f04161eb41d287a507521dac14287d90f06207440f883f23e237046ec8d2b1a9a180c1b582cd0ae6088457b4147864a074a08ec59f07560e941d495b51a9a34946ec86012b6e31b401e8d7101262164431885f2352201c46a840d081656cc656830f111a1804007820b17ce0e7408e8d69281a37bc34f811f08f6529427083d50ae61b2c0a386eb25ea1d8c2e08d20823b20fc10586a1023a15cc3eb8223059d56ce4128cf1074a0e9c90282eb05f656caadbd3d904ea557467855b599e20e941d3827b11ca0bac18882fb195a56ce9ac8d68a61f151498755b18d660ba2ad7c2a3233d307e2d28c1eaa6308040dd41c58b4e3712083c0472a61040608081c5020d0e861d0815d102956b60ef837aa547038c9518be485af1bf41a0834305ae0d9a274c54f267e13a2ad5c5750b02) (ReplayFast.packedGroup 6 0x25bc01389290a9a060c45888830fca4c74226815b079e5182013c0ab123600644ce80211296009c2c480d704de24e49918db704a2257200cc08300321dac0434019876e264400c89290a0214147ff40878106187c1db89910f8600844a58231076e26443e18189123607fc2a788b70ff600844a580e1010d06264be80830c3e0edc4c887c30a72006449486090042252c1d183b3076a0ee40c48465132a19642558529131211744b789770a96487445a88b11186225444186e9256a4b3c4c084c91246056c0ef81fd0fca37ac2718135094508c66ec80ab03121e6c48d4189803203344944083803206241188083132906262c68231132a0edc4c887c30a72006449486090042252c1d183b507721404294898912fa205c7c8877113321af43628953105622d4458880b113a22fc0c48981162a2564376892283131f4401086f1031225644ae835b05a634aa415c501076e26443e18231132a153c0ff84651235205e28083b713221f0c481882b0a951e6e07086eb83fe45f42a742318dd600844a58659003208c449446eb876e2644a6983b7132200644948e0913121414010894b0b07196495443b78042252c1db84ab08c2248c4ca87c10b06187c231891b276223843fe92f112dd160e00c892908c226543e0852f076e00844a58dd908c602ac06b891b127218948ff43b7924607ec2c1401980320da4a084019803207d449140198c120ee41db895d25b226240c1801913321efc375802112960e8c2c6853b0f3612ac40a8817130223244be4817876a0ee458a895902ba248a304c3b707721d14489458d8042252c32c865f132a116c4bb44ab8042252c07080ed123600ae22e897680330edc1dc801925b2504200cc97d0956264428981f9033e1d7c01583b300320ed41dc89890a6a15ec4c08b1512b2248c0a8815d02763ec47d5896f07ea4ea22bdc51303f21f0c6d6933f0a9d12ae23089951c3a26044be85150af62624255858388c6246a2bdc19f12fa38744c0802b00320ed422c852112ee248c0a8896f02760f3c7d844ab830614ec0fb80211296038432c87c107460ed41db83b91b5a11ac46488a1113e205c41c8887071612ac9078be5224a0e4c48544b19c222622010c4b108c625f44c88021125214440fc858d12ee12c423289950cae1f242a8896f116e23744ca85e70cfd0ac62678be90991008625882ad09620ac42588939004226744ca86250b1a25dc32b857b0b12193c8c582318a0214bc3048990804312c41da83b900422c544c0858d12ee0ac48cb89950cae187c23189910f9219f44b788e10bce0f3c44492951be50086258893901e600842bd80270b120ecc2c183b5056208cc667923504e2045c155896f0bea08c4503821712a5333e4ca89390af616241d98583077226743278625022e41fc7438ccf0e6643bca46897ca32f0ecc1db80cd0a66111a8c5c0cd1bb1455e3e280e30cae17949465129866e08ca798d4b9048e3cc288fd07f0ede0aa271bce371c6540661db83b91821381632b94729b1b01dc71846ed99d225ba375c3b507721bb43758959162a26020b1d08d0dee25644c081631b1912c670284b1055e24e2258ce0508c226441db83b30962246c2c689772032111c0558027003209d406c8e09131225f428181ff0a9a22dc3fd9338a03319143208939133a0e4c041c08312dd3ffe7048988896310e42584f918a5226244be86c3253912c62c6897712363814230899103fe038c25885330a5226744c4939d116e1fec043c08702093e3e14493388963381415784b09eb314042a644b19252246c7028027003224e406c80af12de24e448d8021076600641da8699010a4934503807b29220a7471a446da8f626620b0c16108da12c270ec6f709964e22702c58d12ee265432b891b01c638144ce87c11f1e4c944b74e05876e0ee470e8e051311387692a891b010e26542c6897701c638744c88f59259e222c3ff81051f1f07ec4914f59932a15ec2c183b90a5a25bc2fa85e71de6136c7724e1d9c2226240ff81050ff622dc94c850312f938461db83b91c0b1d3c29384f68b1b19c42c6491392ba1d0c96c89888b1b0ed41db80fb08ad07a60ef81d70375021e48d80771245020e230897d0106244c0f48021076600641da84cf010e50d20f4ce1112260ed41dc8b151c3a1f4437b93890992077c0eb81e922da06ec702872722de3e3c70489a90b1a162434587bb0eba0ddc45182a89c0b00841d983b5077238147ac913507ea48f490c4e059f1e1a647024f8f804247727acc021076a0ee424a912907ea4fc47714e1d922616342bd83b307721b7426b8e17a286444c24a91509c231a4c708478b9c2e1e2c81c4e1188ca244c3c486991c21385e13b82852149384601083b30b0600641da83b9010a50d426b872b1cc608cc48ecb15099d244e4c88e090a062622041c97d005600640a88465123a00841d980191226020c03c8e111c2e3b1424b8e5a9c2f124c2478e529c230ecc1dc8e571dc612747604e0983224d52702c3b3076a446c7628def87ee43fa6ecc3b3076e111a6dbd33925c2341a6b4d2410ea20c5c3c24d5581f6465a6a6c30d1ff534ae37c833d250e4f9a690c6b5090934361ad8aae99e31d3c24541d399e20c340e94cf199e23df417b8f6e99e30bd41878ffe8efb1eec278828e8eef1df43bb87ba995b)) (q (ReplayFast.packedGroup 6 0xada2b2c0b5003e0a5415a85650579177608982928acb38246af446d832214a4ac8442f803e0a542808505130a064470493ad05790f5600f8295056d0e86230801f052a540a0d5c01f052a084c0bec293019e0af205ac0b5133505c6303817081cb118c23082bc816b08541098377031e249400f8215042617744ab821d06f21d044ac836904220e4449b89850a1a03940be8293035610b41d08fcf1fae3c3490f8831087e1fcc7ea803d01690e861c8821107aa0e848d2881d15ea10fc79543d5926e0e4400f803b0c8a02d44c987f30cb21f044118dbb183e0f521d0c21104263c9c90f8f2c816b007c14a82110426191415e80ff23a202d404990468357084c49b829312b226142868391003e17744ab821d06d208448258fdb1e5e024401d81ab103a208c8d287f308da48ac466865d114220e448280b4835708447ed8af5086a419a0bec93705220da410882131fbe413c83e842f20de487c8d2881d08822bd483540e592b2261428689370722177410989570c3e0a4c0be88c301c905f64ac83690b1e0854014821104263f3c821904b0b42110482280431002122c82440e5926e084c30f82930422039421d8fda81cb180c49b82130c3e0a4c0558369042a08442d080e520aa11048288af5103a469490f842f20a503964ac89850a760854109837702fa0de43a08369003e252427388a5102606ac2b280e5074224824a4c6a718c62002461c0cf12a5177610a821104260de41bb87a72641083623082b8803f083400f898c841b252410680f3055a4514774893712b63ca41c0880d129d0e7e11e8fd8841b252477485dd0a72384448b897312b607fc071839f1186264c3e495190cae22c445b92ef11061fec46e8f8f0419230e4a48ee912b60ea410a80250422084c3338693055e0aac34c89371e5207840ec81ef0702253c36b831f0f124d1caa586a48bbb25247088211042625ac48b8973132e07fc3e38427116e1fec46e8979055e24dc46185dd267125e6955899292d715f42c285f29263179433f46a58422084c352492d859e1342352cea12976177613e904c841b041410a82110426195c5f29391259e4b1c33f83ad0bb216542ee8241209a3f4410686a30d4a22fa495c51112f1244649589ad122224c2495c96b125a140c495496b8a0e14444d349118a1626aa00fc4631292118400f891712d62484708891101c625ca488c1fb00f614bc08287f70ffa220c47089731326195c95a932528f225fc3de899709964e6a1bfc461057d007e4a484611c2224443e989491c22118400f8911057e15f42c285f506fe10e421d94b286ff157c0ec837f1eb245143d789af06ba52546af4911842a08447c882cf1d9d007e00f89109f2325ac4cb899312e612cc4bf4911842a08447678085859e134a00fc57d0b0a17d400b801f010a46442c78029099655c491f896b0422398c488872b295a25e27acc2150422084c0eb81d92601244603d807d12213b3e2be85850bea005c00f808504220d94731437f842a084c0ea81d91d9e0dfa794c93713360e244ad4ee9842a084c1bb837903c23b3e3d491449d5f005c2be91909d43084471acf311c6a38ca70ecf291e2608e471c4e1b83ce0aaa708c0fb0ce245120bbc13900ee05da704c0d70c8a52ca6f9c64d0525376606b82928be71a642f949598336256244bc66b0555047600c811c889b0f3c4418897089a1e5c70d4d75896a314a23ac37b06ee186423a4d2b853a0ada667ca170c4a286261fc7170e461eea4ced3f1021e474c02f805d2389266624e849721c926563d787a10e69264637a85d6804f418c013916a93130764a7949819d423aac3538ee892fb00dc65a49778a1614542888bd492df0e2c592495d83f207dc4f04959842a084c3ad837e92a707dc48b494b8992133a49cc7c9275524a63fd933c92470fdc861491b9d5e0fcc75c491387ea0fe486a490388ae119a474ce8d099e1cea464c7cb28dd230e07192e2913f1a647314887a92230fa41ac7a90f0920ae1fc9096902f080406692308fcb118c26747d78df20d023cdc75120e51dc63d387848de3155422346eda98a417a304cec51d9e0fcc779458d86a60d64591458983fe497a271c2d3063512c606b81be895723a445944a38fa6157a168c6a705a111b604982790c0e09621dcc1e50f750ede3eb8f4e876b1a4c15f43b38df20cf2168c12106d60b448c1921e8533063c1bb426f8a7a14ec23f4231a216124c7d4418985a60cf419d87a72b59058ea6a824704823f6205dd0650472404a043c5051ae9020e3d3879d0e7100ae3e5946c804f3f1424b914680431e9c3c140198032267425880211296021c4bb80ed0cbe020c4c8802b125207e44b78539004e0e8c1da83b90306141c2a688b111064b6c3f283cf02b6260423284c9132a1bdc236408788ba009a015c027005600644ce8027010e48d44ae40878042252c076865f003226740418991004e11948cb89950c3e19343e4893904a220d414c408388c6009e01082bd0042252c48d80e1003226741d183b507721f342c680270a0214cc293852d125226244c881f7030614ec22d897712de3d6445888830fca11340ad83cf1302151458a84c912b21e9c3d7816301762662013c97d00322674320858d0042252c48d80e107460ed41dc90191bb211844c4899108b614ec0ff850312ee) (q (ReplayFast.packedGroup 6 0xa046d04c1f85fe0c0c68543b1868a45bc1d882ed19a5307613d8aea9803300418582ff1931300666c8301190d2c461a98a1e9493309c1fa8daa860b33d41828cb09483354c20e4a3f853a0a2c15c49c180764f424dec5410a8a2b6a2a3c5450a8e563a239c69f0d4211cc67746cd8d9a15b48cd44739a66334a218c9c1137a14144df43dd8b3201041e342c98a8615041ee82c9268910a6008955687bb1eac23987a30a021e1c1ee8cb70852300423983dd196e10a432685af059214043d587a303ca12746558df1086229046b4837b22c224d451f8c6a948315042a194c1167510c623983dd196e10a424e8cab0c9a33bc31b82c90f5615040f285430046049c1bd82711676352c281851104ee2922214c4350926123c21484730c9a0b242a18d9f09b6337c218843d18bd10c614181a9149110a6239864d07ba0b243d581e51a9210c4214837d1a86327c62f8db304fa06a45208d6087bb1e8c3d5850108e60f743c0447385922c442398d4e962315042a189771622140c2848a9c9623150c2a089771532143c54a43dd9622311460e8cc1183e127c1ee4c1f9986127460f4c458922123c60fc4351b793076701849b180310d46d24b11859214043d587a308e61e146a74473859215042a1847318ee2a3a239c5410a8611ca1eeccc30922126c65583dd193d2b8e393924e95b71ccc2684a3f8e4e00324f6c73306cd269e56f850515b5266e287850315c50b264cd82c90a86269c4d5c50f0a062e524d3c99b0592269c2828b86934f150c5bf42c993360b244d389ed0a1226aa164c99b0a0207740f281bb198206f406b854113da109421e82c90ede2ba41428cee93db15042a18b90935715045c049a78a8215142a18bcf17aa11ac5e549a193da143c4fa499b8a0207740f281bd0f561e8c67b49978a5e4e8a4c9c6710a8e0ea48bb458b98ce162a348c7c325d918fe62d89fa881f1a4420746358c6a18fc2c8498d8c9a53aa4c2c543101a1b5c3e5874f0f021eec4bfc6370c8e23324bcc045010125ce36c86d10b2125ae8dd8d2892cf049c18b815492cb31cc17449638dee1ce24b0c7c90cfd257e29481912a61256e2d586e492b316a4327495780d6325a4aac19b0eb64f224a9c45d08b60afa4a7d24b0b9623024a4c1ff24d1251e91782af1a4916162c285cb0b9201bc01649458e9e1e0a08fc11f201e4a0a4a1c7af0f421cda4a0c5910fce17c249fc1fb00f224ee952947891d7172c2fa45cd8b9a543200cc01911d524de00c8b1092670064a2a41078032041a495c0192b05249600c958c92430064acf44198032106248bc0192aed244600c956e832b00640ca40c78032031a482c019265d23ee00c94e891cf006494248cd8032546a461c01925b9213600c90928bdf00642f7484780324cca334c0190cd120f600c8c0081df0064077483980324e4a3f4c0190fd120c600c922c817f006405f466180321982409c01911f51d2600c920a838300640e046ed8032473a374c01923651a9600c91788cfb00648bd402d803200b22c8c0190b2100a6014801702a919767cf823b1ee1190e78682811f9d17ee8268e7b1cc9162e0078cfd047e33521dcc1e3077113860fe84e08acb16aca0941ab835639f226fc6b521cd11063a79370885f00ec60f42218b460882215c5a7224d0e8609388468657006414a801f25010c9e0fe8a3e856b07d49d442b38a7a2132128c6ad188906ae121905c8303062ca2340b586ae0caa012c2b5074206ac10a8213016a49d44998181056614cc9d6819112861d2423189450f9214e4066916d003e19641d1858f005215f4012858b0b0a117449f93f7083a24ec07682510c3e19f42fd88e10dd2222495a918f128109460c080b50a6615f400b9191088d06ae193801f04a20acc0c082110426033478786ed0356108c21a89a108560a0c08b82391c6d10ae0c080b50a664eb40c8819f0ebe163c10a802904263f8c7f58ff1183a122c7f64327803e0e8432c82b30302085410980b524ea0e8c10880cd08c614cc9d68f0f0dda259c0c8845d0a721f244b2896112be19f407688e111ae22248ef930d256a341c4b1827704fa0b3c7888f1f12aa137c19385fa87430acc08982b5056615f42c2811708ca251c2fa86a4856b060415980cb016a084c6f942b38566007c14a82b51c12060215bc7cf26050ace00f8295057906061d08925042602d42b2898d0302264c00f864d052602ac06789171256239a0c0c565042602d432182930cea060413a842f042a49d43af801f04222634492895b06d60e0c10e90571fa218b446588d32352209457a90510856110482990550a0e20f20c0c565042a084c05a9275003e0e8c108898d056e1f3432182b312ae24944ad81810526245c167838301c225fc4a7865d10260d6c490899702be35b2409c21500524e3c18d42b7856e15920c0c95b0302249232ec0b50a021e1c3a789108acb159449b458383f215422b2c42f042a084c05a9275003e09444ad442f885e263415b80b5003e084c1598643122e0a4c0558db708b625ca15bc2b7016910be2178936856f193415b442f842a084c05a927512b60e1c49241ab8426538c7fa40b5933602d413a821504260e4c7948299124902d64cd8565016a357c49b83a1056606ac30f898d085e197400f8583132519764c681fd12410ade00f82950356) (ReplayFast.packedGroup 6 0xfba7abcc7704593d5698584849e731bf42a34e3d9e7238f41fc8f549ea31be41ad88c89e9f1f2c4de4f4d929e08ca79ccf4d1ea20fdc71d4f37893a317a797cc5f09424472796c60d16631d542c842fda61e1bfc2c842f996620be417e90349e57135c74684ce9e530fe41fb90fb2206124487f49f18a122e424d0c9a10a0614144f84f2783fa26ca788c01912853c363588ee9825a48fa768ced1093a127c8674ed1a19212848794ecf89363e72750c4a1093e444a74bc5cd07d9395672a8fad1cba0fd47d94e559d2e0fe41f98e549d2f394c1fb8fa48e033ec47d583f51cb51bf638086fd0b213a3e9498fc69007200c88b4e7d8e321c942a34e7ba00240241f990029cdb39c481883f920253996011816e9c6f404c7bb849d205d1b9e35986e69c2b1c7c39885469c230e4c5164e0b804a1bb46cd4e09901a4f6a6cfcbe10c9e20346cf4e03814203f26f9ca73070e2d526f8d1371c163b241f98ed0905739b46f8882b1d1d37c61f983f51d2d378646687369b933d84a048f4e9b7b533c7a44db78bae1bb26d5cd9b0f4e232223ac7511b35027604e847504d5369637c87369b43174c8944d9f9ada193a19cc21b001e1acc19c8be10b21366e36b8d978f961e0a6c0c7a70f3a1cda6b9c229005935a66b48a688fd32e1c1c98a6c8f7302749a8809d0f7206c403487e89adb23343a44d6b8ef22b8a6b4c39316e1358625e83ea9abf253c11a4d5d989e1cec2d788cc9aa7049c0164d4f822204240f84d4b9a7e0b8c0b28d329a931bb43c04d438cfa132269ec80d0e9134ee48b84f6900b00e440287f31bc134ce3eb83410b8e17c268fc03b17f903ae14380ea9a170dbc1494cf78d660b9243bcb0316ea21dc59f4cc1998233dc7ab8279213133de13d82871e7133d634493f88c2f185c20e44f589ea0ee2677c147287a144c5924ceb922e13f21bac37504e5337e04980ea991f476c95f8c8e99b30a14669c2831ec533260ca841701510be6598831105f242fa661c41709f1330678b902105023fa265bcff11e3e0a0481c4cb1832600b2655cc7328a5327e0fe807d0acd32662d494e4992f1f3c296855e990f20c4640c32b055531de034806503e131c6156822c98d74a0c2444c6780460552631c1ad03e1317e62f8c631f7a126c7d34c63891e12447d74c5f9f723f2a62dc0a303e11c3e2f283590e1d312607186572649310e2d4881329dd30fe2d7825301d21aa4355840f0c9d255e36e89570d521aac4604957a9f21b72006c00d12ad0206006808092f300344bc45cd801a17324a0c00d1281103e006840e933b00344ce411d801a047261ec00d187d309e006952497c300345f0477d801a1df2147c00d051d1dde00687768c6300343184c23801a56c260fc00d2b2530560068f3698030034a3e4bfb801a548a5f8c00d18852fbe006950a8137003404d46b1801a1ac2571c00d2a3d2b6e006950e94930034a7049bd801a42324d4c00d1a3d2306006921a8e7f003439f486d801a2fc2359c00d0d6520ce006937a8fd300343f4412d801a04b23f3c00d268d1eee00692288f7300348e247b1801a1f9a3d5c00d24111d2600687488f4700348de4759801a1d623b0c00d23711ba600686e88e1300348d645f3801a46ba2a3c00d0f7507c600681f0891b0034358848c8a8b00340d691b68a8300344ab83ec88e7003410887730ef218dc925859087631f4c2659558859300ec01c8f7084ab22ac28b400da54200320f7c21d106507769e28dba838b068c14180b081d7481401d93c481cf16042bc85f4801b00340758c26801b00341218708801b07bc92781c503ba07bc0738cdf137a1514624800d026a0954395854081cf15140e28c4917f607bc0ee80e705921c14399872b1b36003468583f908e612847c442c9a49e07ba0e2c1c503de07744de85f2838b0b244d481c50a8d0956164843f135107161d8854517de039c12a81c510c620941418af4876315145f781ef03ba26f400642558942125c61e8cb7184507be0f78c2719ea00d407382c9135209542d3843b08720f0c63892e71c2909561648255135107be61382c9135207bc6cd83f904ab10cc6d541ef876209520f5c29d0525079632b8cea83bb07740f581ef03ca03ac6c045f3848e366a2dcc64d057d151e2198c148a8b0b2421d89a88a8749941a1454183ba07940db82c913521eac3d185410a861d8212ac54704a90b062c086e284ab29246e440e791820b042d58255137a1ca40738d191ad50b0607382eb0a8a342c6b9830b1986049c69e8c3d0a8a342c2dc830b1986039c6b9825505d61eac0f28239058234ea2dcc30b01ce35cc661812705d60b244d4800d27ba32022a2c0e705d60b244d4830d061e334c64381270a8a00349ee8c488a8b0c3412a85410a8a2b6c67a42c1865e48e4436935884ab09541608d97061a33621afc02304e10b064608c010b5609540738d5d03de07ac0ee81e5126a1c9c6c040e784aa0bac17b82f505e6342c66c80e70b561ca4160927319910b0616087b103d6086c1a1872906bd039e16489a901ce00342dc8c4887630b2421989a8860b16ac9a085810be509564608c1f04aa2b8c1824255983e16ac1a9834505d60b244d487b90f5607ac3d181e50f620ec49de833f06821abc0938db304aa24d44a7859127ba0df43938c7104c638541448a00988b)))) (q (q (ReplayFast.packedGroup 6 0x20602381b3035e02025ebcbd71b6d3cfe7878f3ea20b4d643a450b58eba39f27fccff9061a0bcc85a4ff9a0360bdc7fc508fa15e442c88282d1211d1fa63f48ac0a7533c0c10c539d8ef21dcc79c4c8983be32229cbc7b30f4a1cd27c8c7af1f21482617393ed17e13cde09592089be737cc56346638cc6175a797c70902a9317e7978c5f093e3cda9c9c7d30f9e1b829c8c7d32b414e261b3835d0fa64e0637c8734a6f71ecc3d28736a6e3184c223464f8b5e2f843b9864ea6b3089c4c853558eea1d3c30b8446a6a71ae458a534d89ea46da9a3d2bf23b541be097812b20de0b8a2f4cb230bd2179459451f9a3ea47e49c8534586a62802928c353068e286a8d5c7cb0e6d32468d58c9124a14cfe37293ed15c5184e30b861313794cce100928a96232c4458b532f9e9e0d72990c77525293d364de8f4ca61b0e4c59253038c32185473e52f5937a0d72977c35314452fee1d386f917c11e463c88bfaa5db29ac9868a529e07010c78152e78bd2179c5ce4c91a356324424e915aa5c71f2c6f052e1919a00aa96ec7cb0f093ce61d38f38a5b73d7c0d18fbe8eef20343bb436f86de505c17452c7a3c62e72960c57f0aee17d295ac2232b014ace55b834d14014aae88a8fc109424552952c5110a1e2a0a77fc03d1dfd3c0e01d803f1e054a7640685d70e914a660c7911ca52b1e9c3ce8734a5274a4c692480583462012949d5871a894a362479146a50b2cf41a68a22a5033f7424d9034a2fb1f2c8be527d8cb251fa934c5790c9d49568898fdd205d2a7e2f385e9153d4946890849f2235463e90a894e9fbf00549284e09861a3f72644c1d7036d01562a480548f7332243dc44738c8e11ca0e2c30b038933c63a58cf099873f7c8c74c4588ca382260ec5a118391d5601e8c4485b71d5416d47bf8f8a1efa462c6af118906660cc8cc28c6b009431a50a78d6e429a927c0250b21253e10d894ea38f045c0b143278f8e0c9a524c703238d182e3058a48908f08544234839a77a20e2926c4bf044e4e12925c30b061a3e8a916d1132232127c7d4461d804a1872914d22917353ff618682f71ff944461a98a2c9fa30cfc9de86a486773f44108833a9e6f124c79b9110a457289c1ac8b98a4532c7c1c88a70a4472e1c1c88a6c8d731ae494791daa43f0cec1a082150df9230e9de88c2a4370d5c5c24629a3e618a2869d0c921a60fd475b520b8d621312904c12f03e147fe03e8eb485b70b6c1bc51d3804a03ba8e8c3710635473e5388b1f07062d4a8e2c2d906ed25be4b78b129083516c42051bd8cfa13128dcd14f205e091c775461d8cc218727f1c8fb1fc54476051827285672d9c57c8b3916c61f0c32f82b29e5f4474797927d18bd46de096828e89571f0c255854ea3671bdc57751afa6a62b228d6c6af27cd0bf617e8546a32f37b4554518fa72e2b2a8c5c7cd0f0d460e503830b1ca945f64668fa70ee6151a8bdcb3105d145e6356831ea2ef1dac86c4f8f83223e3a05ec16b017945ae1c58ab8a28b052c0a6802c82c7058ca6d4f8f83c60ee40c78f8e99ab02440754c0b801e302c11e823717ed0efe2cf83bf0c55302e0078c0b0472335289bd2011d5944a680290eb048e3ad20eec03b03b9449ea8484cea24b488c10c5117848608dc74050ff843608bc4a7c00f129d43c665f90f0950f46ec2e48a8707dd43ee16791bb162943c68dd939f07d1439e03e8a0092d725ac16750d78a122b8282fd05f143d06560ca84f8a1ab3f7c52a504d870e2952798d4bb209a09f479850c3863e122401350a786e604bc17450a386fa064c67b83789e77428c79d82771e39428e13e82831fdd42667a2827d210d425e73281f094f7144c53d50079d6e43c41239006810f2df45c08a23170e021c5bf48c78b32231c2f541518e120542849c21d1b09423657186dc97f72feca9385909dff010477f50738b1a41cc1aa8a2aa0e741cc591508b8dfe175a839c359141d41be1d281f0a0d7009400c87829533140c54c4c6d868231b41a1506785d61b82812c6a506c93fd68128e6e9e7f3cfc13e82831fe9336666c8f1c9dcf15d42c086dc9d933b2477e84951dcd419613b90a2a0c70d6453a505f86b22dba82ec27721153fb67f68a63071229da321d019110e090c11e86431d0d415e30c8546a0ab3bbc121903299a7334c81950539c7239a41438ebaa0a30a0c7a5504b8fa21cd43d9904aa09f3c3c8534ff38492090c8538f2105023fca6b0c00d1ac207c2746cd811d1a2b6a825c7d10e6a556c3d38adaa093403c1f48cbf273d411e167900f1a51411680782cea08740c41248e70a033537480c828128e94066789827b1e69402683f828505123cc47194fff86e20c727f8c16d0e060b4c1a14fed87260e1c5ac4fe980de24127f1c7cd0f053f7e1c6838f14ed3f5e35b831c9fab1bdc0b74fd18dfa0cfa7e7c04f28a11836306875c8c3b18742c84fcb814609c27dec5a904693ee63e287108f7f1f1c3df8bd89f67168c2d3948920812a5e24d8f9280ab01542898505152d3ec63d787a10e713ebe2e4952696630e942a387598eb22cc27c8c7a71f213eae8668ebb07ea435a7d3c8cd0e693e962899456846b2f8432740c7a50e1cdc37c8234817b02f40634f918c3a1bf27c7cbe10eb929462d78a510c9d3e2632386370df9399600d8e649ec71ac491f4f59801a) (q (ReplayFast.packedGroup 6 0x30ce3018c32842f135c10b5475a3e60f0aa37c9a113dd51762eb8b309f1b0bdc1878f8ca8af1e9c2eb52e1806e010c7345051a5c24142a23d0cb1d5a091c8005415855e46ea9fac0d10182230a905c3b3139d24467d785911222482a360c5a10d820862188cebd062239429f3ca2306b22e129b7c6b109090bc6a0683590c7d0bbe177830705e2399a177ceab05de39e2314c31d27ea0c821e2c59f0c520f1230ec025074a2cc43d3861d0d660de231fc63f14594d4600e9350a3ff16cc25651e985063922894c6190eb9428610b8463214141de8079076a1430dfc10b4355842646bc4b98354a13308946be4f598f4e1bcc30e4cd58b923d6213ec27d1c71282e81a902f092240a2134c269055509f67a482471e25085ea1a827d042e1a3c84c427d8d3209f4504c5ad140b17d42e5905a84fb282c22e8a0b02261a6413e85d9042e281407f82eb20b6282480c8eef1c8639c466a8e9294171a6415f4a0980fa2af2502ca09141628143e486570cfe48744704a3fa69a07c21cfc9a90b2109f61cf93e7042e28fc850873b195a1b5c546843d04f9428610b93e7147e42662d491fe9d031bf41a0439f9d0240641cf91e904fb505484c82491ec209f48505077a5060fa465f85d1068141969b78f3a9d0347a4740439f887a0e7a740d497288e41dc740439fa3d24194894839f2067454c777824720650e7ea2e8285073d47a69f385f8947f334c08993e723d228fc4db54138ce2504a51fca3f0bd9511e11f823d1dd941de124823d20ed50d68949043a0860914a2b53e78d264f9c832d019136f26dc1429064936f26dc819501d9ce20fdc80e541381f60aaa9f3c69902c54f8622d83e8a0b717b482d5019853a35f23dac7b52031377614e8ddca6a3006c0ce8c76867b1bf419e4fdba7ce48e2741cfdb1ce608dc7414fdb848608f47ed51ff804a47fa970c27f050a3f92928c5990b3e43d28ffc5f925824b844ac51d7a57e514a8d7c6150c321e8a82ed461271e466409281231a9e4d42828d05d20153a1e74390512015455e0f082aaa22f044c51f511184fa3f9282acf3705d13f6615f8fd91af9401677c824320793fce03b81fb22ad3f6608582aa9d0f0a149f04b0f9d7628ce123900a9437044c79f4a178b5a23ac74345f3821217ca50ad26904a5284615582b893ff0a84a1049cfa4a2283c1a68b0e936f09fc7f745eda22e17b24d8cf7f047239424adcebd1147418480647b59fe6221a2c6cc7725a50f468ba91d72a290d56390871512b50c1628689f2842f085c1aa8217060a27fc555934523fd0c1610b830508ca0c9475a89b706a61ed45014305842e4d1404f947d2251085e10b9073286a085e2c6873b1f62020c1e88217060a26c44e78a150d3217642808a1711464a9c121823d199e3f647a7843322ea3a624e7c07d0d32228e73891170b964b042fa85a920aa0a1c13d8e4311463a4a4d8c58d1f62020c10b8353068e286c7a7838f222116361e887b5042d0f46588821787a2401404f8eb520b644a410b85cb136211942fa43d1a00a027c75a905b2252085c2e58a110bea01dc23289ce860b504c1828355a35e50d2182d41320e60d54182947486ab504c1e8858d14660d5450843d1a82650d2182d413060a0f42a09d4472252504ca379447225151bea23946f07a1504ea23948908ca504aa44c3d10b56511ca3ec5f50b96416aa3ac09f1d6a401487583f9218e12b41418f44a8df1c5439085ab012a401467a87a3050a43b4347864e92b71d24571895aa8c30ea46be544787a22c443dad44728c21ed41928e71048a1a6477647b5a88e1f44a378e63135e48944a789bd22ea08bc766829d0d2616cc25687b4a8df511c012946f0d5623ec4ad546f8e2a302c460546188ca511ea30911704860914a238eeca8c339c4124823d20623f64a23c5ab11d55106312867aa87f425411691bb045e05aca935435813e44a4939905aa6bb179c75c4e1d8cb251ca4dbcef1060e39c246cceb70ed23aea385c5ad29c917b61cf8e708bd303cc9ae43d18bd217b470e941307a25104a1f43d187a217a62f68e1d0bd2511ca1a45e9936e2c8c2f486990e160a1434988d88bd32c8c2fc85e90e160a1414188d9087a3d824dbc58d042e0d544db8a3300f60c0c73c45ed9c3a5184a0982bf0e761f442f687390de618d48f4546d9cd20a1475d54619c3a511c39d934516220afc3e885ed0e721bcc4e6863500f63bbca2ec2851ce1516e3e882be9c3b119470e907307a250faa2bc2431dd9511e17f83032069387608994471c3a3ad41e8945593fe01f45554e1da88e119439d92c101064b744ac8f3f1a5638741448e86a88f044c9a284650e764b0404192dd12b2334aa20d005050a1a4c876543f8bf217a487554358b1a27faa0bcf3705cd4d169a28aa8a3d347a480254159c8609f47495413864a3ad2993cd2b264d5046a1685e528192a664bb850f1531503653a8b5707162e82a04d44119620dda911d2231635500e5b8839114d1441637c9104a16b1c9457190b4a7ff3ea47db848f1f7d08c692a8a471fba08c2882c83122094fde1508f0ea7bb0a941a152698b0e49a29e9cb6f0bca2db29e8d11511ca40c29e7ca6d282a2e1a9e4cb9f0a0a2e4a9e2cb7116d614145b44cd996a60e145cd4cd399a60a2466c53b1a8b62d32484c909294136de3268641057d) (ReplayFast.packedGroup 6 0xa64058439785ae1ad4148839706263d7c7df81a314d90e5e1468345063e0e5c09a93cf18e626341bc83770f4e077c2628086872f1d7c14682eb052209d41cb46b59ef2067c14682d71c2e2634950829104ea1ad4a778ffd01633bac7af909f222640bc85e80910b4e0dac058807714391ad61488f7905ae385c9508a5d06b63ebc14881bf0252490c24386b508464b427d7d16d2a2a45d40b185a91f5e17d252ed2a11dd640bc8dc82390b5229721cbcf5f213e40bc8a890bd085e0dac4108851072d1e4610d9175001e131c3cf87909ef30a3416b8e17131a4a8430f8f790c9a50b4775902f048e4a9a7bcc28d05ae385c4c6864d28792636639945313192976932907493e327c4288850f0c9a29724f8ca5b0a2a1934599498d86f20ddc35a928e85af193416b492d8bca22e216bc29105ae06fc496821b001e3de44c682ad040246ec26b84cf224e2c524c6c0250c963de44f8829105ae06fc4968c230436003c4c692a1057a089c152893709ae0094398835b1c2a1ac448b89ab24323ff48abca0f00ee27324f8c92d0436003c14882d722da06fc31d864b004a3de437e89f1055a08048dd84d7099e1324893c73106b653a24f8c64b1ef20b5c14881bf125a308c10d800f131a0af411382a509ae00941ad8e15122e2c7c4f88ffc9ef30b5c148892d0436003c1ae83650e6253ac8ba9167057a0a944814cef832213e2611c313199524b614882d722ce45b40df863b0c9626349508025051a24b437e8343062653bc1b389ed0e620aa467782bd18460aac281850f0f5233ec5ca4cef874e0ab4236820129ae449a611c2bd05561ea467d89f0925b0a4416b81bf131a4a84146835d06ca543442a951102961c7c154892d0a06143c611846d1729308e15e8c810f52108c9688b94925b0aa4146864b052224b423689f193e22e6a496d16722da009415e941319021ea441886bb292e01bc61142d7931a4a84146829105ae0ab449684d70436003c398873319de0d6c08c951a99df0d74045832f1922074c58f8c0914aa144471882471ef124b667791572a4624b41b255238e660aa4a00d4012a3f50f4639897729cb2a742848a94a2af455ca864cc9999200b2677c36701161ccc62f82a929de48a4288850f03a6297216bc98d25420af467782d722af0d6c26b42d7857a0a4414692a1131a192c67782d705460a948ba89038846240a16bc02522ae0d6c268816d059e0b5c18982d510620144640515786ca543439982a922ae50f4a00c5110a1e29da8abc02505b60ddc418915699df0ea4012828d06ba0d9c04586f90e621ccc62f94ef03a633bc11382a50d6224da677c3430552077c4878ceea77f4efca725335804a4f3c643c2db05b2321a4c6c98d09ad308e482802d084602a25fdd335279d26365fd898d17f60d6c1a29401184553ae15682012a35500609a93ab94462e04a6394012755308e399873117f60d6c9508025051a0a44028831f037e53ac9df951f055a0a9415182071c2a3cdc8538c2303e231dc0b7867d084630aaa8fd3bf06b60af408c94e4a9d706fc154946fa79e31cc4914bfb86ce1cc41ae8bfb25420a34148864d0c9653ac58d82ad0e661c7c1a295230552547c9d881d503ae07640df8343055604d47fd87a909f651baa91c3a7004a0d1419782a5044e074c7fe8e15026a245ca37551f85524ec40df81bd032204d4a37cb81144651bca6380771bad53ae58d82bd06ba1ccca7582010116074c197951ea9d70af41ae83a70e661cc426794eb059e53bc58a94d72a3f4ec415454d7a4ce48c4a6b94c4a7634ec49148c731f4a2e1a836d01b1d9608e483640bb81763b0aa8dc22f1eae08b4a2585d329ca16047c78011003a5262a87c7a70f5e0bf2a86c3131956317a9a6d1bb045e3d5ca2585d303be07849a684c8aa17022c62f54efa9de514aa7cc1bf24622a42a79c0e724ad53be63991daa9d746ec1978b1503a653a6094808b02aa06f40c89167002252bc8db54e5845e3d5c853894e9fc339e481f82411fc1399e24d848f20590bde73c82f71ccd42fe08b82bc9ff7514c68791da9fdf40a47f7902305a23fea7fecffd20760bcc8604d4da17e0bdc6a650bfa17e0bcc81a47b38f4e1ebc3d982fca0df41bc172547588464a06a0991751aa949ee9409119221712448854cab9956502a8bcc5cd0b2144e6a2991790915440e71982491e413eeea3a862a9f5b090c124903696bb0e1c1c98b5c9347268c93d8fbb092a3eb2769ced32272440c1fb912086bf18641b8835f1845538e9658b90a9c32b145cd839314e153766be868b0555536ea05875b28a5535637687828a8300340f8854101ee00b2a69c5c9069d533e417837703c216127b6cf6d0c59316e0508c5a9c03005470054c5824e2fc2937c6f724dd384670889faa9830d3453054bb8d5e0eca1f8c3eb07e249ba6b4cd691579248e5368b7f0a1a2e1a48dc9231226246aa5cc4b70ef9517e75a945f218d52ce2678e97099152ae6f8882b04f6281aa52cb17143e0d2459c54a1837610ec0db512987c2133a59bca1d069a2cda7acc37122512aee37a8f58948b29141c58abaa92f12d4a174fd79fae18a2a4ad283099d524630186c0a91339642508ef0a8fb0c34867545f87ea4342a01d45f13754f66a018b169d9f3b447c98ecf1f45415e9ec905717bd248e86589231d59))) (q (ReplayFast.packedGroup 6 0x94146827505b21c7c26582db06ba0d0c62983af875e4eba400c24701610b6e04384cb0fa6193416a8291040606f40f1923122ce45b46c481bf25420094146814d120a0b6c22f806f15b648541f442db86b60bac14882d5037e021c6c484cb1936067c950828d04ea45d41d782db16c90ebe71e8a071da620ac42194fd085d0b6e307883f01610b661b38365029a241426982cf044a540a16ac087051a0b6416a82d78b5217e43e9855f040a076415e8cf50bea172c15542d5810e0b649c482d905ae021c950828d05220ebc189805105aa00943e987350de61bd449b42d586ca244419782d50f9e1e1410287a905b50ebe18f808705b20a3421483af0fa64a549cb89950abe08147a681d919910ebe146808705b2192416b8365075e4f3a324c37906ee1e740ea855e875f009414686490f9e1e1410286ed24220af216cc8f710020b5c04382d92446009414686490f9e1e143d387a90f5a1d2c376875117e20ebc2eb801d08be0d9c4e0c4cb07d5117e22f8981a8260af216dcc8105790b66043864d05224a84400831300a20b5c012828d279e0b6c16c8463057a0cac3258423126e4cd46158d7292230c4c5fd836490030b5c400808b03a62c6a400c8f7063e10a417582d7010e4a84146829104ea24444c689ed09961c145b2846308b220041f589811c7a281c4e08ed293db0a34488837906ee077c3d3898d05b600941b28c6d09a613242ea89369223193416b93ce8dfb1ac492142d19dc63a9474a82d11db1150e8a686fc864742c4848910d05a2441a16bc28d0c9a0b5c2a1832329de215e42b8e1686470c4ca8682d321860d6c19192131a51150e2a194ef2a15150e189950d05a60d6c47b941119210b5e326808725420a3414882d70a860d9c3e9855f040a022c0ea82bd121e051c31f8d8d2805150e0458c5f131a27b4648943b0bce4eba191c32328222442191d411229d0b5e18f864d010e009414682d70646215c4c68543282217e4488d15509364452191c0251c2e263419185438fa6157c0eb81db12221bdc2a194f30e6924463e9812924863d8c2c085790bea26522a1c6f709021cd45f0883d0b522442191d4110bf2453a16bc31f08520bac326808725420a3413a82d70646150c2658733193602c422c83eb107e3b4c794849b0df920fe41f86fd048e2156808901a907f3f7473346fda21e12448904543863e10a41b285430dfa0de41bb87a703be0d0c41f84d2900301f403d89b286470b5c18f84290c9a021c950828d18e620041b2885509960c8c92186fd816218fc03e86fc864716041f78463285a1c0c37e8ed30bce0c8a400c08706b6200426982cf107f2c54409c459201d20061ad84d3004a0b3c2408937044e039237eca690a2a2dc2191c49b1d8d0b5e18f808725420b5c191836510aa132c64d860fa4321ad412384fa86470b5c18f842905d619340438025051a09d4191835b0a8623dc27d941106d2502401786b50b360864307881d107e5524858849521751ad681d902b2029183e86088012295150e1d3812924ae121c2c082cf233e0a942ad828e85af0c7c214864d010e4a841468c7305ae0d9442a84cb0a86160492184630e0648622a1c23305510b5e1468c730c9a021c950835b0d6a4864a0882d709f6481c908950289f7456c88d849522910b5e1468c730c7e01f4307802504ea13ec0ef864b05ae1bf42a147038c7e01f403b89d68d6b0a3404380250d6a1d4c49b921101c91ad61ad808709a600941678481126e156c4a742d7a822456c88d8e09206d02c6a618ec109223b2a043c28d05220b5c38186b5102653bc05881bf026a049c4f88a57068a0d748e1808694af472467d49f1852206fc1d08127051a29741b340b1851a1c0c35a80b113e219349d84813851a295c14c829122da1ad438182d706ba0d9c37c834310262cb658d94ff170d204e96e88131619295e35a8703016227c404581d293e32cb452b85130c9a2cba42bc8570936442a42bd28d22311ad616b80b10e060a341ae8367074e27c4a77832f004e022c0938a5d0d6a215c63989aa90af2a4435b8cfb13551ad6148916706ba4a84012828d145e058c0c78857107a1ad2664c2ab057929763e592dd26461ea45f849f1851a19344f88299145e143c6a68b24945f336458f49f18116074c4f8470381620a341488a5d0e060c4c0df864d28dd1c0e52e80b105ae0a34148831f026a1934517814b029a1c0c1ad834527551c0e8b3916d026a00941a283650faa1c0c04381912b224d8c15e8343044a3322517c28d28dd27a6517807713d1297605882d714ba0c4c916849b2a09297617580b1051a0c7c32694010296053452e835b051a0b5c058940114ba3de4287829122ce4a847c792a122ea3ebc2d488ea9f5f3b345b84f799ef20a448b382d725420a347c7c1630b521c7439780e719ea3e3c35ac2ab0d693de68ba82d72542192c4758ecd16d52976148828d05ae02c4a009167004a0d943ea870306ca0a3416b80b128020a448b692a114ba4e7c93c816294bb0d941d387d505ae02c4950827523ee297493d8c531d9929767b18487054a11b415e4703874e470c3818d29059e01b483c802d120a1df405446b5ab220af21cbc79f2a1d02c635a82d7254202c41ae8b1b1ffa0cbc775902f047241d2058c2d725420a34148827505d60e5c0cf81bf0626) (q (ReplayFast.packedGroup 6 0x13fa755c45d1a8938f62d98d1899871ecc2644b5da88629a23d2c7a526910bde17b82f3061a3aaa532ccc314c92a0e7bc8a8c94cb3c9c5544a45948a2d74541838914c929165228ad49983221c66d83f519812ae6503882b04f238f21c1cab90706290a531cc530556504ca174a418af233d2052c1310149193e3d3879d0c9d13ce5318eca814b02942798a40a07f2be46838b628b2b165481e859d207d16562cd85970b2a4102754cea91cee0bec77e50bd8f5617e2804d2e727a507be5ba8b3f03de2c0a790c2891e411eb679f8ddd20111e0e3d6878295c34e2c57050b7a16e07ec4f050bb9662531285bcd8d144d3e967d2942a9c3715fc113939f04e2386a857c78328ae5352793d30d21a936360ff8f2699ef363467b4235a8c208d284bcbe122f1026604c80fc9f033e04a564e03892643125dec5390a7a14fc5de40198032233460f46498f3e1922658c22b107120be1bb882f19610556139911d0142425a091c1552622048a322c2a71c05150e3228e6689f7150c27d46cb8d960c82803d2a11cc53eb68038fad1de609147394d5d8d1e35726f6cded206e458c1d286b29fa7013c7e9454585fe51f21a8c35116f1078e0f185449bdb4dd4752436f81460dba66fc66f26b12d661438cde965f1f2494f470396b237b2209c0c3082519b63368b2e8a931524381508f8d3223da134c7d324dd03d607a8268a11b032c9994d53842a354a6cfc4651b3d42063e492fe9a971abc6a54e8da6f63a3219cc2150671255e2d589568a8b07542a249858a4e2612492c5af124924860128920a0d749349414a998f9641aa44dc89b153253922b9c6530caa15ca570cae915c21434525507593fe3ce2826d2830c5140ee95f874f25e60f6a4d0c9a10af2490a81bcea51c1e458a815cf2d26f13da62898adc9eb708b473149ed83be079c4f646e98dd24f6a784c1a9034e3c0224ccf091ed212647ad5029887206fa12bc09127d2489c12b501b920a06f2531c38d0702298a5acc381071e2d62808ce0122c13ff6538838d15893fbe9628ac68247048c2644fe9a2ca433a7d7c4bf09a13e3e06a805090030a0c888460f85b6183c40085429ef318449f292f89e730d7c2a349a3a9da0d82484c9a31212091ca564f37a8a6121424582cf054604b2499c67101f624ca771c2e505c604bc9194ecb962641345544ec1a2ce45b47f481bc9d4b3a94181c2ff06060c047be4ea5a49640341878f708f671e7c3d940b18162486274fcebd1d5a12547594e419c76390424a8e4a9d2b3cdc1704e67886a021a70bc015009e5192054c18d01512b6e8eb91da809301840244813a2ea355440949ef9f7e454424c91429343326c0c88ada885726844f742d785ae10ac80d8597202d28fe25c84b7147d37de00a82e89b1b0e941704d7380c652726b7cea3215e0fd485b4d2187e63a7a67dc2cf21e1049609281be99b335bc50f4bef8ee61de45f74cbf9de212547704c91829a19f40d94c6d8f2a4aa24f7c9ef13ee14244f94c67890a009a615c2030a5e4d6a092c155024a06f2611c037008239325edcb1b169a0e0c5364adba486326c2c08cea94bb488c0a3898d18bd26064f881550d4a049c1a14373874e0fa48788adb197e0fac2c0806706e525be198833312670dcc1dc81f090832dc45a4838b14d120fe32b94ca906b3bec11c90808f7f091c11d8e88828f1efc4208146902746ec116944b00ca115a3dfc96f028d1dc61bb81df299d1c0e3df87c30f922f6a374c7a1106919263d085d684631e7c3b8420583ae29720edcfef1fba423a043c0870b5e0a3440982050c9a094c21c84230d5e56ac074872b0e321c9411886490abe03940eb81db06ba4f74571464981d21c94012846713021aac41f8d55057908c601282ad08ba02543744205810e204c39587250e5216bc9508025051a0a4418a83190da21b5c1ad8205055a20c421c842309624a0423386490abe076415591751d9a1c0c7188a68840b204c1ad80870dae0c64175872b0e524a84146829104ea08140b191751d99081615e811908722d9415e872b0e4a1ca40df820504620aa4952951e84631cac392821b045a003c00e934d283e08c2409c08717f617e404384390b5e34641468291063206fc49988130c9219349e7941124e1204e0128087102624ce043831912660d1426b809508720a440df85af0d7a0a3432686dd0faa42349108651281a37dca164933810e24cc5fdc64d0dc124ce043831912660bac2d782750c9a506c21c823116c92fde9ce83649267009404384d710270d942d78d1909a60b3c4098932965f0f8484549338b5e0b3c58a86ad283624cc31c85cf273929763d984c494af40a424a9034836706cc0d781f093e3004c63340878872021a4f6c0a90cf924461208bf68d931694364821890ab0c7c6558026810b02141b2483fa2ea41e479c46b78d6e4de21b9c1f106e6505a35ac6a50685117e25a936e85b31d3c69042d7885616942cd912085ab4d5c27c4087851a021c16c82d72712021c16a82d927361e7c9d18291040606f48b681bf004a0c4c0a6890506ca0d0c11280e485b323dc16c43afa31e467a16dc6b51cce215216cc29105aa06fc0438203037a0494918819f25420a3413a864d05b20c4c611836702aa117c00889c1075d0b66326829105aa06fc0438203037a48c48b6819f2542) (ReplayFast.packedGroup 6 0x14cc005952d2152097c32682c3004a14ac98e94830f4a45b40df89f1020e4f0426b86d50e9215fc16580c101a2123c86d4107aa5a002c12f93cb13e242a466482c3004a09d43af8d672b124c4408393d5005e246c65a41f38bfe18042fe856921520b0c3269251001654b412f8cc9004a09d4295875f033e11ec299931d22da06fc16589f12796123c25480c109b2359c0c888fd2b124cac9888107037a1ef49ea84a7005e246c0f983c310b2218c42f885d10ca1fd445591f10a3618b497288b70ff613747a193d71c71137610780b7000e0374082935f07be091c80144a98fbe4f0486d447b8c0217f406885330597002ca9690a904be193416180250a564c748b681bf21be029c06093cb1ace041c7d640d1a1520b0c3269251001654b412f8cc90a56140498e916d037e27c406880c1088d03463af819f09b2359c28e82cb262103069e0929b09ae1324601400baa5a42a412f864d199209d43af819f1b0643b46bf90c70b3e030406b8f45007a370429990dd21d206fc9958d6721c645346b8875510b2218c42f885d210e22343fa88ab23e2351405c80b70a3a147c317862d089e002ca8c84dd0f9215b432990d1116211ec25488be81830b0c04f80252366030416191b3013e14cc98e916d0e261312060c0d101824d0c37181c10d5a46f26e0c0931b824c6c9834f8d9f1a42ac7d151e193e249628c9d2a1113d42a6854825f139d45a63a692dea153097c839825f0c9a0b0c01287cb0df21cdc36a86cf21521d443a687750dda464c113916913e22a447e880d1244d464e37c93f522da1f5a8b4d26724660af2854c7cb2741251e511921b1635097e29984b101ae19342998789062e0a4c9b686db0da6052c0a68cc904be0ab41f2cd25088d097e326829329064c7416180250a56251c15e825d053a097c01685910bae0f9423349478c9a0a4c6648947088d332606b95a51ab654b23c1c789036645a43c14b4d85163322010c79f00410b0e06b82c2967b0d9c8c9836485870b0c2d5952c85871a642fc864d0f960b0c10082ad26310b0e34c8beb0f9623f414995a52496009415e91e104be0a7415088cd0e92160492b952d0dae1ca43938d4b073e0ecc8aa914d163645345a68b3d058642a2925c5ad01ae3564ad2439f8ef61dd4571839e98cf059c633458590ca0f7a0c5c1e103161612919c68b0a660abc3d2931d0f621cfc06b9227837e0a4c4f882728a571184295520b8b5a23aa298cb23170a04fc515452ba41614c429584b1057d482e29585311da3044c0df4a979da24ecc54b8fa28a57482c211852aa44344440f84c7f88b23512295d20b18fe15743e785310a561e1c212874d037a11645f3507ba0f60f1a760c0251d81482e1bf85312442035c90552218c9a0dfa135c27104d615fc30a83a90e9102f601280bd22d9486683b8b14859722ac01782ca86ff118c1bf5213886a1e22905c7891ab6111a575d3e926362baa2f7c5ef2529474e1da8e6d8b5216c434991d3022e191c21e8d691cda3b3423183cd1402538464f8ac6a3ef48fc42b51d79c6a3cc415481a91485474e1da91f7076a1a4c8e98439040216c42d785a90af2475c17581bd0322062c08b848b10ae2d947368ac70bce4f428ebc3b508ba108c8e984390b6216bc2d4857923ae08041b3835d037a4a54968820103c2063ca0b9047090a481e42b9172a3ef045c85051d78b5e16a49cb9516a3a7044c1da51c1829a0142834c1e1031e41a24b7c96f20dd35ae0df8f0714851a0e3e685ab0ee618cc3418d6b073d463e0c192aca2f3199c9ed4fd5937a3f528b8c4ed236d458623280888d231f0c8b08690a2d722dc0e692b8a2c307349b450658f823122226c0e323ea11343fb4959a0ca334a305c60b12b145569059072841f00f410793069dff3c0c77f514f899e350e37b8d42a29b45c487446958e5e1a542fc514b891e206a613c52527351ee62a38333184d0a9e15387b8a293490c05849578e4e255a635cc6b1955422e25a908aa2870f842634f29866e08ba736cdc9050639b227dc0b11e5213ea89dc693010d448e1b284632245449e9178446a247135c7428162a2434024765511b89ae3bb267dd1bb19f53d7e7af8b1e9abf151c19b8d5ea23308040de814b029a42c27c8cf91068544566f983871c0a2cea783cf0725b540c63cb91c0a05f0094586929512fe365a7afc1fd141d3b2e8a990311ec12d2e8178f5f16b244ea1c3cabf14d60e1c5a544f398be1554013438389e60e0c765511189723ba27acc6b31eb2151a1bbcd4506ed2f5e8b58aca8f031e0492d8bd6a21f120c90a50b1a3a606ca52bca57202541a67e582aa9f4f16d47d34aef8e762bbc3725031a0d240c2838c2471dc141a65ac913c96bb2d7458b4f87804a16d4a6a4a9f8026067216dc0b104860b6a191d0c921620bb4191434796360d1c59e43b98ea2365a1bac0a3077218641ba4a8187d60fa4008950694ff2a7c54085e514fd3b7e7c39071092e41a2526d509097d292e52585110a1e293276acedf092a3b527d9cfb32245442e53281d322154436108806d0059292e57485151495442e93a8ecaa20f11942fc50f1a84a4fe286ad0c913323e72861c4330f11336e4438cdb07f2413a160c575058113fe3ad84fea1831d3c9854f79804a1bb496e4f27a6a612fa572cae50bc62b9a27fd3a70842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39862e58fda9abb16bc6ae86611879395e25a941e8cbb19747bf4e299c523c2c0d48fc89c7711942fc912282e3167c0b84e29834e068c7b346cd85121b32712d15b0ed64562019c03900653846778876b1ddd3736223845b1a8900ce01980411c7537060d18e429b0727bc24f8493228d35fe9168ea1093a4542366c76b0b3a1b326b3c59f00b11dc668887709a970cd47ab4ad1954a0a148f44aa59c660a2473b4a0388ca2b3c5018ad124fa2a9214dc659053524c63e2893096870d6c3eb47138b221bb45f087868dcf23545a143a187421b9a0abc6150e25050e0a181569a37167c9014b3d8c9a2cf24cec1431339148e3e785228a6f1ebc29b4d1980ca56ba68ac34521511bfe37f914288370eec77f40f781ee106a688c193238919166c690b686df0194322412f825e0dba07ac66b01e9028e23280a281b3012c06c8c638362050c631425f8286097a67bcbe9296533260ff9080874f0e9c8824cb58b56352a643c215190d26061d38f368f2308443c8402980522602656d4b91ec50fc691d83f0982f167c7dd43a5874a428a5f7c77326a92cf6293903a86a7009480d417786a605da45ece11140114162d7939c89cb1d0c28284e4902b14b4a7843a39162477c45e83a3102a0a6c0ad93288eef0d6c84a46e9a0ee34a2291c74f0a4518468b592ea89a3013c8c041f583ea07dc4d94499893213445ab84931eb91346248849f1e0912362488e5686bf52d41af8f7d092640b21afc491093e3dd2051c463022e0a342688e6d08720a3454685d10462123405193ad051a2a342e88231091a13441af902f0dd2028c59e845d0c3e509c88a448d89a217441468a8d06be40bc374848d07b64c9c1b2435f851a4fcc2e886e9151a12346228611042617e41ad88cd0f561f2c3bb875106be3f2c1ed93ad0026008ca4c46e9851a1344850448d851a1234268835d2141123610985d1051a32b43238f8917de108c308928903ae10e481d86e9086a05b40ef93f309a242841b383310f964904246920697df35f49f9861104260a8414e8e8106860d9c3e58f4f0ea20f6c0118bf089a30a342688bef0c3e118ca13845d2229134665685d10ea213443e794d089a3305c1d482a1053a32b408b8751196a33241b283671fe21342664cc1707520a8414e8cad022e1d4465a85f91cc532d63188e151cc532b608b843908c60a345f78cad196a509c30f845d08464afc88a4cb59f4a5382656c28d0c2244c421c8c17053a0aa260bc28d1af92fde7848f4703463e725f7c2010c220a34066843926fd2fae7028b188ba3045c2d7861104260a3454685d117d62fbc1508bf697df0a345f585af151a174468c8a8297d72fac14685af151a17443bc877327e6184410982fd09a642825f5c28d054235f22e8c2130b5e1f2c3088773003235f2261c4c5098617441f64adf995a4642525ca4314963da456f4b579f8a3df49508e61048e3f34121908f1f45166e2cd91a91196179c9014045808a3452589d49b05252bae31887ab21412ace2108d549563132ca8a47db80ae1f6c9eb4845908a283a19cc4bf06724a0a25dc5af00da17541f784bb07da3444108872317c21644355930f0ce246ea556c3191bfe022c2958a5e954f1ab48884a6398a6504ca808a62943b19f4661405580aa52da182c5130609031e3e880c68f6f1edc7f490f28f6f1edc872849521911ede8b284912189162e3359168888b4c74a41874883db1e7c3d387af01a1050e0898beb0d3219d40f680ab28c209d41488437088a050c2c593bb05d62bd440f91f11a3638a450e94e71c4907b695094611b9a2a9c007821b0f6e07b444f8b4c954f033ca304a1d982e38924e1c7272569266ea6e82be92df266c86b8ae891fb561c0a388858a5206fa02cc03d00b11a0e2d7868317dd1ef67ef944d09ae4e3c02f805d0406318a3b0c5a929ea1d842f847bb95562ab44e18aa71566221455847038e062c943af919707122c4a3d2d20301264faa3b0c72d0e363ef2228d5ab250d0d5634c91af06aa1144389c2a128e11a0675e82fb1d35196e359896e8c5f26bc8be44dd943a0d645ab426589ba099416987af0f524f7a2ffce6518b517ce3d3879f129e3ca229bc79f066633da28fd0830472410228ec21b250513660af81f50a16463c09d8680881b0a2c80c40b9a40a208c3f9881d235200ec3008093081a4b0c05c84d90a6d0e5e1cb84c089bb008c00982651901129e2c0857f192e157c290875c890f3fac2538243048e4214243909c8953068c52144a7822e3a42243c46511ee426a23dc5f924e6227a165c5c902524f5425a84870af21d4cac784510ec1097e2f9901083e70d6c6d341e38b960706347949a82af055c02e801103c606c43dd41078b561c9c1cf958081a3151c61e93430381002e06b8cc90c9a42a40058f4b058643d412f8275033e03448058533048e06fc32d8eba81a3433401e925101fe02dc3fa8863022e47341e1400b801642a466480d70586193414980d1022e511a068c64d04be42a400582c31992432c919900104764164060c29d0579002e06b90a90586193492882750ebe067c0688f49007a37048708aeb211254b40058533037e45b4326931d014e186c161852b09ae1f2c47e80c081a3193414990a90586193492882750ebe067c0f9862f11a221842dd80d11b824a8471c40d183e6) (ReplayFast.packedGroup 6 0x1c6e38d8d089b2b00f4660c59f078530ee29f853d00ae0fd41ec471b987638ac38d82431b2a423c70c4c3b848e1c6e9508c3a8bef4c94316439f8bee30e401295810b564d04a4f839e8c870c7c190835b1fb5143e03c8f0b25d205ca240c9cf1b4e41ca0c9c1170902237c7c285e70326120446f8d1527de1f04156845d08c63e14a5192850a1e152c45b88dd165e19fc32b8afa83270d140c98e63022612049598ddd22ea064c1a2902d1f09064e240811308ca4acc7c281931a5623ac8ba920b0b5233020c9c465068a4284073848111fe1c9c01286430146064c7ec4643868a4284089848111fe1cb4393871b1afa4acc4e7864305423ce418e4481a05e406c15691bb02260d14085846320621204821503188ca172ca4d8293040211942c692c12531121e0488093090d40be80d810b068a428422e8463201e120610084cf149a2c5424081911b61352e2948d4aa05b1ed421a8ab8a037118c1a29283099e416a808d4c10c7d237e23288dea00718a40a34ff1a54211ea0dbc28b253206da617c0e9185d05e603c81fb116a22dc40587fb02f23fa60e68f0a9fbf1bd4a4d4d5f801a48ea6a5ca4d099d28e651c958b151d282635c81f0938f118c511846517062e040fe845d16e6195c3f785e716c91cf615690a08baf0094341458b8d32110639485f8840b3f7c10284410e5211842fc444188823f7c102843706fe5074009872725fa19343e7834f0bf226a415793168883081423093c714110fc60099316840b10dc1f8837f0c9a14b43e787870e9a0adc97d8fdf0da64bf46a580250a560a4c5a884592322004c00a819d262e271c14e8feb15021104102855e888315746b043f186fe3f7c6a58fe9095a4644220873d083e118c01281ed04d2005400980110d9e4bf4326852b0a5a1f3c86084590aba06741f88d5f0b1620c41d3859102de175c149836f03e1357e01280151a7e004c0089423262e07c4068816f295e0eca39ecfe908820dfc326852d0f9e4c7439e44419fbe0dfc97e8fe91a96464400a8d3f0026004425686cf0c9a009429687cf0e561c642af8459083e07540eb8441138e1d8c540835d074e0d0c98b94af1abd3fa67ef8d4b0f9e3fa47f6cae30dc53fae98e85d70e253fa6296837f0c9a520a7efc52d24253ede295808a9b0736dc3c4448da42e2d5c2468e5a93df360c4f78b5709223eda6a5c6470a5a16cc3c4400f801e352a389c00f0e2535760078d5c9fb7003c82a4aa7801e2a9a0f6c00f03d90d5600783549e5f003c7974151801e05422ffc00f0bfd1ef600787bc8c5f003c3174761801e1d82222c00f08891a0e00786828597003c16540d1801e03427e6c00f22e10e7e007839e8c17003c3054107801e041a1cbc00f072d02f600780bc9f93003c88c4957801e255a3dcc00f0f71196e007865a9abf003c6af4fc5801e42c27acc00f1eb13a560078e949f7b003c84b4fbb801e42ea7d1c00f217924ce00789329efb003c83a4f39801e3ce20aac00f02a928fe0078a3e9923003c64846fd801e1bf27bac00f2699117e007845e8367003c0d94cad801e32b27b7c00f26dd33de0078cf68a83003c2a04f63801e3d8a7b4c00f282d0206007808099ab003c66a4f5d801e4d42327c00f0c9d3d5e00793029dd3003c7744f4d801e482269ec00f1a793d2e007929c9e93003c7a64f47801e46da17ec00f05f935860078d609d2f003c74b4e7d801e39f270ac00f1c293d160078f569adb003c6b64c77801e31da6cfc00f1b3d353e0078d4e987f003c61f4473801e11ca4c2c00f13090036007800c92f3003c4bc45cd801e17324a0c00f1281103e007840e823b003c08e4c3d801e30f25f0c00f17c11df6007877c851f003c1474631801e18c2600c00f18012fc60078bf08137003c04d46b1801e1ac2571c00f15c52a8e0078aa29353003c4d448c1801e2302436c00f10d91ace00786b2825b003c09647e7801e1f9a3d8c00f0f611eae00787aa8e93003c3a447a3801e1e8a384c00f0e11151e007854683e3003c0f84f0d801e3c326d8c00f24412f262088d5492ef13b4223489b801e06b48a281b10019112e44d8db112ee112c5e44b13893a2c4a7a1c00f27da1ac279bcbdf224d3ca60f3912c98b7003c62d82729e1707ec9784f09844e35f25ebcfed17ae290a658c5d319612cde9f7838b166d03f600793cb01fa3cba575c00f15d51d663d3875895070a845414f0586620cbc95e94329dff51ec2f190309d431b4c36d85909d23003c99f4251801e12d412842118b5e084435794630b221dcc3bc894e9d03038ca65484f8822115a1ccc4a11cb90dae144919a84b30dac17985a10ede180c1cc884f10a2469441082590002086267ec28d151930be00790b50dc1302e34c920a9627126c5ab49118e4e4282176c2ff05da0c047b74193907a250a037c06f028e299448885c5162501be53280cf057a0a940a387a912220df40c98025032e035401681e103be07541bc8c7301ce17e483787d7254223dca3b806e9223096c1319470905f009414580d5105d0d466ac857927a907d61a88a20812b07d4a2c89fa801f02549508911185e003c11c8cfc92234a84007823b12210ea63b592c2812b0254007821b23260ea46054095a11e02521d4c3a9217d39b635693d4998b12d4ac74777a3b61ddca05458d998a1632732d4152325)) (q (ReplayFast.packedGroup 6 0x33e429f840b110220943fa803b050e0824902876719660bac0cf84d0812f020438d853f060e025c16595691b5e107c67c84551bbd0b2e04b808105961c6a275c4211b3911562058881104a1674143954e8597167429f82890842376c3b58ab4812f1c6c040859d0a7e1b1484180970596108454a8d9c8597420c04b85550e3602042ce853f007a55042508a3d09d6115421082cb120d2a561448ab488ab155422a8dc319522f3c299853f0a7614e4210845d0a4e37544f98a95015e2ad25e7c55508aa14ec29c8bb317aa0fd4294845d24a63082275c53f084212d42754a3d8a7614f429c8bcf0a4e2f322e1c53f0a7a170a165c71b0942420c04b855508aa0e5425a82ca88ab14fc29d85391786149c5df42cb8aaa108404882cb08ae4edc0e381cf03a214e45d98a3d0a1e11744fb42cb8aaa135c0e381cf03a214e408584550dfa1f2c5d98a3d0a1e27da04bc6c5060e1c6c040859d1b5e377401e95411bea025c165803d2abe0f0c6ef8859001a219461d8dcaa1071c6c3b5808085970fd41fc8dcb1c3e1a64165508193e641d69928bd092770fd47ee46c5860e020438d893b0d8a10cc29f8cf9240a20748d4840b20e924ee040871b0b3a0c1c29f8433083e33e41108dde860f1c6c040859d0a7e1da424d8491093e0c1c02d8da3083e13ae67682211ba90c1e24d87690b3a14fc6d4841f19e608846ed405b81021c6c3b485010b3a02ac29f805b060e24ec642841f09d524ee29f841f1ab215e49ea8ce3044236fa183c0911b320034223405b8ed214042ce805b193a33743b4828700761e6429f81c703a214f48408db5211e35dc18392052586207440f85690ada21948f886c907ae0f7c316800700ae24ec07550818a7a08ec68b908127ae33446095081807621bc666c8250fb1016e20f853f00b6241e64284eb994a08861438ab480b714fc29e94051ab215dc2bc9257257e08846738cff08162ad42de887904ea0a044338ccd07be241c02d8cc6844314fc1438ab51bca08ec68e8cd1048e306a040c0910e3614fc29d853d010236e4709822108663884248849f1bfa32f46ac841f280a15e46f38e2727aa024c2048dd110f216f443383df27ae014c91e8c348443024470980811b7213ac6e8841f1bce088404980910e3614fc29d885b081232f443e804f11224644aa385792aa913ae04890811c4e02046dc84331c4213ac048871b0a7e14ec29e85390126216c2048cbd10fa21e444888ab10ce551c28c93d71bfa067cabd8c3490b7024c29f853b10b5420604880811b7214fc29d9405197a10cc710841f1bce024c42dd53520a913ae20f8de6844310cc71040818122020470940a5a54230d2040c71b0b4602440408dd1044237f425a800d1bce406c24d83951c41003625a844f07d62ef4052855d00190886048871b0b46125480d95471bce2244210885f04423882040c03d0e36168c04880811bfa125442d95468103024484083f5186a045c38d85a3210638842aa84eb094232f4040957a89d714ec29c901b178e13ac6f3508381221c6c29d85390442126c42f88ab0a32067c0d2957b19794206048803d0e36168c29f853b0a7a14e4aaf926b1bce37f48408e210442126c42c885f10ca22ac61d83d90a3230d402981a5022e498465e50818a7614e42aa84eb176141d620f8ddea083091c6794cc19a363302277c4ef1b6140b66da8c1318a3091c66e46fd8d621bf492b84b709da151a048c43501221c6c816843d18ba54f44408825085e33721f7cdb507ee304a048d041205a108c38d85a30122406caaf8495093610e46ee8df518a2372c9ea84b50b02163c1f789a1085131461fa8097a54230b2048d041205a025c048843d0e363104628849b20e931466289075887231d282cc11717d9314629f853b0a7a14e482c885910be21948d4888d1156102420395470a2e001c2b48c690ebe0f7c6288c60a0b3168c29f853b078e0004204887d1c331db44558e18a08340b421a843d0e3610e46d485a32ad2406c637503b9036311a816c097086a108c048843d0e3631946ce8ca5205a10e46ef502d8a7614e4110849b10b2217c432888d1156551c28c8dd5033e40b4818cdbf187655ec60d502da05a126c1108859111a551c6ea875f1bb631469ea84b50b024f849344097886a108c21e871b0a7614e462880971b3a128481d40978e3610f40488423086a025c2cb8c512062416404b859718a240c482050558a7614e4a9c4c518a7614e462e84a10872472c63a8a8d90be22ac0d38518812f41d482a8c5d18ca31e42d4868d0872472c63a885910be46a445580971c3231443af8a8ca0ab41d429d853920aa367481dc4392396377c81d885ea0eb128482cc49f087236ba82ad0410b46406a820c53b0a7210e4a9e95651b5d40ee0d29562a063128480d502f8a7614e460d9567185940b629d85390442126c93f501baa7a47946e24d1ba3ce212a048c43d01221c6a457c8251159024614682750872108c21a8543012222bc62e8c5918ea0bfca5f48af8076346c79c8ddf115e354268dcd411b3a22be68d88ae9e73126caae4091988e33746668cf90b46024479c4fdb9fb62fe41248cfe9fb709141218c309e73126c0d4805892c7132c3e989629c5714ec29c852b0fbe2f1a70cc53b0a72145a6eec49b094232ca68dd1d5012d3426205918d1a35) (q (ReplayFast.packedGroup 6 0x554c048853f0a7611fc10181b9032211645d2447f8a722daa20cc4190cd215fc37f84571986135c2788c3c8443024421981bf04410b2ea9e91bf0ecd088602e822103460b1a110c433083e10d429f8cb3197a329416382cb0a2a32142d0822088ef0694163440785060c2c6dd42c78a7e14e453c845914f909be21c8db88413091c67141438a7614e40d4876f0a3502460a1809104124a8460942098122016c34c8cdd048608e46bb8d170b9643ba0a1c091028636d466e823b19a2345a0a1d02d0123356c02d405f9096017c618405d80b60244620805d1ab63172090c5c912f6016a08ac6a7024209ba02ec05d25422fb202ecc6f00b601744ab8c79022a31f42dd824110b2313443291a9187654fc63082cd18c901763af8143188e14ec29c80431036017442f825518e9050e08a8c7d00b6024462083bb04120b1c2d5948718f2050c634848f18ea14cc045420980b614ec29e869d0d5a1abc6348c55091e048463a847f0842223c1048c64858f0244620805b058e31e43938aad1fe10b1e3af811518fa167c02d853f0a7614e40a18c69091e31d421085550a4e1dd463289ad177e189c3348bb1187a178c5e941438ebe045463e859f0122310402d853b0a724f049ea852718c231d41f9884b10d6219445588590a3623bc0cf957b17d904560488c4100b616bc08a81430efe1dcc3bc8c75004a123c634932b0d5a4f5425b8c610e2626a44a78c79189a16641f985c32a9a108c6324143822a016c2d7895718f210e463a848f18d2506c3958c47048a316208ac05b0b5e050c08a80911882016c99584b518c214e44ab941b18f21cac13483f3175904560a184230122310402d932b096a318429d85390ebe1dfc7158c752af6145c5f68115114d050e02d85af0122310429f853b0a7a31a481d885910ca46a44468477058e11e42b6856b0d3a31540048407042a0c5c49a8db307be3194ab086e50e461d442e68c608123016c0488c7518de050c63c89570e4e1d7c2eb8c7d061e31741e3c20509ad0c3e29d8539093a01042cf92cc8287024463a814318c20c3c62e849d01490c3e02d853f07962fb421a841f17c631f4632830790d2082643d953e828731bc0488c7500b6050c249849d18d2317435684b524924bda0a1c14317da082462e841f086a319462382cb18fa54fc142859a84130fe4165414398de024463a805b0a7a14e41e58c5d093a0f7442c888d2a6e31a425a8c8308b22f12048c09108663172048c09100b6125c0208c6918de1ab42aa814318f216ac4ab87270eea1dec26689a9004a12dc4a041438aaa016c2cc8439084231f4632953f235221641e185bb07e62fb46308d73096a137c61e84cc814b0fcc68d88ba812310cc62e804100bb10846328439012e31f202dc05b00ba0294048843318e9024602d80a5028631040488c7d00ba1c6c24f9533083e31920a1c0a500b6050c634809118fa017438d8433181e31d20a1c05d00b602440528c7d0e3614ec29c8c4702862fb4219841f18ea31943b4953f10fa55ec455819f0a35050e02d80a500ba50141238c78814b10dc02e405f8a7e14f4a97405d80b6024438d805d00be31746dc8cdd014a20743f040a5a3521094040d53f1b39017e02f805d0102024438d849b092a55a47108df519f21f8440e8865235230eca9f8dcb001a377a02fc08100be017401b8307012210940528e21012e377a052c71b0b460f1c70c885e80bf020402d80910e3631746dc80a51b5d0176040805b01221c6c02f8c5d1b7236bc02e80a5aa6610946ce405d80be304c0408daf00b63174187871b093e124464e805d1b45017e18780810e361344052849b092a37746168df500bb4984abd805f00ba318a052c4d1010202440528e2119f2010c04b84ea814b024438d8143008208240524143861e13440a180910e36340c6428bf92a86498493188a700c6331c43285c319c5050e048871b0086082465e8c3527e21c1c4ce814300c634d413a82eb1ba22bd43b285c289a31c6c040805b18ea126c1838043188d0c3e187811300b64162187c08100b60c3c02d871b09a2148c24d811318e9148e01b871b060e025c10484eb884a377a104c5a30411134602d8091022631f2187c11318b90c1e38d85a300b6024463e8c75041341ecaa1411590ca30ea04bd53f23ca23d2040c05b012210ec2108c7d18ca1804a9f91a91196016c623805b012231f4aa8871a80b71c6c040859d012e016c01e9541078e406c42f88ab2a8604546ea84211be9045604b805b007a1c6c040859d078e2164432901b0a7614f429c8115041210846528ddb0aaa2f1c5e28529096a40c2165c53f0a722eb422c8ba2841300f42ce83c710be22acaa18863104a10bc67c41158e36020404b805b007a16741e3885d23e2217c46a830f0d99016e04b80810e360b2c08a841f0866016c09a820880b70b2c08a8433083e377c183805b1bb508266738ddf194a550c4578208860f0454165809701021c6c1838dd52a8e223c45495430866377a183c41f022b0b2c6ce80970102024438d853f060e36bc3b495431156233c08a8d4109a231fc291841117711346abc8411176d0c1e27582cb812e1c6c040853f081621f44559543059636bc29f853b060e148422c8bb4860f14ec29c8bc70a4e1dac5e542cb886614fc205887d1156550c44895471bea) (ReplayFast.packedGroup 6 0x16642dd8679185a0fcc6e58251896a320c2298250858f054c048805d1c0e32bc24e905484df125ca9b42218286148411081430a7e14ec22c852f151108860a1855502a613ac6574143828614ec29c8bb10a7e2efc22e89f3038e07443cc879308b641d20a1c47f087210840a9805d0286329465e82210905050e275814308fe149c21c842104de0174048803d0a7e14f429c8a9315160b1c5478a9d070e116c54d862508320b2c24b8dd4828711fc2938439084209bc02d853f0a7a14e423484cd15262a2c1638a8f153a0e1c22d8a9b082e270c0a144cd88fe10e4210805d099a068c0a9805d012200f465280971979133623f84390842054c02e84df099a13ae0d1805c89bf11fc21c84210a72120c09d8a308907054c048805d194a32f42cf955e88ff11fc29f845b0a7209bc24144d18b5e1de431b85cd0b2111fe23f826f0a7e14e422e8483877a2a2a23fc26f0f32071c0e887930a7211fc1dec15300ba068c0d48cb284df054c814826f08b6067c04883bb00b614ec29e8539077a108429485332aa62f345e88bd5178e106424b841712ae050c713958507e612d46e8414380ba024401e8625059637946ea81430d09105e02e8091007a384c20b8dda8833054c02e8091007a329465e84178c4a0b2a1dec26f08ba116c04883bb0f3214ec0e381d10f2614e4223841121022ec21c4c6f70e461df4264438782a602441dd805b197a56142418e131cae255c6e8835587e6389a17ec153012232f424e8e2084df14ec29c853f177e22140a9c15301220eec17e844700b609bc1c383890d5a490c1de845d004a106422d8799038e07443c9853906aa561c20b847f94fa26fc9928a9a85fb016c1c482fd070e054c21c92bf077a00943568091077609bc92184190a7250f220cc6ad0a52064422385af124a45b48b383e108310ef6137853f0a722dd217ec05b07121ab4921838704de054c04883bb0a7e14e43ef874f0a4e111c2d787790c9a18dc59e80250f66164417e8fbd135219a4abd8ad915722e9a1c4c15304de0e1c96c853907123044677943c87130e1c0a992d904de0174048803d0a7e14e421c85270a52105c54782c7125e2a2c54e8a6708b62a6c1de838905950ef604883bd00b60e1c0a992d91b660eac6ea8de71aca045435386211bb6224c40c89570bb6379220bc26f0f3214fc0e381d10f2614e420b8b5f08ba116c5ad89d5264a2d8220bc26f070e14e429387990a7e071c0e8879307162f0c22e845b176627dc9928bd8870f14ec29c826f147614fc5df8135038e073c0e88bb108ba143c4f9426f8a7e14ec22c846304de1554290852f146a2e944f5842900f24984612426f88c6116409a853f0a76071c0e781d104de28d45d2850f13d509be0a980910776111c22c853f257e36241c3864d2995054e0a984590846054c20b8d8904dd105e29f853b18fe3cfc1498ad684df09bcac3842302a60adc29f94ca82b34e4c7db86e113824e6c0454153884209bc09a805b0a7e14ec29c847f09a22efc20b841509be2d1c2758a3702b21bdc27893cb01160fb465181912b56054c3e581290ef913c629f8539134a14ec5df805b12e61b5cac383e717862d7c8a2838b151513ae29c84d10a7e137c5a3853b177e108c20b847f174e13ac26b805b155a14fc29c8727146e0d346c78d7b0286362a275c53f0a72024451b853f0a72269409a81590dee371c3c783f5008e30920acc5390a7e2f0402d86bd038e1e4c0ac44df88fe09bc02d84bf09be2ab469444df88fe1344137904489a3104409a853b038e073c0e8853908ba2ec44f9850f147511fe29d853d0a722ef42088bcc84df016c2108db3062e45bc29d853d0a7209bc9d38967002611fc22c844f162a2f3223fc05b0a7e14ec29e8539083a2efc5dd93430996470a137c05b08424f04208826f22ce016c1aac317011509be02d83170116016c18b86b922de1abc921816d03e214fc29c820316e9050e02e8091007a0fcc660409180ba0244137814300b6107c21a8355079611fa249c493197911fe02d8d5b08fe13366528cbd04430884642447f886611fc817824719f2216c67344939c42216c6f3447f80b616cc8c8801508fe377c67c82211c4111fe02d849308fe1344356923f09be12d426683f72afe088460d44df9bb6088470944d19baa08846fe44cd9ba208846df447f80b62fe46798ced07ee1ab491f84b519c50d566f28e27044233fa0a1c26f083e016c1378d5b00ba050c2198355197a379c714803905960a0c6814355886a09ba0a1c26f0122017402d85b31ab610cc23f869911d6016c6528ddf1a3a00e40d381430512229c45688650fea170c9f48dbf1a8e17241aa85f088ff016c29f853b0a72102c110887d190a33e445581a50a361d7c4ab8cf284df09bc6d7809100ba1e640e381d10f2611fc6dc81a90ede0a240a188ad11561fd446785f7016d11fe1378daf00ba016c2d792a1182600c42118d9d2a7a220443e86930fea22ac23f8cfd058a350224fd3db187a164a23fc53b0a721d7c0d4851a88ef124ca9b426f84de017404884211b3a3374110c53f081646a446588810fea1e640e381d10f2616841438d1f264a480a0dcc5250322080c0dc40918122088464e805d08fe127c23b8dae893f14fc29d849f08b214845d2449f88fe14e41108091193a01740d18a7c88ff)))) (q (q (ReplayFast.packedGroup 6 0x262469c8e0108b633c404084c307d5046e36a86cf014a1c6408a86d708ca009433087d10e921cfc82b80810baa266a040c0810e91045636a80250d9e198405287190e7e1cac36b92a1095a045476680d716b9045623084650dae1b543e880250d9e029439587190cc20d7439f82af1492035c103845b06e5029634986d70cea02943a88437022a09d41458e652542002c0458b5d1056281c72a91831be2180c01f86c0822b029423280250daa1bb43678661022a1c1c0228990822b1b5401280a50dda227c78486d70daa1f4434980250d9e198405284370ea21e9c82b86ed113e17544e7810f9236414455e40a58daa1b3c3e880250cc2151c349843b2639025e3b98d5c8123091c72840819afa337c1ae4063a75e0a649ec405f863632c4a6d8d43072a133c2ae81ba80bb0d7402dc025063e41740619144801b196c0e940098b562b8c2c84007800e048402e40078012338c004805d00b6371c3938007073e372a003c009000e017421b8d990086371c0068dd100b61c9c2d580631b861ab402f95810dc636fc3af82eb050a312a031c0091b8e017400384371b32016c39385ab22962164446826f022a328449a8d6280bb002402e8dcf0412020202ec05d010201c40318fdb1b15018e03182470101018e0a2809701220204003853f0a7614f467f8ced19f20fe4031848f190a012c5d1899f17522eac1f1844f0329025e02e8081012e33fc1248cd6812f0204038805d286a35d40d540918122020202ec08100ba02460a18c511b690176040805d2082383202ec05b0e560514556805d1c3e32e404b80911bf1025e67f826f1122217c8a5405d80b62ab40a2872b0102024404b80631966123c02e409781020fe40a94091896a134a040c05b0a7614e40408091012e30945fc8145155a30b45f9849d151a206a04bc007021e0222048c009000e0244606836d1af502467ed80910012025c1228ce2812f0db400340918012001c6e7836d18610206004800700b602041e5836d1b310206003805b23fe304a031c4972a76243202ec05b0a7614f44868859111a11e408a811b192a2314197809680a701ac00e804b035a06c42a0400980a6050c6d48007084a0034029800910d221ec709953f1bb500260298c3b0b860022029c08100b601744ab875f001a001c29d85390876014c0e38e211a46024469a8cbd0b86127412a886a80a7001c21d805301020fd402d805d12ae1d7c02f8063014a170c434887b2a7e306c6ef8091061e3292052cbff1a5a02441878c8a8103016c02e87270b56050c040887910ce170c9398d1680bb014c003805d087a050c0d2405d80be050c02e8d9d060e029202ec00700a6073c02f83f31bca54fc43c88670b8601720e7c1cf07e60fd461841cf82860fba0e3c143038e00346dc41c780a60fd40068c34834b0d546dc415380be37540d2815319d90696003843d1bf9054ea9f91e50e8d0526393821e8103001c21e8425010236e2029c0530286001c02d843d084a36e46ce953f10f2219c2e1884b1a2e348c6da405380a621a4432887b10b21d1c0068d032a7e1d1c673805f884a001a029c0070a7e14f41ec805323ba14fc29e83d70b6e016c1a7805e814b170c68b80070a7e36d45f180a4828b10ec0034143886e001a052c7071825025e1208c8a8123001c02d8727022e1ef2031cd2300b501763838d30801b10f40034009800e30943838d26800f025c2108153000e32bc0a1822102a6017429f8459001206e40d18a848013050c004809700ba31fc0d18221012201746b8885f115614ec29c85190eaa3542004c007012e108c70940078442025c02e80910a7614e405280070012069428c88a71156223442f84771ae2108c04b8dd1001a37f2004c09702a6016c65082cd00c6322c5f9824129a632e2003c05d0122025c0a9805b04a2001c65c8423197a35c41658858800f0174048803d0a7e14ec0e381cf03a214f429c81a50a32229c45688ab10ca201c3fa885f187637141e0856107be001c00480b30292051408287f910160c049b240a58442025c0a9809100ba32cc16380631b96029470f838710ca108c42c8d711c41018e0a1855b012e016c2278063293a47b44e08e9715c655cc3a786dc858f30b41638cf885fb1c9c23d42c78122169c17e82c70486361a17ec22100ba024401e8c18858f0b1c8478e1e858f054c659840700b908860488221093a381c24b8df5058e372c17e82511c3d0bf60488221093a381c24b8df5058e372c02d86ad00ba16ac39389570dc6175c17582fd070e21bc412920519f10e1e02d85c31a4634b2110c1530122016c6598caf091e32a41638ca104a232e411088a7059721942e18d2319150b1e006809684a302442cc805d007a0fcc68d83c28443016c0a98cb3195e14ec29c89570ebe0ef428d40978442054c02e809100b614ec29c80971bbe32946ed81a5093a1464455885f07ba35c46f283871bcd025e110815300ba024401e805b2a7a21f445582c704a2025c24982cb070f1c9c34685d713850b2e048805d203616640a98e1f20aa32e2128c1430aba0174110953d235221640a9809100b60b2c659848f19520e1c65c85990b76557c5f983f304a232821c3c22101220eec1c3805a8597088404883bb00b6127424b8df50596387c1c3c9570e4e175c22342cb82861574110809100b6) (q (ReplayFast.packedGroup 6 0x1a6402986f9005a1cd462780c725420c8a016c43b00a6026406a80c5004a1a943e8868b137a1be434c80d708c2047439588c3005a1c1c00e822b066a1b6448b8332866b4d84199c44b1f59047621d805301321be4345869901ae10dc02286930fa200942da873706b6031ca2e8146818f014c37c828b0d161a6406b8461084a10ec21b8045018e00b2029c2af05161a6406280d501ae11842128437008a1a4c3e88465004a04742da8abb0e6e1cd410384cf1a863dd48ce8cab00a5047634c8465023a0224191c89f05ab1cac0b1411d8d161a6421b84610876011401682af045e15d438387d115c6020406b827508ca081c9df811d0dca10a418d411d8e560d7476682eb014a4952063c7d10a8e0184349846506b608ac1038099018e44bc087cecd27b1031e012861d122e3d7204cc693004a043a016c46508b61a4c1578099018a035406b846108761f44012802d018e08b419a832f040e20bc55183af021f04743c440c7855e031c04080c501aa1f443458f49045a467c3d388392b550266032809880bf1c1c34c868b0d3611843498045086e10ec21288e90102428416a80d301861c1c850840d021e35f41518717004a017c19192b7229d0c8e0f4831b28a6252a02fc6d9187a1c5c5718cef122e13d46d881b100bd0b564748c3d0e2e103404084651a7241748ee84cf05aa08b4526875b1f5a2914a558a4a85ab133c23282a3040e28fc16a844b0f162af45218e550fd204ec45e410f821e53dca559344861f1cdc6c083078df243fa182c01d17e1014e18f86b506b901160298045060a1c7c3958733086e10ec22d830f003a403c18383e706ba1a4c3e88025059e1a2c5f885b516610c1e1828461099d014e02283050e3e1cac39984370876116c230830f003a009426783e7060e014c21443078d2629643e8835b063e0c1c34586b2860f0094330917a860b0c1422d900f060e0db40b1430f86da403c91d816324760db41f584b5201e1cac349860f0f12447c5c3404588b6403c2328045113d0c1622d8304860f1ca46fd889e860b1a6482543019c920a1471942dda87e398a165cf77094240d2163d4450e210ae601a948a84db09b4218426f995a3d8c1478ceb096e13d2136c30513ea141c4fb425f882a34ea083c7270aca4abc111810684a3168ca6442098daa1b3c4188f4e81e347cc60e4087862a0d9c18a80f10d5e1b5438c82510412119404385dc81e30c5435786d50e3209441ae832f055a011c04587cb04124a8410a8f570516164402882551a7e1d4442385cd01e1095601182dd04e509463e5821504a20cbc6be81a501e626f41558751286209aa128c2e51dc6008c7be4209862a38f43e5820906b908866698d6a84130ccc18a85b30d5e08548c880151a7e1d442a388311afa1934219948283a3566c85041cf8aba081a08ec0810df204720e4c5ab135217d20e3c34100163c220cac77f0ef21dcc2d781090a8e103c326843d037e06543578db3034a48d415d41958a56011c084877f087a06fc8b681c9038e06520e4c0250b5e1dcc3bc877f0d5a135c9218fbd2a4e1c4a0e3c0470ee61de408485470c9a16bc2958c4506ce4a8410b41958ee60424326840f05721dcc3bc81090a8e16bc326840f15064db43bf843d22ce45b4023852b034a0a94369930106c20d2c21a84d7229a45ca084c1090efe10f48b381bf0d261aa43d780250c9a3e24239916f26da06549178a10832b1dfc21e9167004a1aa43b984d10f5e115c2958d0102131dfc21e9167037e1aa43d780250b5e1dcc30f80470a560804051864d037a063431b84d108e61ecc15586831ab613544ac81171d9a280a023c6d502121dcc01280470c6623342074047821200943b987cb008e25fc2a341218646405413b9090808f042401287730efe1b3c36a86d70f96069442680470c9a0ae2023c7af034a00947de883d0a56080432680cd2b4a4eb48b68125032a4f2c0c8804f008e04847668959157906ee0128660834b0a5400f8830832b004c6494153854209b2084c7cb021214cc9894109821256940a981090f961b5c4f885330f0e356c4a98bee82a7054c005410982a6065400581b1035a042408687e6821306c402586d721421c9c04082bf02123cba0cac1950e0e054c0058113037506560ca8153004a1b3c36a81a5001606ec2328d7d10623f620ddc91101020afa0d2c19502a6002c08685331312266a0cac0250daa0a2c5ef857f0a6611120a9c7290e321f2c01286cf0daa1b5c0ca81a50102054c418874920ae06ae1ae82271fb106960ca8d7d0e32009436786d50dae1f2c41885470e921dd40df8db313e2386c1ae41958e32009436786d50dae1f2c06b81a51062151c3a4835d0eea089c0ca41a581ae1b5c0d289f105263d5c13941a581ae56920cac1bf22da36cc1a1415382a61ca43ba86d71afa065415e8081037e27c498b41958dae080406591e1262d054e3e593cc800f001c1d14145800e22fa0a1cd531fa104862328cf71e86495a08dc45303e104569168d7f16263efa07ec7c903924ff2052c0a5176629f428a8bac814b4a9453d8bae81031a4c3e88465004a1b3c36b86d50cc2029439587191cfa4c843a781150102012c12f89f127824f2c0d891bd08b603f479783eb05463faa040c4650daa00943678661014a1c6408a86d71cfa1cac990811b03ce) (ReplayFast.packedGroup 6 0x11942e8447d804a42ba1d6cb4d057d085610a8fba84d70eb43ed4213842609aa23dcfd50a8d11e60cd84fe88ef1e7425344738f523f320c5c18d0315114e1a29154817b079c05e444f9f9237aa226c025205511161759036886328fc786441983ce2a9a20bcc5f138d105615082710e9a151a207c64d0016032c933916722da2bdc3c144098f8a24b21f9c04f02a10e165798b09070a2bb213ccf6704f242921a8cae304a50ce630a86190f550c26300897c86031f4c6d24019a0ee314c1f08338800b1b5400c400388ba4862000c3f3254200dc6ad92a10812000479280351c9500062048449254200dc002803500023c6c34f841f08663c6478f8491000500060029185006a10241f98449254200dc0008f1d086a107c1a88f231e323c5c3008308800b102422492a1006e38cc2d28435083e10cc7248e3f1c8a00143b491a911960c048da440980624a8401d8e7907e611242048e750b2e00dc7e784331cee39cc3b4841f1cde2a9455a4409a80a00da001c0030002136c23e9195081100de01b88431cd600c478a440d8aea160437a8aee880f022c1008f2e87e74a848af40399e063c5401c8f7283131be41698189281e0ab47309224805700ac3e586d70f4e171c49043ef8df2230a1f3c4d500e10f8e7a1848a825b4d2c09643df84ee031c7434277900209da059c0ff090e02ca13bcf3504ee3c4a1eec17927310f662aa8070878f0a14790434f8e4e0d3c1e38ee687af17248d843cb95c611ca174c77305d10f0e0eb81e722da05421e0c4d700e10ef60458c0900910ebea1b895d14e10ea64fc809f81160122038c07125423ad2038c071075243ac04f869914090ea62ec807128690e8e82d88eb28690e7e59b9010872b43544cc8e02870f4a8485043739792119a1b0c6811cd10d5626589968083010c611403f808200fc711433fa8660dd219ad21513510cce232870a85cb049c1899372821b04344bc413182624dda170c2e10d6e0b92006c2eb001a3a92191c03f050a0c2c6c9431184f65242173d32f06cd0b361738480859325bc4d38adc84cf32ac18f4251898a13040b5923a820f567462b4091848e4032024c049012210e47d040918092024421d8f0081230c447b88323009202442108f9681231a640128601012201240838f9a81233dc45ab8ea50751012618883331f2a024402482511e02099c7b88bf7037e290c11c8c991efe55b414940919ee23e7c950809080930ccc7ca82511e0201247c98267059219d434986991f423e7c16683f922c23942166cc170cba18041668f9686673dc40248f931f3a09447808267066619d434986991f423e7c1f9874710ba47c43b7862c86670944780826700920c447c98f7107ea3f7412382391f3e3dfc47585ab1d4901267b880490d320cca024cf9f00920242199c5ad11d64f1c4d842679ee20a1c1338fa08647091c7cf4251887a09447b88f9b02923e7c04887070cb9094621b8f931ee2010c7ce8fa116ae0944666886286234a847284309a3422f8a174c7790a8d099e13c80c71f15012608b80490cb903f609d851101f900de01e8037008638ca0f4c1e905fe0c420f4ce69061239320e3cecd20bd025e01281c72356025c01041c7804a1a3c7f14109838e36dc0e386470c6e19040848047068a3454051802525c652044758fd8838f04240b7c5330257011c3c44109868a345447f90730a660094a8881090256241441c93ad018645b40df926d067e071c18b82bf0c6a569a084d31d021208c20abc7750ef6151a095c01100364264461411d82be07ec03c844c812f239c319863d0b02025c97140d991f618c200fc66b0cde0a5400f89431e2216bc8bc40c7851a028c1da40999cb2491c770408196b23912037cab308cd017ea0c896080bb1714232805d0226017c0ab8f3b01021ea43d081172936087c96081c915322af45008acb00fa384202fc0810cc9017622e8113211e118c02e925d08ca055c2b285c52936039c037846501ce1714a4d85650bb24edc79f8aa90f52194423294950c524de46398ae100be2b1a037c7a908ca0bac8b193b71d4a2a449bc806e8103117402e405fa84e3394562405d88ca0ab4878405b95562cac3128b28808b56543568166805b011434987d1004a10dc016869900b6458402e872b00be3b3436c86d10cc239f4040840d1322031a040c9b715790176016916100b9017e0228437005a1a6402d916101021cac76694f680b71194044802d00b6017602f889e80b71a64022843708761094016868b0132264434987d100ba16d402d80c71c2a058a02dc6930fa2119401285b506b635f455d899b28ba07840ec80f900b61acc1748c7b1c01017602284370876109401686991afa1a2c04c89910d261f4401285b50f02017406c8abb28ba1c0a06cc0250d66164406382670f71017634980250b6a35f406c81e7053e03e47c8805c81b31a4c3e884650b6a26444cd92f5018f00943d3875920ad026602284370876109401686990d161f4434980250b6a35f414e8abb0132337c1ad8d4916621c0a04cc7d10d321a4c21b802d0b6a1094022843b08c211943458d7d053a2aec39a8547054600941ae809907421acc85380c703e2073c06980c31956453a063c789025601a40f4816f12ca12e42258c5f0f162b0204cc05b063e006c03480d880a71cac766402d8fa2))) (q (ReplayFast.packedGroup 6 0x394225812105a244ac92a40398b560524390871519ea1f8c0e487512582013415e80bf01ee45bc8468113052610d423185350896271c01c911281ef162c0a481d0817f162c38a93bd0292013439085ab0bb24a8467a88eb0bea072496080e721420ecc1a085c903be05a40b281e1073e1b5c16983170eba0af405f8deb00a20fbc07b80e5088b18fca16883f088a50f21cfc58b0b5623ac2fa83b30e42072465a87512b55078638a858b0b5623ac1a0816502d20ecc0a492a121421c840e493bd009a078465a8371057a10d429c41e19ab6162c0a492a121421c840e4804d09c64a5c0098435260a05f2026c7150e42162c0a485ab009a07843d18ae3254223ac2fa92c121421cf41d983410b92075c0f382ab04b632d436b875d08ee0dca0f0c1a5054a52ea026c58b02924a8485085ab11d633d41cf825b0556078417e858b02924284487916f04b616ac4e78c871f1e013429ec43505250e7e2c58149254216ac2fa85c90e7a23ac390853d196a1b5c19a839f05fb162c17e453d8b16052495085ab0e7a23ac17e85ab0bea1724390814908a61b5c19a839f873e309c1b9453b8b42449229cc0bf052514de1458f36872b0e5402445198cae1462291c65723b24b3a01fc03f1ee5146e98e87b08a331f1433f42fd80e216ac17e4517a3ee215c09481148a1f16a428785770a2e4b4c00d869904e605f228bc5a9053a0a4c21d87888a1f172c3a885a90aee2a643cd85f885c70ab417145078aae081a27fc5810b0e15e46b68c3889eb1a8c9a744c383fe3f1c8b58e8e881f14cca968047081d0f761ee8499938e276a222c1fd0fdd0f76511869901fe11141ee8466888b1a645c185d908b22d945b9865701c6288c261811d1e162df43fb87fd0996220c4708be523120f345c3951503ae325a221c78d0f2a19fa1eec0ff0d320afc22c93c30d3209d403b92a10bb20f741a292ef250a2e0c5c08b650f92327c9cc83cd116a0dcc4388a4d07fe133c4728e7087bb2e0c5118b810f920f745b2443fa8d2290a1ebc4430b6210fc05942b5896a0ad214ac7310fa9095e0668784835b456c77b83f7226902a62a180a9076906ae1518430816735640df40a988ca399c21c8465014602cc7ec80a903560d946be8227035a118c1a294271be62ceca428eff248906b6197802501460de4796846309ae474a0d5c2570152119405180b31fb24a841ad9175052a06ac7d192dd1c2a35a421a8ecc83571194059829501463f6412b835b01524a842328c43004a271c1eb858129ea26143a881ab1c2e51420d5c9c7014606ac0d643d78f3a1e9c01282331b3e10a42d8831f29b6317a14ac64f1cf9095e23280a301663f641ae833704ae0ba450a425784ae119405180b31fb20d7419780a92215095e054808a819b0e0c3a88a64815308040668439246202a438184650152182c93492a108724eb40c880cd037e10d418c89c70357495c30740a9819a35f40798439037e028c21180a908ca02cc7ec8025032a191c0d59145045208947bc8364835735f41b381ab1ef102ce1eb846301461ea49bc819f1afa0a94a408295254217ec0668423087210d47988e35006e4b4405982a904ae1fcc2b1860710463fd4561821887af52046be82a52542028c089843923ad0f2e6f684451482250a171cdb702de365c3c487510a5a020c073843b00de10cc1eb83cb05260a743eb8fd705c6111404584531f322c6a002c773000905be26c85b902dd0d7e1af82870931029e4f4807d00f626d2050c0a1014e115a278d1bb22ea314c83591c280730bac32683bb227609d41468e370d9600e4783831b15ea208c3f984f127fe536424e93e9213d13c64c68489195641ac3bb44eb862a297a26fc4ed11810fd61fa8d211d4d0fd61fa83f92171136e212845682ab09440aa44d98c8205ba266c64d056d130e5c28b65127e288a260c6f30b1e15e42c091ab0e92520470544b98de61aea20bc5af1d210f2e25a954527710f166698bdf136d0cae72684a11cf10b8e31482e2864b1f2c39b89430dea00946b642b587d20fac2c09544854f172493c4231846210e40104267a20609141218e46842b180c1e2420d906a3f82096c12d07c506d63a184d8835b11944068fd907963a14133841682370ad40e68948821b073415a40f991fe0d9403840c38626049c29b8214813b044c06b804b087a03e40da80c3036206b4086819f0ade083404e82a702c5030e06180f9004a06b40d8804b043e1c74192878f0cfa046c6af4325843e00b407c81b5274606b40d8846719aa035c2128d551af908364db83251dde39c47758ea304b23a4a07cc0f9041a00b4269420d8226035c15f40f9804a012c07c80c30cf903e606b81ad0362012c0f880f902520cac6be40f9809606c404d80f9004a08346a184d6841b012c0d6856f0362026c012889b03e25664167835c81f3012c265856f1346035c0618025035a06c4025867d228a07c46a780f9041912a665f8ec2894f44ec149449791e200dc2fd8e35020e41fa13dc9a119dd09e665b827904f60a1c79e42ff940e0bfc48d4493851212a2243c7510876462a241c8571f9e27ba239c0791e164cb41ff437797ce0dda002c7cb00090f2e3bc83ca801f077c007441b8f3a11ca0c5c1df03150c0e1818f8c817b075c05e4039883600e215cc043057112063438fe688ff) (q (ReplayFast.packedGroup 6 0x3892090c031086610dc08b80ff1f5a07843b781a9016e1fc4428839a810310d421b8433037e00a42318465007223dc3c4832124524f645768b2109c2283a03fc4370a7900be73980811db100a622e807f00520174a02858b0666441c3d5871d005e0944694835d29b60c7a017c07f0052162c34a9297002a501402e84331ec627bc4e340298052013c21a8437086600bc0088117044231c40b1402f8052013c03f8433086e107c21a846501fe00bc175835b037e3c1c53f8eca805f048401483c900fe117423281c5005e1b8439282ad1d2100be13a8029005e00c421b841f022e03fc3af948f029e46d446887f317fa09220e2c029009e10cc21b81c51ad5053e0a79022838b048401483c91d5e01fc018843708ba0d9c39281c5010e1b3c8238a81074e35f20e2c4650dca3a449fb8ae2824301fc090835d0052013c0e282f9065e471a097d1c3208e05b450441218052013c2198435086e0884014804f086a10dc03f8119063e02cc1ad8293055a04bc7a291c68167045c14f40298166271c8c8857500fe045c97b8433083e117494a802906b604841e881628243045c22e841f086601fc97b9191138e4a5401482eb0af200c421b843501fe3d545058ecb02422d2c2489070805315e42ba835d0df20b347aa89ef279600a420380f3233d0b368e19047268e4e32059c07f086e107c21a846501fe02cc1b3414f829e44f2124ce431e3a091c7b041c5886e107c21a811701fe3b2c0e28e43048e3c720e2c435086e107c07f8ecb08ba045c0e28b17203a07768078162838b00c420f811701fe2d640a7c2471dad048689f903516b23d92059c2eb224101fe038807f022e1cf40908011045a02ca090c07f11fe273c94b8ade8167045c82d407f8866107c22e84650dd201fc05985ad241634cc0ef81d703ce00e404184fd029e013c09089c6829f4a5c059c117214201fc39d8d5b0df2118c22e86e9180648942198437083e10d40858119182a507c27b80b31976112c08b84331f5902ce60a873b1ab6369c0f886af1a160b3456f84b1153d01fe23285f9086e107c21a846501fe4b1c82f90730bce0bac76540579c3a381457d403180620d1421a811708ca285c0188435022e401408b8435006209141248e768063119401887052012119401887050bf210d423184d722a500c61ed839f086e107c21a811708ca03fc059907f00623be47248e771dba024c02b81dd05d6332c754405784ea34ac4434031822e10d4059845d20fe403c1cf8433086e107c07f81c500620fbc81e9027207240842ca8093029e16f402b83f708c603fc3f587ed10ca1f742b88be30bd601fc32b947f16d50fbe21a841f0166091c8a0839f22ba10dc0e2811720fe03fc1f78d7d04ea347c3f98823085d0fbe156829d209e0fc20e2cf23048e3daa059c437086a045c232920b01663c8c72482391e6502ce1cf85ad083e10d408b80ff01663bf473b8edd0b4a024c6ac81c51cbd02ce0598465241610cc21a83ef207208e483e40b38b5a10cc21b80b287e3439c55e43ef886a0e7c232920b0a3e0e7c21984350f1206a43b68a7687b710d408b846507b6285c87a43db822e10d4587439f886a045c1cf8ebb007228cc87a439f88ca11042318dff086a045c81943778cae196458540458dee01121a4cd4d162d0ce6277848a86273ecc01c88f085b74e4437c803927490b46a4683b7050e295a164c2db0f6d0a7e71d8366835f11945638a0112722b1200fc37f053e08046be80f30592044c168900f1ac206340d781910626017426b801f1286356c07b4313853e08046be811301e60b446b08191031e06bc0c6900f08ca3f6483483db0aee356407b42d188ba0a7a164c29f040235f4079837f08ba133c25e81f10322063455680a90f0606cc25a84d7013a1c2469b900f05ca0bac18980f7083e35642bb937f1e7e2af450082c900fa0b4207bc44701ee4a6a172c73101520d749b99370853f0afc6be86750672423c04e80a91a6e067c17291672b320a7c2198f3f092d0b961bf868b10da0ce4847809d0152135ca2d84cf096a12f40b78be91a6e06cc22d900f133618641a4841f05ca33bc16782a90f5a0b221a4cdcd0fc63cda19ccd37057e227c22d900e863701e426142d3809e259a14cc3c30ec509f62328b9e812343dc0488ebc83c74a84756920103c6511a133c64f0b5e127a0f0c26704f9074688e82af1f9507269958489063905a619c827082cb52f44514121980227ba07bc61b112d03961a48a60819f29544fd835714e900e610f8699007102fe4268748809b27f409d813f14b500e602682bd01ee1c5439085ab0bb200e42318cf50392039c22e80bf05d2048430640bf8b56013407b80bf057a00e42fa80e70e42072406780e502d2162c94b8df702c905a61f8929682cb356c18d95aa81cb013415e85ab01ee00e42fa845d0e42072423180cf0bb203942238775066a0486236844481cb00e402682bd01ee03260678d25052500e639085ab0bea07243a895ab0e4207243a885ab0bea172438a8cf50fc6013415e8117017e03dc2c58149007211fc14583710636356c231845d1a8a111c29a80c91f0a01c2064c19328bd00e602682bd08ba1c8438a85ab19ea1f8c2fa85c9029201147b782eb03921d44960804d057a045c07b82750b1600e43b8829906ee032414984350872) (ReplayFast.packedGroup 6 0x477c3008d131092222446b817f03060ca419684f50cfd00ce2318a270052118c5cc85e5022e11942fc8b6b00fa446a014c46308ca2e5a00fc01f0006118ca70401f8066000c014839308ca29cc312801e806709f40018463284e1194a638553116e23745b885e712c2195c22e8b7a80532b2c0018a4308ca2b1c289845d157a2afc2f381e4803f118ca13845d003e00a41c98e0516f500a67028abe803f381453540038052007c08981930006015408b90a1032608040068465158e0fc455e85e702163ae401c80e7138e3a7c0988db08007045c850846308ca028c26b827700062b1c1f88abd0ec24d72017c465143e288451485e70cae017a00fc01f005208040068463022e044c6f59383032244e44e3802f211e37fc484402f8152009c52381c30132162c12383c707e1007e05480290402003408b809d004a052c0a680ef1afa00bc00f81bd1d8206440c680f6803f00bc00f80291afa0534012814b01de04d4054819308c606cc0ad80330d4a099407a83c5035d00ce0a68025029603bc0d9815b003e00a408b809d1afa271c18c81350152064c100800d06ca00cc03582d11436106c1508aea80d7118c0d74033805e007c8e3402f803e00a46be89c7029a00940a580ef026a02a40c98201001a118c80c8a1b005e06cc0ad81ae805f0c640a6809d037a0d4c42b8191044a08a464d83d106c9007e2328029022e02746be89c7063205340a58025015208040068463211e16d400f82a5005e1e241a9860f052a08a4137402f829a00940a580ef005d007e0148117013a007c0a68025029603bc100802f1d8100a60468117001a064c0148033144601ac068891a80d7032c035840f011a37ac0c88201022e0ab400680b28053032c03581bf081e02346f581911912045c1008181055a00345b280290167129c05d81b711da448a014c19302160804156846300e200a4ab58d4b056208bc2c083388067064c065806b037e10e4210808d1bd6064408b8201055a09d40cf800d08ca03fc03e80b30bc2179c5c19009017601248e68dbd1d6200cc3d240bb8302129c89c81b71eae2422059c2eb1df2391c76d8b591ce90236065806b19124234075402f805e06ca035c00d0196045c046803908ca17e405980f301760804156818f0b1a48c4085883301ce01ac1ee40bb894e020c9bc406b804a09d41758261228a3244035924321fa295c254893b017503ce059808d0586032c10082ad01d6077c8b6858d0a52119496080e700ba045c3ae8fa320b503ae23292c1022e003406591c104020ab42278c5b0316526c0be40b388ca023496080e7058617e402e80250216032c100802f0c62113c4198a4e811b009408580cb04020ab423180b3011a03ac26b802f17d21cc42278833067d03ae04680b3001a045c146810b04020ab407581b3001e058a075c0cb040203ca046c0b301d60232079d23107c903ae08b828d004a003406591c1021608040c082ad005e20cc7e283e48167009408b800d0196470423184a70166135c01784cf089e06440c68025022e4adc6a180d1aad6398a059c00d0196129c046c117286901fe48d8277157900c640680031c2a0034054912f00fe30dc4e3835b0e661f2c36b8117021604642188909026a046408980a9068a118c08b84cf05623dd40ad82ad006101fe40680031c2a1d443a780a9138e1c7c006912f0e661f2c36b8463022e042c08c8025086234f47a58f8122521c246b095a723320672001c7cb101a1b5c2318465046223242a380e70e9e133c08581191e8e1f2c40686d70462151c3a880030c5101560c98e86805f053423184cf0cfa02340b684bd05d6067c09a8465005e23dc054834502b60464089800d022e03fc02a8275055a003c478907f1c6a03ac503820f294d01560898463022e00c63d681ae805f118c0a684cf09ae044c017805d007218c40b683c31fae10847ff89ec805f118c267816d029a044c08b83c3084227b473181df02320a747a24029822e398a006c46308ba10d421b8433005200346ad804f1ab2135c267810b02320fcc40b95a70786101c2be85790aee11940f88191031a04c43ae8d43201e2d0c00f8629055a509470a401788ca07d45bb8b791dfe2d8a006c029086e10d408b800d005e01540a487b5001a00bc02a80170052118c26b872325ee004c2d98275006230f457186190dca4744138403184ea27fa00bc4630052135c3918be925ee005c00985b304ea00c421b89270d9e3c3c109875101a20694a104055805e003413a8433086e10d40df83210f122992017c00d04ea35f408b8437086600c4014800d211e118c6ff80b30e62046407989c706be10c415082a528d5003602a82ad00aa00bc1758029086e10d4085811900fe0484059835d0e62074c1498f050019048603f8ea5005d01fe08c810b005e0bac014845d08c637fc97b834f0022133c03f8081a0ee05b479381f080ff045c7ad405588ca2b1c1dd8463157a28042f3807d07fe21cc45b8ac503fa4b92017c02f086610dc08b81bf14860fc4718402f886a10dc21982ad037e01fc12780290062107c231811708ca03fc04081211bfe1e240a78b6d285a28a495f807d00aa00ba0a7c433086a1e242319427006211741dd8465029e531c2a988b5116222dc43891df11ba40fc2f383ff165e01f4506414f8f122dac5cd85e70ede))))) (q (q (q (ReplayFast.packedGroup 6 0x56c0ba4017810e00ac3e580030052005c28080cd0f0d005e04e8087002e01740fe802b0ebe00a40018551116a22c444a91df110603341c0838d004a365c7a78a6d0d7a21341048c09094a29ac02b8a5325da05c4683409d88ca3fbc01580870f9601740148465008e2d3c1c08b54811b00ac095808788ca021c5ce9101116a23cc00191fd002e02345c5832717050236015808d08ba000c91a8367023d02362328fee810f005c0fe802b0006118c97288b51016021c03e808d068a04241ab80cf08ba04e40b9815f09ae1ba45c6408d810e01f40fe87c900063bfc2988dd6810f07f497288b711ba119422e8b6f16c6402428c407f89ae3b3200bc1fd08ca01fc043845d002e195c80487ee810f2e7405a8b4080ff000c1ae805d005601fc01587cb0052000c1de8201008e2d3c089810b1d2a09dc18180470f962d3c0a987090f0627c49e5802108f61054982407f82120e34072406ba356011c1de405d80064d1455e8465158e07f497288b5104e1f2487385e7049a0c2c6eb402b8056064c0018a648057000c0158a6480b7111c8b68119021600a4419922f143500c65b28cd916e100ae08c810b022600ac001846308ca1c0c9458833026a056c035838f145a2e6c49c8b9e8057044c0018465005600c4667805b0052045c03e8ad08063000c2318b1f08ba000c2318f5f08ca2fac590402b80062aa2014c0a9005201740018031005630fc6c080a302160464232926908ba118c39d84cf010241bc1bc870280bb10e422e8031005604640858113015200a4001800d08c6045c156863b0c9600944668055139e398c7d6956b045a246c00881250149015604084cf0e7610348d68aee8067246c58b403188ca19341ea86370c9a191c22e80290f9600ac08c810b022602a40518003001a118c08b862f1bc2133c3b986cf09a202044e7807e8057042c051846500ba16a447582ab005619346be402b887200e40518003001a00ac0458a5c8057108c02e81190216044c0148463005618c4968803100663d1c600879f22da131a019c05d0052118c0858119005618c401c8483138d00c62328c98805700e405484650f4e1e7404184cf086202f464c84c8805302a40018463003f135c003d07300e1000e2318117000e203400f86d7000602a44938025214203e431c85048007000c1568113003e00ac2ee858b000e021c36b845d252600ca001c01f0056162c01480070dae000c0068463022e1194493900922a63f0408983c7087e124c6e4402b800e007c2318927000e007c36b800d022e11942fc80548053001c00f86d7022e119418c80290bf250d2014c029000d007e0018463022e119400f8345022600c401585f9211e0d6c0468a4314022adc1f8815d1b8206ba046c007003e02a4232802b0bf2366c3a8835b0062423c9608025101a13fc089878900423cfc0b485e90232004c2ff864325ae11741284031803e02a408980070232042c156829300421e244068465005617e49608fa311ee0d6c3a8841b08ba0552015c01f0152044c003802b004200cc0188b0c80670bac231846501fe135c890402b800e007c05484210f11007e015801f001a045c23285f90066015603888ff20be3b3422e90768067118c015801f09ad00ae0038117214200a601894cc803f001c01884c10056001c01895a2800f007c1568029000600cc003808d0f92118ca1380550a9e22d445b88f311ba118c04e8b07165e2dba04ec5e5058e1e5c498405588c6509c232845d00aa402428983770fdd02360038029000623fc0468fa512aa0bc2046c003005200cc003801f08c6509c3e482750a9e22dc46e808d20c60d645838ba10716027426e408d941a10245154007800e000c2319427006600a404680b308ba015428986590f92153c67288b1047e179c8ef8d8516c502ce51684e116e1027632c83690f92153c67288b1047e179c8ef889d0536361414b81cb049e242c63992c916d102360038345000600a45298b09141a0d34578838b15e62abc4aa8aff160215ec4e34007800600cc014800700aa144c2888b86800f00a401987c90006118ca13854f116e237402a809d143e2be45b2808d0cb203f480f835b0df206840e68006813b1f245978a0d138e01f498f408d8f92118ca13854f116e237445891df116a202c0468b3915f2424c22e8b62811b2cbc5068ce915e1017e2708b0880ab27ec52984e114d100ce014800308ca531c02f8055006601f4539931f1705015602a800308c6007c1a288df08ca50b40c48aaf099d017e2328b6c80ab117401484650a92000c0068463022e509c9638b9f160a29cc5bb85130cbe03b468283cd00aa17e448d8b6c80ab00a400f846500662e7488088b123be2ddc0548b051a0e093c0be403388ca28a2014c45d0052118c5cd87c1144e000c5388033003e2dd432b80550c3e2dac2f3807d0cee236c46b887123be4ac45c4805f055a21da02fcd0d07162d4a02ac46316ea00a45cd87c1144e00cc00f82ad160601541a294a316d6179c03e88b911b6235c43891df2562361428e8b8880ab118c5ba8b030226289c175811700aa017c75d807d16d5017e07687c108c6289c08b80ff16d6179c03e88b90a4638e446d8b592b5101562318b75160603b432b87c1131e289c4c5800314e2509c006835b06262cfc43b81ef02ba4cc410e88371076) (ReplayFast.packedGroup 6 0x287c03b80cf16de1364068cb710f86116c43f8b62819f184488040cd80060ebc4eb8a1f00ee03348fa845b16c5033650f8a6916d6000c4eb87f90ff6202c45b91eb22022dc45b786991ea205dc58b40cb83f6287a064c03904d102f6231852d1b0502ee3498459120502e60548e62816b112c29a82a8816709cc011919928c9029e7e98320814b30f419040a38006029a04ec6f108cd023607888f4810f41cc4e7922513790206138899a80db1f6402a88210ada1b9a035c60922660fe46f7405f9a22443a02ec0a92141016e176804906160bd47fb40318046004c640825d057d00ae14380b8804f000c15e4017804e4a841b387331211002e25b8f62800f4a8400580171f0600bc12392ab0062001c0159239053a2152015ce85000f016c02e833700560a9400393c280bb016c01392392a420a9400e802b105a3d8a018d175002e00bc12392ab00623a1402dc72f06cd00c62ea8d192ada41e40368da122ea47bc8dd802f004e04542a3841b1d0a0be4054880322ae04441568f0f28a900bea448ec28057009c08a86b10a8e13b4633400b805608e4017800b0062015e9508ec280ab0a143b5853a806308ec11c92a1211e3b1a005c21b001500be015823b0472086c005802f25420e64106402fa11e4a84a44402b805e005c950802b048200c484790168063005c950802b0482086c018908f041900c600b92a100560904250908f1ef500be948804880533d8c14784b709bd005e16590128017002c01492a1002e00ac11b8e7f0942393a015c32b1cd5005e014801720d900a6121823d1aad005e195800d846e3a22005c049001a0224005400d8092045c005d1370942256a001c00708c6135c001810b0232005c22e802b00aa044c0058029001a118c017808b052611b475584470366056c02b8b1700622daa02bc007005600bc0858003011600340898029002e11b41498eab088e06cc25e805b06ba046422e8055022e246c7d580390e5a45dc1e58056805f005c001805b06ba00ac085811908ba015415681130016118c232804900ba42345178845275e00bc1c2813f09c22c8202ec00300b60d74015810b0232117402a83bc80b7001c01580030216046422e8113001600a4006846308ca05b404081f1052a016c02e81470336065c309939480bb002c003846508c6000c08c810b005611740408295002e0ab4089908d12be4e0c7a683e321f5016e0f889f10e12022c0d9819105c901561a28081139d00ae3f28007800e00ac2368016800f015400b82ad00b6001c01c811705b9016e0038039001a045c02d8ecd000e002c00195ab08ba0fa202dc05500062c440384055800e00e400b82ad0016000c08b80552b564f2c8cf816280ab117400b80030056001c156800b08ca4234ad580e90ce630ba026cc6d095500ae0038039002e002c001800d022e00acab5810e8057001c01c91c6800f015408c810b002e0ab4003800f000655ac08b800d009a3b3401580290226002c2ee93d9106606cc1f24055809a471a003c003000e013600b82ad000611942fc804d00aa0d144e784530df2398202ac04d002e000c156805512d60d740384057802e0ab4005800308c6119450c8b3300be2cd202ac04d08ca005c2fc8705022e044c0068003006e0ab413a802900e20d7438e8a87069235bca248e99168a1a8417d876b0d910136232801701ce000c01581190216044c0148e0f1ed2342c0f8833100e2046400b8003022600a423280e702163da468582ad0b1a045c2f6402b8056005c15681190216000c232804d00e2001c4e7909501ce3ba2026c02b0232042c089800b00060d7422e812f1802122447e40078e76001a017cb2d2516488a015c00b002e000c006802700564234596402b801a009c00192230017000c0058367002e0ab43e58017005200ac21087870ea20322015c0250056002c38c86cf0daa00bc0ab86690056011c001808b0016302438c81570e561b3c2c5875f002e09d4014800d022e149ca3b8e551cb23ea47e183091f6900be014800d0226111a005c003005e41cc00b800b00060ef2017c02b0d9e1b5401781a50f5e000c231810b023200e403589cf277a213402a402f80561b3c3e5800308c6042c08c8039005e151c3a88f6900d6273c25f8c02805f1be438b89cf00e100ae0158003139e00a4010802b068a000c231802f0f960ee439c84cf08ba047a017c02b000641ca015c45d002e54b4001802901161e2428093b70056003408b810b02320ef41b382e70772106c5ed8b5d005e01f4a56402b8006118c026802b08c6000c026802906ce0ee48e7404daa5a005a015c08b0092013451c401788c6005c562802b0052003402b81130a66016a02bc00308c6005c7fe8b1e802f00ac00180171402283c02b805d071a27ea02ec5331da1015e00180170b7e1194514845d1442195c50f87c9140200ac014800d022e022c2999235243a111c91788e112c2176466d4017800611940fe801716422aa43e4805714aa2c6c0458c091f8e22cc408851108ca000c59087c9001a045c22e8b171632195ca948e050bb249dc72a81cb270d015e015810b021208042328003002e2c843e481fd16363f1c45a880b00ba140c58e819112be07c409a805680bb000c00b802b02262aa4014800d0a6648d4223922f04f1005e01580170a6600a4046801680af)) (q (ReplayFast.packedGroup 6 0x45b491882e10d663d34152921e800b016c054843d000a054c1ef8aa882a708f402d843502ce00145fd805d0292156c21e843901521c5c13481530c9a2f74ad583e92542087448d8eb31d6e3ab42478b2682a716bc34980a9046a0f7c0ca83a8800b01740b38693047a156c0a980050c9a094c20b8ae3054a114a002c05d0e2e2f840a485af0d2608d4002813882a71a4c02d80a903e2054a0b3c05d047a156c0548183036e192c31d816703c6134c0f8c4bf0695078e054805d086a10e402d81e3056a1edc58d41e380b610d40db8275015208f40c18b1705ae10f421c891b1cf63d0436393a900922a5c4028822836f060c34984350846017411e855b087a10e402d80a903c649a411d830104d2360474681b71eaa07c41a394a509e61b1c27d423b80ba02a426984bf06962aa421e81f1815205620f1c05d047a156c21c81e28307017411e855b0d2610e40c1876103c714ac12b418380b610e421a81e30c7616a434980a911d6060c4e741e380ba02a458d87b7162e3b3c66286c721a6436424d81e282b3031c13b41539646417c8fe81531632195c07184b3127e284a02dc0a922c60564054805a82b301740a4823d0ab610e421a80a90d8e4f2c0ac82ff03e2065404541f18b5e1a4c50a82531d221aac48093ae82d3073c0f8405d82d2017434982119932009c05d812e82d301740ef8693015205a47ef93a482d3301c02ec05d00c71a4c013405da54202a485081df086a02a402e828d02d2193403141698e763b3453184bf02d1077e34980eb0c9a1b8401c8693004e08442d7869319fa077c11d4211815226bc3e9835083bf017405484bf0b5e084431d81830676314c0eb81e70dc21a4c05481df007226bc0f641df8fa6077a108c05d0d2602a4528926904ba0eca0b4c34b00e1017602e89cf015201c202ec05d015209449c8825f192e18dc0b4824d03ae08441a0425f80ba02a4128939128c6093212ec69301d609240ad424d815209449c88435084610e422c86e9191e215c126425181520b6c603424d928e01c20efc4390abd017602e8693015208fc325824d11d634cc94181df03ae079c66a8c071f6207b2126d2a1015250d2120c0a9200d01769508693015216bc01c86af048233f436f9225135e26f402e815b04924a0c3248a63004d09261138026848302a432690a0847f02a41c3423d8d2604ba11dd475025d08e62c49518846f1a4c13342318846204a0b2c5d51aea059422540bb8ce203ec05d40058152191c00283248453069401342258f961e1a0f2c8091016227445a854f1736538c5384081a9060792020ca470102026201fc041057200fa03fc3150dae01fc01340ed87c23552040c24704723b7a001c0030101009601280ec8183000c060407f804a01fa067c003019d02ee00180ba813b000c04e4031800600c205fc025017d087600191568427000c2834005804a00120b7c00302dd04b6001812c8413009413d4207804a3a82100c0251f4d01be001806e83fb000c1b941f5800609b206cc02501b107be012825e839f000c0e741ed8006240a004c025001107960128fea83b7000ca2d4095800602520e2c0252289070e01281ec837b000c4cd41b780061eea0d9c025143906be00183ac8343009435a419d804a17ba0cbc025072d064e0128d42831f000c322418d800636320c5c0030769062601289ec8307009419e418180060dba0bfc003085505f601287b282ef000c6db41758006274a0b8c025074d05a60128f8882cf00946f04165804a34ea0afc02512e50576001895c82b7009449b4157804a23320aac0251099054e001944e829f0094334414d804a1bb209fc0250cf904e600182ba825f000c233412b8006081a092c003123104860018914823f000c4e641198006272208bc0031389045600189ca8227000c4ec4111800626e2087c00313ad042e00189e28213000c4e840ff800626ea07ec003136503e600189dc81ef000c4f040f580062792079c00313cd03c600189de81df23ac01c850e801b398c01c80ef1d7a003473c40efa0c20592064c0c912c503b62d793670cd20ba2075c003057d03a61d592371b2903363e890a1189e48941578306806710ec01940898b6a11f203fc36706ca484475040338d261e24232808900fe03b407580e90d2611948c5851b263a1d449be803908b600b48ff8461113e03bc06a80c50116227c80786930cea00cc9da80cd140e37c441582ff01e100ce7e8805b069600ca077cd391c0242841168d3f1f5d01fe8b0843701da1a6401683630f9a116c074869301de15d4a41918b08c21d44068807f07da0c1467d40ef81da00b43e6869329063fb2076c0e9004a1a4c17586d70db61b4c0768699062a116c230918b263a35f414584250e9e09d406a80c5254240940778f9106c903c615c831081df12b480784d702ce3b3424281da81db1b6c25680250dae03a43498d7d01aa03148c5931d0dda1a6422d846101da227c8078cb1045a01a426b95271d9a417c1f340ed86da1c1c33140eb81d2035c6be40e98d261f340748667086e00b4571802506ce121c18a86db2316146c98e87130a6e48441b240e9855e11840169161042d03961fa90b3215a0fdc74e40cf8c8a2b244e28a01073a033c56240d188c20336072800313ae2dac0668a1f021201dc06840e5819a000c4eb8b6b0196) (q (ReplayFast.packedGroup 6 0x3ac07780510516056c2248b5104ea3ecc0b780a900261d7c29684210256106c01083dc80a3504c0ad4041802e05bc04a801301521e242808d970e9a1d2c23a835b068a14b40208033008e014479f8abd022e28040bc854d16750146009801701520d6c23a8d970e961d340b78733008200cc02387cb08b61e2410993b7006240645a881d11ac20222023c2af01660a4a020c017002602a43c4852d099e1f2c01887331f0e05bc1098d970e9611d401380eb008219b40ad404183d60a8c06a81510c8500c600b8013006205bc0534031802602a486140219c823b2455a8ed51d7d005e009816f02ee365c3c48021276e1d443a5874d00824a8400b8083252a0674095835d01d6009c0778031086604bc21d80fb1ed2022c02881a0802f005c04080eb008e009a040c16f002605dc3c48d971b02084c00b808b0f962514020874b0ea200841ae8027099e26040b68b15079a2d74097893303a650ec8e78c9f141d005e0098177276e025c1ae80d101b21e240b7808b25421f2c4a28d970ea210cc6048e5508be005c5ed404780261ccc1714041817a004e01c815701f24a84043814f0daa1b5c3e58013008e0204912855f03ae05343d3820501d6009c1ae822706863fec02040818daa011c043801302ae03e40a786cf0dae1cac265820505b20e5422c8027139e41dc0b840478dae011c0ef800502aa30f2023c0870449004e00980f9025d004e02f80870d9e1b543e5815500261c5c61e80bf0ea2011c894808101420a7498240478026055461e805f01f21b540758293004e03eca098c3709b5004e02f80870f961e1c07c86d50ea2011c00984ad01d604e436a84ad00be07ac95081628027004c97b4047a44a1b540a6874f02ae03e4950814f0dae011c3e5812b004e0d744c982490081057e265812e81f3021c34987cb0f0e1d3c3a880330dae011c0af80f905260e0a0afc0870d261f2c3c387510dae011c97b80130706021c34987cb0f0e1d4401982af02710336066889e82b714b4097405b80b603c2043c6cf0daa021c0dd8228810f1dd43e587a3187a39f436b808700e1055e36b80470115053e36a86d7008e1f2c0ad8165029e29b45ed838d02ae2b020a7c6d70daa1b3c0a7800502b61f2ca6f804714da1b3c36a81a503762e0c57e86d702ca011c1c68bdb09322b0497e815f1701059636b8b1a82af26f42a383a504c6055a0afccc90b05056e3a886d7008e2f6a012c025000902fe36a80be817315dc05c400f83ae003a0a9c1d70831052e13a87ac82731dcc98b41078502041a099c3892a29049e740817482330bbc1b0411184fe096207cc6931b9902ee03c8690817315fc0f7406380f6044202fc6930422017c13a818a80bf03e495080b90c96018c02f81770d2602a421c8423025e3eb40b280bb004d03e60318177015203e411b81db1e5503e602f8a4301f207e40fb811881f305dc02f8a4b0d262b1c30f80f9159a2b3c5698ad50d86013207cc06302ee08dc02f8a4b0d26187c07c8add15ca2b9c57486c30872456a07ccac70bce4a9a031c0f90d26049c0b6823f051a18ec32581330072018c64c819682674a8407c812702da05ac0f38693017208cc2ea85cf03d9049e07c81272a4e131c37d815b047d049e95080a9024e4284054863b0c9613c2093c127054e0902093c6930152049c64c873a80c705dc6558062824f4a8409380390da202e4807825d0461017e09380f90152062c14682910c764a841eb80d3026604e405c815300be1ceca8a85d502bd017e07c818b051a0a4409383d72542034c0a98139017204cc0a5805f09760ac20a9c189085a45b202fc18b25420a440938139017218ec099814b02be173c391894f09761b44146817701f21a4c02f8ca722ce07b20a5c18b254204e405c81330c9618ec14681770d2602a40318d8126f2052c9c282492815052e0c5828d024e0f5c95080d3027202e405483210296054c09980f90d26064c209812e82a74434209900e827304cc093818b05220f5c95080d3015203e431d864b02fa0a340bb8693007223ac190806318d604e40b3842d22da054a0b3c0f903160a3414881270c76192c0be83d72542034c09980a900720c840bb80630d2623ac63581390312054e64c82b082730a64262842d031104ce0c580a9024e4a84325863b051a03e434984d7026604e401c88eb0446413209cc0a92542135ca1a4133931a11340cb85d50b9202e2093c1770031034e06991c081f303e405492a1099e428207cd2a10c96133c34980a90745018e054831d003300140c5806308b21a4c05487d5051a009c093864b0ce202ec00c947480c7062c002805d015203e495081331b02049c03180bb087217546ba823102b612e416f813907ae0b24596413981f202a40998d81031600140938063017617540ad805d1aea12e411882df028d049e34981268267062c34980050c9623ac093c027051a504a07cc0050d2603e4338802681f30174391835080b711ac07c400b8266002a002c00500ba1a4c02d8127087a49a421c823d0aba53e453241278d2604bc02d8005024e1abc2d78637249e1a4c327805d0b5e1f3c0e18c1f0271049e29587cf00ba155412b405b8522001402d8439037e108c21a864b0c9a34bc9118adb18bd016e21c800500ba049c349812f0aba156c325863b018e022c34980a929f2) (ReplayFast.packedGroup 6 0x3ca93803785662daa003c6990fa21cd437a86f300824a8422d904b1d9a1cecaad868b00521a4c01b82010b6a2d942fe834500521a4c33a80070186490ca4682d114ae305c7fc86c080831a2c3e8801700d22b8c2d986e500d2356c95080670d3210cc014869306b64bdc008816300820882034c01725421a642198461083e1f4494a87352ab61bcc985844b2371019e34c92a10199008e3e88ae300521a4c117822d0afe004400d801d00d206cc09989770915000e7ac83710c322d448e4802304aa0abc001402da01e0fac824801d00ce2fc41b8802c81133f843df820c80c701f40314087a0323cfa041c0290d2619d47778e431dae39c430093fa80db02ec562406582f2109a02ad34507e20032024d2f506cd00fe06f8104805b00a43498293037900a68b0869908b610dc01f802d00520d9406881dd1d9900fe016803588c2135a014c02d005100ce349800d20a20fc2014c461042e10dc014905f00521a64349889f282a281c17f8df1051620ac33a8243048a3b1c0218310805310dc157828b04ea227ca0a803500661a2434b803925a601b401f801d1f3200a40384033806a227ca0a828b04ea012444f941512360abc0198ee701a208ba01ac89f055e00cc34c80351dce015201ac89f282a0abc145803500ab467c06b8428806b246c13a889f001a00cc33a857f0b02173c2e980830036019411580d72006263463984db083a10ec3db803500a9020e025822d018a050a024c091009200fc250944680db3b3c01f4055801a1a4c866900b1f56382412390f9007243d201ad493077e433c8008545006a015201fc03f001a1a4c33a8ea5010601b48068e2f20023f943b5821480db19d4043806d219d021e99b86991225020e866900b1f564cda03cc0af0205017600b8a6480a30c5c0f98fae8077009c075829d1bb100960758d0f004d006626584592b1d00360068ead003210d475d40199cd2187c0068ead28da009471c803b0032014402482d30866107c74d8eb71d620bcc6c94051801a3ab4028800d1d5a0c8c20f8eb080a310cc75b4019803207a475e80251c7200ec30f946d001a3ab4219841f11b2312c7584019801a3ab40278ebd280a006475c80251c72187ca368dbb103e47c40068ead0b421dac20f91b51d61009600684371d59006617591a7023100360068ebb0872009475e800d1d763adc24d801905d610f4734815911c90066028800d00323aea028c00d02ee3aea012c00d1d7610f40068ebb00be017401283d91d6d00960128051001a3aec2d7805f093a123c02480711d660724265941a80bb38e4734800d1d76017c29584391d6e06a4141864d14850096028800d1d7616bc02e81c3003210e40098eb7004a123c3568eb280a3014475b800d08723aea028c051001a10f475d4051801a3aec06382fd1d72166471c8dc510c61fd401e82c51d1500361dd8051010e3adc30f8e6920a601e479c800c80a3021c75b8e6925c20a143b78051011a23947b68e8b061a19d488b800c80a3020c73482850096021c75b83bb0936123c0288ebd00e23acc17e8e6d0252246c06b91a31fb9021e21d808908423ac41dd861f010e3af40388e391cd201e422a889f08920272044c43b010e3af471c8d7110ba10848f88eb10c020daa043c3bb0d7a10ec03c800c81070eec73482851cd20124756808300f2483400640839cd23ab4024843b1d6e127418588e480a33ab404382fd1cc6020c24e848f009201c4759804b20ba1ab40a981b12622026c02840879d5a3af474f84a109360124a548eb6810710ec75b40798c3e01e433a80c1052603aa03cc61f1c72414c7568e6900f23a2c01e859f2ada020c316862b23f61d7c2b48ebd05fa3ae448d88c71fba1c1483340839d5a23444698861104a1d1c3ec945f1236052475e4079807a167c0838c330622067c1758141013d01460988c7703890106157822c800b00845908b170082047c0288a5503ee021c58b8b1b00a2295402080211642005c59185e3000a54a458f4005823e01e458b8017164601040108b210f8a178c0558449000a038c102852d088e10042914079962e047c04b80830a5a02240288a0f1812022c03c92a11cb5025e58b811f00a229540fb80211642021c020408981062c6c0288a5500821124002850b0a2a2c7415b8b24810f419459240839636014452a811f00422c8402080e3163e1f2428886ea81030f34951405180a20084590852b164a1f0408f8a0f03f601046248b1680a3283c08f8021164201040718b1f0f923f1c49488b680832c640208b1700422c842f3811f162e283c03c80211642005c59287c1129a2544028887311ba510422c8b1f0636374c11c867b07fe302401e80df01ba188c0cf870d026e0162028c11f00422c8400b8b250f8222dc9cc8459163d01068398b2300422c8408f8b17141e00c62f187c50056238c47c951d28f100ae3ff880f1e1607349b2402188b62c6458b8461141e047c03c8b1f004221fc08f40218f8e1f0c5918b25002f004c00b8021012e05dc6d580eb05c6009a010c01301521e246cb874d0e96005c23a92a100620bac382875f02de010494a819d004e03ac13a80ef00a22d4414580370042028c29684210256106c52b83b7291a4b0c015856d0d9244fa010c0310152005c95080131b2e1e2423a874b0e9a01040ce8027252a)))) (q (q (ReplayFast.packedGroup 6 0x3bb2003c459008201f400f800709960182003c021006e4a84048802308b20104290807d00f6002400e806f010600d41018191003e132c0168007043e1b0c0068efb155a528200fc021006e047400f40838a2a04ec7798e5b043e052402a940501064522048c06f006e01f403d8009003a14249508091043e018477694071de5024603e8021006e024400f811d08b20102048c07d00424a84004801d0a1200dc03d84cb1dd603241a2802708d201f4004801d006e00ac452899728ce00d2013c4cb2542470c219835d01320c642544025804a009a046c1fb1fd2565a044c49901fe4f8c084407f880206e4292820880e704dc386407180e600fa036ce5d1d8e128477d4045813200bc02294fa80c745bc4ca83a08017155477940098a5a0dfc40a80090aba193498e94830f9e1e1c15b92fd08b2081400b852b09a6018c03880c501aa04fc0368011002e134c0a4874d263a520c15592a100163ca4160807f1cc5002e00b84d30292520c8ce908b056a514c103800b16b901b680784c9035601b2038c37f040a193415b8063052500261bf864d056e0814004806398fe0a2c22340098f9e0dfc32687870e961d3498e9483056e4bf440a8459040a14ac0318207249e00245ae938d07d24a84766406386fe193440a87cf0f0e005c160807f043e15d42af81d903ae1d34a4182050526031406a806319621e44038407f8e9a01fa038c4d318a64a840e3807080f301e422c8b7901ea28ac0fd802d17421f0432b80e3264a2dba03cc4cd00f214ac922407981ea00b43ad819b08b214845bc84fd01c6100495d888b0ffe022429592fd14ea2b240fb8078811300b422c8b7901ea066c3ad852109fa100495d888311ae195c5d08bf515920df407a802d049e096c583920f1076222495d808788b22de201dc2750035000e001803a804b000c012407f800601fa041c00302bd01f60018b6c80df000c5c1406d800604b2035c00300dd01a600181fc80cf000c3854063800606ba030c0032011017600193c880ab000c07340538006478a028c003298d013e00194388093000c097404780062c12020c00316ed00de001810a806b000c539403380062d02016c003173900a60018b96804f000c5aa402380062e4a010c0031451007e0018b8a803b000c5cf401b800603aa008c003004d002e5038e5500d620ac6f880e5034e0442003d2c700071a64003800b000623fa003c007000611841e0400b88c2006c0058007000611841f3845b0dd1002e003800308c2116c00584d70dd1002e001846125421354821400780060d940038461002203441a2800300521a4c950801315a2033c34c845b05d6002a00dc00309ad002e014869315a2058c041832f0015004e03e807b01f9002e014869300150046001846106ce007a005c2af25260a4a003c0350007001c00583450d2600a40018f3f052605bc2308abd1596045c0368a0080171a4c01480031e7e0a4c00392a10d32116c3e884611cc60334807803300aa4acc6a58f2b037e45b40284003800e4a8434c87d10d16116c23080290006403c14e800b019a0c3c61e84cf0022352c52684bf037e1d6c6d94011845a08bc008857525ee008a005c6990fa21a2c001829d08b6403c10d8007254205bc2308693068a17cc2a387410c32004c00580d116e20d74116822f14b2034c00d801d0b024c143f1848b036600da005c0030d320a74009845b201e4a84349800b1be1004e3e8868b0be6151c003845b201e1a642308029086606fc6ad804f252a35642678575191a048a005c00725421a6422d8003201e00a4005876b0ede003c21981bf1ab606b2007c0531da5002e00392a100060a746be827502de19d431688d310a6003c1ae832f00c6008417b872b1809000e00392a102de1a6434587d108b6118401486930cea398c71a907f0512002c31688d310a6003c024835d0f4e000c1678343005a075c0f3816308622472007c007033e0bac1cd400b8d2641fc731876b05aa0222003c00b000e0abc02e400788b6010400386990d161f4401486931afa004c187871f001e0a4c0c0837502d1004e0058041000e1a64345845b0fa2004c571872b0416011c0688451045d011e80792a105fe0082005c047000e118402086990d161f44030800b01a22af4157830f0e2e04ac033406180521a4c13a80868017002c22d86990d1601040038461002e011c3e880290d26018403492a11f5a292c1498181025610c2030c04708c2005c02086990fa21a2c22d80290d26112c7d6917f0c0a018422386171e9101a60148693033211e405c8bd7055e4c52005c00b00f6116c345800708c2005c02387d10a0214d40348479284e50f42a6812724bd01a627686fd0149002e345800708c2005c3e880690a6a05d423c87e30016561a034c04708c2005c02086990d1605d495087d1005207847d681f503521d6c0cd8a43137a4dac87f4047800e118400b80410d321a2c0148693068a4a8438f835b039e052c03380471ad1019e3e880290d260abc14983751e89011ea7088bd159602ec08b4041802e1a6434580412542001c7318e15008e118405a40478d26398c3e88029128a1d6c3ab8753028e0d6c0238bd68083001c34c872b200d001e34c92a102c61a2c003869900824a840668e7d0e820d14009845b08c2086c8078ecd01a22dc46b482af045e) (q (ReplayFast.packedGroup 6 0x1c00c800d00a207fc2a988b70ff60404055810501b622d4405801110fe017c294801b00fa01040108671082235e40bc8ce9109e111c1a2803300ce000c912401b800e01240038019001a01440ff8553116e1fec08080ab0a524a846c88011032204140e680db116a226402f8671082235e496a884f088e1d4c23483cd0ace12bc5b88b6701da12d44958e10803300340288011001a001c01b810f0bce043c0c7801b1c59005e0068051000e057400b803701e647ac45b88dd021e179c7168b2f079a01a408a4017801a014443f800702ba154c45b87fb020a038400b801d16f62c242088d5516e20f342f38e2c802f001c0ae800d00a2154c45b87fb020a038400c801680370f340344019833e00ec00c85e7157a026c57c40198716009200bc00d0a260144003815d0aa622dc3fd810501c221fc00b804902ba154c45b87fb020a036c42783cd1c5a2d9403e85130236287a00bc65119c201043388046802b001c4278048801b001c005800d00522dac2f380f700f6057400b8b9b0f8231245ba951316062e0407b8b6b002e2e6c28a80290f8205740cf8019079a355403484011722079496588a10ff6005200cc0f707fa21d43ff880f002b289c09d808c801f005c005400d800e00a40058a71002e2e6c3e080f7144e07ec03b805f16d64a842f39513160600341a294a30006384401c8eec8007001c02f84cf00064a0a006c5e7254201dc006802b10ea238c1fe83ff29620f341dd806b002a423c7798769001d00567758eed0ed2162ca24400b800e002c01b802900fa00b402980650041002e00392a100c2087c00580f516de01ec88d400b800e002c07b922b16d600c4513400b800e013c0c792a100c2087c2a987ef116a1e5c4798fb920be004c88d4007800e004c087800980ee287a003c0090016007c9508019000e006c2f3801507760d5422c8027093a126c247802f1cba3bec9958ee4805f015401c914916ad0026005801f25420064003801b0bce00540048eed00720f7424d8ef080131164005801f012a4a84003801b0bce00242658027007e00bc07980ff010603f201fc00b0036007c22c84cb004e4a8400385e700122dec510808314d500be62492a3079e1f045c740278932288c5be811d16e5007e95080070036179c00f85551dd9007e9508521001600541dd80550072007c242855500c5007e01c85210016005400f83dc8033001c00d85e7001600549508ef300aa009c77a801909963baa00cc0391dee0eec004876b170e145c05884a10032490c38040278152070400685cb1d05006e0058015000e002401d810f16e225a40658abd0f82006c534852f132e0d5406b8c2b08b24a8403c8b671c8a2d245b18c290e8a195c8fa92a323f21fdc1e9859f0c42051437780e8803700245b8801b0a2a2d9200dc00b00762af45b28011033e002400a92a1143e04ec00d809116ce210412d898d004e032200fc4cb077600bc1d88cbf00aa495a00dce5b01160bac7ee8e728017002c5b7800701ea00245d087c1145607ec624808680174a8400387c500c200fc09a800b00122dc450f905f02f61b0c5b2400b812e00fc00f80070016288c9f380310931002e10f80610036002c29780d71de6126c2478efb1dca36249e0400b80360024045800b1dca4674025855500223bcc24d8efb15ee506c73185af03d5002e73a80430076169c1758219104621848a5800a807f018410f8eed00c2087c0228359001a39d401d836705d6001c01f88e507760d64006821f1cba002403684a109d61c3c04288f9043620a4125404580c2087c72e8097007e018410f85551de61274511401f802a087c950803f003d00560228073083e15640ec81d50fa6002404080570902302c2d69297230e00547b184f900fd015e01f92a100ae0114039845901022a0420f855904061f4c004809d0e6a4a54379930b1eaa12345b289232851027601f92a100ae0114039845901022a0421b841f0ab2080c0ea800925ee0054a0f84f91c6229a453b8a6d14de1424a144081808a4a8402b8073086e10d422c85590406075c0048ab1201e019c718911f14ed011602b92a1007e001c04e8ec70bce043c065809f09462d9422c852116c60204022409f8bce394c101893d143d02769508057007e00e401783dc80c712a41ee405780c6501402b407f866a006c2e0801080af00fc02b406380e6080c0ea87d3254200fc00380090ab201fc04e8d5b0e764a54031837b1082179c776409da542001c0048ec71d8a179c00d801116e229a42868b690137343c420407f8fa64e046f4939080e74a8401f84a308663b0a01fd2a1000e00fc0398079821e032c0048b7116ca142428a8b6914d211645b18a1f23ea3fcc3fb80790076220c2658abd2576035c03f4073807e01cc2ec80610076132c55e8b65143e2d9c0488ec5086e10d4008809983d60aa2048c00916e214842978b69036a29a201fc0070bce00fc039c5551d8a3bcc8478c0b1d06003201fc0070122179c1ff845910e2236c01f81130cae462201fc0070bce02441ff887111b6510443a880f0ffe116428091890202195c4b88975144207ec239803f039a03740b98b73010604f40394091800e179c00480f3145a11cc071845916f5001e0378007254202440118521006e01f403d8009003a3bac28a8035132e025e10f801f80c2) (ReplayFast.packedGroup 4 0x1fec000819f0076004400b8037022e2cbc06b81150026001c01b800d0ace0f3403592a11c89005e03d810080230034028854b116e1fec458889d116a21c401d8011006e007403d874323ea041402080db0396038406e84e909ce011c200867108ae0f341fe83fb0bc2342402c84950955004600680510a9622dc46e88b1113a00ec2f394b10fde195c0048125024203cc05b80150fd646a42b9840b09ca11bc24c40098bce1fbc32986570a9622dc46e8443116a21c403d823907fe072c06e84e9260e46fc6f14001800e067c001800d00a200ec087807d12d225b40658abd16e24f145b495190e864bfc57c80d70092004400b86210002043c004807c80031124a8c88b70ff601c400c84e91bc622043fa80010ecd00660e58187030a08e403a870c802f001c03e810f001a546445b88dd002a0124224803b157a035c065805f28e64a9c02686530caa176400b80192542026200cc96d12d210842198b6522121afc9848de2802f3d4c2198f66802b177c311867a8023043c03e9519116e237400885990b3e19ea008c10f00fa1d0c065819f0022002600484028023083c047809309d1000e001801100f60022008c0030026043a001c011001a014400c887f03fe005c2a988b70ff6041406d800314d200d453585670ce20f3400a40038016))) (q (ReplayFast.packedGroup 3 0x1fec4418dad08e2002c010891f25fe00445108a0d1aaa0f3450f80130acd004699c887f15422f9420280ad04d5002e03b810d267500160068051000e0004a1380031f4a153c458889d001603cc07880ff28ce12641c8805b000a03f40ba8d0d01120d3408440018002001c0cf8003001a00ec008805d02fe26aca8c85e700f622d445b823910e21fec46e80dd07fe005c6b394b0802300040cf8003001a014401d854b116a22dc43888990ff623740088023172a03c44c189870bce00540ff807b189201c400b87ef0472159c1ff87970caa037401e8059260e1c343f581610b090046006818d001a01442a588b711ba) (q (ReplayFast.packedGroup 2 0x1fec002800914de2dfc0058a24801300140068051000e00040018fa500760044a13854f006a22dc3fd8a690012005a008c00d00a2001c000942700063e942a78005116e1fec45a880b002201bc5118077267a100c0e681a302e500460068051000e0004a1380031f4a153c458889d25961004a338005116e) (ReplayFast.packedGroup 1 0x78005001a01440038001284e000c7d2854f116e1fec0048a77170e002c51640098002000c003800d00a2509c7d2854f116e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35941 : (runProg 6 (evenMask 217) (s35941,get4 s35941 0) p35941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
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
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h32 h44 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35941 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R Z7228 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5968,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6670,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3670,Z7396,(R (R Z188 u76 76) u84 84)⟩,⟨Z1086,(R Z5155 u100 100),Z1086,Z1086⟩,⟨Z2121,Z6100,Z2121,Z2121⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6774 u44 44),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3875,Z7739,(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1300 30),(R (R Z5459 u32 32) u96 96),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2348,(R Z6226 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3062 127),Z6889,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4532 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u30 Z1505 30),(R (R (R Z5734 u32 32) u96 96) u106 106),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2531 113),(R Z6474 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3224,Z7058,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R Z7263 u82 82),(R u65 Z27 65)⟩,⟨Z935,(R (R (R Z5004 u32 32) u76 76) u96 96),Z935,Z935⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6007,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2755,Z6695,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R Z7480 u44 44),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z5191,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2156,Z6135,Z2156,Z2156⟩,⟨(R u49 Z2921 49),Z6812,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4078 u32 32) u76 76) u96 96),Z7767,(R u1 Z426 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5539 u32 32) u96 96),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u102 Z2376 102),Z6270,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3108,(R Z6914 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u30 Z679 30),(R Z4580 u100 100),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5752 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6546,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3250 127),Z7116,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3557,(R Z7292 u82 82),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),Z5076,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1968 102),Z6031,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2793 102),Z6725,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z281,Z3773,Z7629,Z281⟩,⟨Z1235,(R (R (R Z5366 u32 32) u96 96) u106 106),Z1235,Z1235⟩,⟨Z2236,Z6166,Z2236,Z2236⟩,⟨Z2972,Z6842,Z2972,Z2972⟩⟩,⟨⟨Z478,Z4290,Z7815,Z478⟩,⟨Z1392,(R (R Z5605 u32 32) u96 96),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6311,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3124,Z6972,Z3124,Z3124⟩⟩,⟨⟨(R Z723 u94 94),Z4767,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1734 u38 38),Z5833,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2607 49),Z6572,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3266 63),(R Z7164 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7342,(R u65 Z117 65)⟩,⟨Z1057,(R (R Z5116 u32 32) u96 96),Z1057,Z1057⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6067,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z2834 127),Z6747,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3831,Z7664,(R u15 Z308 15)⟩,⟨Z1282,Z5408,Z1282,Z1282⟩,⟨Z2312,(R Z6198 u82 82),Z2312,Z2312⟩,⟨(R Z3014 u106 106),(R Z6869 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u15 Z525 15),Z4482,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5702,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2509 49),Z6412,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3183,(R Z7028 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4855 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,Z5882,Z1808,Z1808⟩,⟨(R u20 Z2663 20),Z6616,(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3322,(R Z7187 u82 82),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R Z7235 u82 82),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4948 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),Z5980,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2724,(R Z6676 u44 44),Z2724,Z2724⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3686,Z7431,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u30 Z1096 30),Z5167,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨(R Z2133 u106 106),Z6106,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u88 Z2892 88),Z6778,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3882,Z7746,(R u88 Z382 88)⟩,⟨Z1304,(R (R Z5463 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2354,(R Z6231 u82 82),Z2354,Z2354⟩,⟨Z3082,Z6897,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4536 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u30 Z1509 30),(R (R Z5739 u32 32) u96 96),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 Z2535 113),Z6482,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3228 u94 94),Z7067,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3515,(R (R Z7278 u44 44) u82 82),(R u65 Z31 65)⟩,⟨Z962,(R (R (R Z5009 u32 32) u76 76) u96 96),Z962,Z962⟩,⟨(R u102 Z1956 102),Z6013,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2775,Z6706,Z2775,Z2775⟩⟩,⟨⟨Z244,Z3745,(R Z7573 u44 44),Z244⟩,⟨Z1168,(R (R Z5329 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2203,Z6147,Z2203,Z2203⟩,⟨(R u113 Z2940 113),Z6816,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4148 u32 32) u96 96),Z7783,(R u65 Z441 65)⟩,⟨Z1362,(R Z5548 u100 100),Z1362,Z1362⟩,⟨(R u102 Z2383 102),(R Z6276 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3112,Z6920,Z3112,Z3112⟩⟩,⟨⟨(R u30 Z691 30),(R Z4657 u106 106),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5768 u100 100) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6551 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3254 127),(R Z7132 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,Z7301,(R u65 Z65 65)⟩,⟨(R u20 Z990 20),Z5083,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1977,(R Z6036 u82 82),Z1977,Z1977⟩,⟨Z2797,Z6729,Z2797,Z2797⟩⟩,⟨⟨Z285,Z3808,Z7648,Z285⟩,⟨Z1254,(R (R Z5371 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2241,(R Z6172 u82 82),Z2241,Z2241⟩,⟨Z2987,Z6846,Z2987,Z2987⟩⟩,⟨⟨Z484,(R (R Z4326 u32 32) u96 96),Z7837,Z484⟩,⟨Z1397,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1397,Z1397⟩,⟨Z2454,Z6326,Z2454,Z2454⟩,⟨(R u63 Z3140 63),Z6979,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4795,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1757 102),(R Z5846 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2623 113),(R Z6584 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3272 63),Z7168,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3645,Z7359,(R u65 Z128 65)⟩,⟨Z1065,(R (R (R Z5138 u32 32) u96 96) u100 100),Z1065,Z1065⟩,⟨Z2083,Z6079,Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R Z6752 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3847,(R Z7678 u44 44),(R u15 Z317 15)⟩,⟨Z1287,Z5414,Z1287,Z1287⟩,⟨Z2319,(R Z6204 u82 82),Z2319,Z2319⟩,⟨Z3018,Z6873,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6430 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3194,Z7033,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4861 u100 100) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),Z5943,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u20 Z2667 20),Z6624,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3352,(R Z7193 u82 82),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R Z7251 u82 82),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4969 u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1899 102),Z5990,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2733 113),(R Z6682 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3703,Z7449,(R u1 Z200 1)⟩,⟨(R u88 Z1118 88),(R Z5177 u106 106),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2142,Z6112,Z2142,Z2142⟩,⟨(R u88 Z2900 88),Z6785,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z393 88),(R Z3974 u76 76),Z7758,(R u88 Z393 88)⟩,⟨Z1308,Z5520,Z1308,Z1308⟩,⟨Z2361,Z6242,Z2361,Z2361⟩,⟨(R Z3096 u44 44),(R Z6904 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4540 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u30 Z1519 30),(R (R Z5743 u32 32) u96 96),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2540 113),Z6488,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3234 63),Z7106,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R (R Z7284 u44 44) u82 82),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R Z5017 u76 76) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1960 102),Z6019,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2779 u38 38),Z6713,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z268,Z3758,Z7593,Z268⟩,⟨(R u88 Z1218 88),Z5334,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2212 u44 44),(R Z6152 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2952 113),Z6821,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4174,(R Z7790 u44 44),(R u65 Z450 65)⟩,⟨Z1370,Z5580,Z1370,Z1370⟩,⟨Z2390,Z6283,Z2390,Z2390⟩,⟨Z3116,Z6929,Z3116,Z3116⟩⟩,⟨⟨Z708,(R Z4737 u76 76),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5779 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6556,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3258 127),Z7141,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3602,Z7322,(R Z87 u82 82)⟩,⟨Z1025,Z5090,Z1025,Z1025⟩,⟨(R u104 Z2009 104),Z6043,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2806,Z6736,Z2806,Z2806⟩⟩,⟨⟨Z290,Z3816,(R Z7655 u44 44),Z290⟩,⟨Z1260,(R Z5379 u100 100),Z1260,Z1260⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6182 u82 82),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2995,Z6854,Z2995,Z2995⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4379 u32 32) u96 96),(R Z7845 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨Z1404,(R (R Z5658 u32 32) u96 96),Z1404,Z1404⟩,⟨(R Z2478 u40 40),Z6335,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3154 127),Z6998,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4827 u32 32) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1771,Z5863,Z1771,Z1771⟩,⟨(R u113 Z2634 113),Z6595,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3295 127),(R Z7175 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z141,Z3654,Z7385,Z141⟩,⟨Z1074,(R (R Z5144 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2090,(R Z6084 u44 44),Z2090,Z2090⟩,⟨(R u127 Z2852 127),(R (R Z6759 u44 44) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,Z7682,(R u79 Z331 79)⟩,⟨Z1292,(R (R Z5432 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2338,(R (R Z6214 u44 44) u82 82),Z2338,Z2338⟩,⟨(R u63 Z3037 63),(R Z6877 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z579,(R (R Z4521 u32 32) u96 96),Z579,Z579⟩,⟨Z1491,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1491,Z1491⟩,⟨(R u49 Z2521 49),Z6444,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3198,(R Z7041 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z757 79),(R Z4888 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z5958,Z1817,Z1817⟩,⟨(R Z2694 u100 100),(R Z6656 u44 44),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3376,(R Z7198 u82 82),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R Z7255 u82 82),(R u65 Z23 65)⟩,⟨Z889,(R Z4978 u76 76),Z889,Z889⟩,⟨Z1911,Z5998,Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R Z6687 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z7459,(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z5186,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z6124,Z2146,Z2146⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6791,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4007 u32 32) u96 96),(R Z7762 u44 44),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1330,(R (R Z5534 u32 32) u96 96),Z1330,Z1330⟩,⟨(R Z2370 u38 38),Z6256,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3101,(R Z6909 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4548 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u30 Z1525 30),(R (R Z5748 u32 32) u96 96),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2544 49),Z6535,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),Z7112,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R Z7288 u82 82),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R (R Z5038 u76 76) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6026,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2788,Z6719,Z2788,Z2788⟩⟩,⟨⟨(R Z272 u38 38),Z3762,Z7602,(R Z272 u38 38)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5352 u32 32) u96 96),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2219,Z6159,Z2219,Z2219⟩,⟨(R u113 Z2958 113),Z6826,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,(R (R Z4272 u32 32) u96 96),Z7795,Z471⟩,⟨Z1382,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6290,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3120,Z6937,Z3120,Z3120⟩⟩,⟨⟨Z719,(R Z4750 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5822 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z6563,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3262 127),Z7159,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7333,(R u1 Z103 1)⟩,⟨Z1048,Z5110,Z1048,Z1048⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6055,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z2815 63),(R Z6743 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z294,Z3827,Z7659,Z294⟩,⟨Z1267,Z5393,Z1267,Z1267⟩,⟨Z2295,(R Z6188 u82 82),Z2295,Z2295⟩,⟨Z3006,Z6859,Z3006,Z3006⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4428 u32 32) u96 96),Z7849,(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1414 20),(R (R Z5662 u32 32) u96 96),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u104 Z2495 104),Z6346,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3165 127),(R Z7022 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4851 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1787,Z5870,Z1787,Z1787⟩,⟨Z2647,(R Z6610 u44 44),Z2647,Z2647⟩,⟨Z3318,(R (R Z7183 u44 44) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3663,(R Z7391 u44 44),Z159⟩,⟨Z1082,(R Z5149 u100 100),Z1082,Z1082⟩,⟨Z2105,Z6091,Z2105,Z2105⟩,⟨(R Z2881 u24 24),(R Z6763 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3864,Z7687,(R u79 Z343 79)⟩,⟨Z1296,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1296,Z1296⟩,⟨Z2343,(R Z6219 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3051 127),Z6881,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4526 u32 32) u96 96) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1495 u94 94),(R (R Z5730 u32 32) u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2527 113),Z6456,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3214,(R Z7049 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z762 15),(R Z4905 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1834,(R Z5963 u82 82),Z1834,Z1834⟩,⟨(R (R Z2698 u84 84) u100 100),Z6663,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3394,(R Z7217 u82 82),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R Z7229 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),(R (R Z4942 u76 76) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1885,Z5970,Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6672,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3680,Z7397,(R (R Z189 u76 76) u100 100)⟩,⟨(R u30 Z1093 30),(R Z5156 u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2122,(R Z6102 u82 82),Z2122,Z2122⟩,⟨Z2886,Z6775,Z2886,Z2886⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3878,Z7740,(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1301 30),(R (R Z5460 u32 32) u96 96),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2349,(R Z6227 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3063 127),Z6891,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4533 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u30 Z1506 30),(R (R (R Z5735 u32 32) u96 96) u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2532 113),(R Z6475 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3225 u94 94),Z7062,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7267 u44 44) u82 82),(R u65 Z28 65)⟩,⟨Z937,(R (R (R (R Z5005 u32 32) u76 76) u96 96) u106 106),Z937,Z937⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6008,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2764,Z6698,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R Z7481 u44 44),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),Z5315,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2159 u44 44),Z6136,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2927 49),(R Z6813 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4080 u32 32) u76 76) u96 96),Z7768,(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5540 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2377,Z6272,Z2377,Z2377⟩,⟨Z3109,(R Z6915 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u30 Z688 30),(R Z4584 u100 100),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5761 u100 100) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6547,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3251 127),Z7117,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3559,Z7294,(R u1 Z45 1)⟩,⟨(R u20 Z984 20),(R (R Z5077 u32 32) u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 Z1969 102),Z6032,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2794,(R Z6726 u44 44),Z2794,Z2794⟩⟩,⟨⟨(R u102 Z282 102),Z3774,Z7643,(R u102 Z282 102)⟩,⟨Z1236,(R (R Z5368 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2237,Z6168,Z2237,Z2237⟩,⟨Z2977,(R Z6843 u44 44),Z2977,Z2977⟩⟩,⟨⟨Z480,Z4294,(R Z7833 u44 44),Z480⟩,⟨Z1393,(R (R Z5606 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6312,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3127 63),Z6973,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4785,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1735 u38 38),Z5834,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3267 63),(R Z7165 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7356,(R u65 Z118 65)⟩,⟨Z1058,(R (R Z5127 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6070,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z2837 127),(R Z6748 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,(R Z7673 u44 44),(R u15 Z309 15)⟩,⟨Z1283,Z5411,Z1283,Z1283⟩,⟨Z2313,(R Z6199 u82 82),Z2313,Z2313⟩,⟨(R Z3015 u106 106),Z6870,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4490,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5709 u32 32) u96 96) u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),Z6415,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3188,(R Z7029 u44 44),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4856 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,Z5891,Z1809,Z1809⟩,⟨Z2664,Z6618,Z2664,Z2664⟩,⟨Z3324,(R Z7189 u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z7236 u82 82),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4949 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),Z5982,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6678 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3688,Z7432,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1105 88),Z5168,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2134 u106 106),Z6107,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6781,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3883,(R Z7754 u44 44),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u30 Z1305 30),Z5487,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2355,(R Z6232 u82 82),Z2355,Z2355⟩,⟨Z3086,Z6899,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4537 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u30 Z1510 30),(R (R Z5740 u32 32) u96 96),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2536 113),Z6483,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3229 u94 94),Z7070,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R Z7279 u82 82),(R u65 Z32 65)⟩,⟨Z963,(R (R (R Z5010 u32 32) u76 76) u96 96),Z963,Z963⟩,⟨(R u102 Z1957 102),Z6014,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2776 u38 38),Z6707,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3746,Z7577,Z247⟩,⟨Z1181,(R Z5330 u100 100),Z1181,Z1181⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨(R u113 Z2943 113),Z6817,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4162 u106 106),(R Z7787 u44 44),(R u65 Z446 65)⟩,⟨Z1364,(R Z5550 u100 100),Z1364,Z1364⟩,⟨Z2384,Z6278,Z2384,Z2384⟩,⟨Z3113,Z6922,Z3113,Z3113⟩⟩,⟨⟨Z693,(R Z4658 u106 106),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5769 u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6552 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3255 127),Z7133,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,Z7303,(R u65 Z66 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z5084,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2001 u40 40),Z6038,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2798 102),Z6730,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z287,Z3810,Z7649,Z287⟩,⟨Z1256,(R (R Z5372 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2274,(R Z6174 u82 82),Z2274,Z2274⟩,⟨Z2989,Z6847,Z2989,Z2989⟩⟩,⟨⟨Z491,(R (R Z4328 u32 32) u96 96),Z7839,Z491⟩,⟨Z1398,(R (R Z5655 u32 32) u96 96),Z1398,Z1398⟩,⟨(R (R Z2475 u40 40) u44 44),Z6328,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3151 127),Z6980,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4802 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5849 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2624 113),Z6587,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3291 127),Z7169,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,Z7360,(R u65 Z129 65)⟩,⟨Z1070,(R (R Z5140 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2084,Z6080,Z2084,Z2084⟩,⟨(R u127 Z2847 127),(R Z6754 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7679 u44 44),(R u15 Z318 15)⟩,⟨Z1288,Z5419,Z1288,Z1288⟩,⟨Z2326,(R Z6210 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3024 63),(R Z6874 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1452 30),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2515 49),(R Z6432 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u30 Z3195 30),Z7034,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z753 79),Z4878,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),Z5954,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2668,Z6626,Z2668,Z2668⟩,⟨Z3372,(R Z7194 u82 82),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R (R Z7252 u44 44) u82 82),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4973 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),Z5991,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2738 113),(R Z6683 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,Z7450,(R u1 Z201 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5179,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2143,Z6118,Z2143,Z2143⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6788 u44 44),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3980,(R Z7759 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1317,(R (R Z5521 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2364,Z6246,Z2364,Z2364⟩,⟨(R Z3097 u44 44),(R Z6905 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4542 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u30 Z1520 30),(R (R Z5744 u32 32) u96 96),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2541,Z6490,Z2541,Z2541⟩,⟨(R u63 Z3235 63),Z7108,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R (R Z7285 u44 44) u82 82),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R Z5019 u76 76) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6022,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2781,(R Z6714 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R Z269 u38 38),Z3759,Z7594,(R Z269 u38 38)⟩,⟨(R u88 Z1224 88),Z5337,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2214 u44 44),Z6155,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2953 113),Z6823,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4266,Z7791,(R u65 Z452 65)⟩,⟨Z1371,Z5583,Z1371,Z1371⟩,⟨(R u102 Z2394 102),Z6286,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3117,Z6930,Z3117,Z3117⟩⟩,⟨⟨Z710,(R (R (R Z4740 u32 32) u76 76) u96 96),Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5785 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),Z6558,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),Z7142,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3604,Z7324,Z88⟩,⟨Z1044,(R (R Z5091 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u104 Z2010 104),Z6050,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z2808 63),Z6738,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3817,Z7656,(R u102 Z291 102)⟩,⟨Z1262,(R Z5380 u100 100),Z1262,Z1262⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6184 u82 82),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z2998,Z6855,Z2998,Z2998⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4380 u32 32) u96 96),(R Z7846 u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1408 20),(R (R Z5659 u32 32) u96 96),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6338,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3162 127),Z6999,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4838 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,Z5864,Z1782,Z1782⟩,⟨(R u113 Z2635 113),Z6596,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3296 127),(R Z7176 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3656,Z7387,(R u20 Z147 20)⟩,⟨Z1075,(R (R Z5145 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2095,Z6086,Z2095,Z2095⟩,⟨Z2855,(R Z6760 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3860,Z7684,(R u79 Z334 79)⟩,⟨(R u30 Z1293 30),(R (R Z5443 u32 32) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2339,(R (R Z6215 u44 44) u82 82),Z2339,Z2339⟩,⟨(R u127 Z3045 127),Z6878,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4522 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1492,(R (R (R Z5725 u32 32) u96 96) u106 106),Z1492,Z1492⟩,⟨(R u49 Z2524 49),Z6448,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3208,(R Z7043 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z758,Z4894,Z758,Z758⟩,⟨Z1821,Z5959,Z1821,Z1821⟩,⟨(R Z2695 u84 84),Z6658,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3378,(R Z7199 u82 82),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R Z7256 u82 82),(R u65 Z24 65)⟩,⟨Z917,(R (R (R Z4980 u32 32) u76 76) u96 96),Z917,Z917⟩,⟨Z1912,Z5999,Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R Z6688 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3722,(R Z7463 u44 44),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),Z5187,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,Z6130,Z2153,Z2153⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6806,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z406,(R (R Z4008 u32 32) u96 96),Z7763,Z406⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5535 u32 32) u96 96) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2372 u38 38),Z6262,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3105,(R Z6911 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4550 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u30 Z1526 30) u32 32),(R (R Z5749 u32 32) u96 96),(R (R u30 Z1526 30) u32 32),(R (R u30 Z1526 30) u32 32)⟩,⟨(R u49 Z2545 49),Z6538,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3247 63),(R Z7113 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3542,(R Z7289 u82 82),(R u1 Z41 1)⟩,⟨(R u20 Z974 20),(R Z5047 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6027,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2789 102),Z6721,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3763,Z7619,(R Z273 u38 38)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z5353 u100 100),(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2223,Z6162,Z2223,Z2223⟩,⟨Z2961,Z6827,Z2961,Z2961⟩⟩,⟨⟨Z472,(R Z4274 u100 100),(R Z7808 u44 44),Z472⟩,⟨Z1388,(R (R Z5600 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6292,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3121,(R Z6941 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4757 u32 32) u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1712,Z5823,Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6566,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3263 127),Z7160,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R Z7338 u44 44),(R u1 Z104 1)⟩,⟨Z1051,Z5111,Z1051,Z1051⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6062,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u63 Z2820 63),Z6744,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z300,Z3828,Z7661,Z300⟩,⟨Z1268,(R Z5398 u106 106),Z1268,Z1268⟩,⟨Z2300,(R Z6194 u82 82),Z2300,Z2300⟩,⟨Z3009,Z6860,Z3009,Z3009⟩⟩,⟨⟨Z512,(R (R Z4470 u32 32) u96 96),Z7850,Z512⟩,⟨Z1424,(R Z5668 u100 100),Z1424,Z1424⟩,⟨(R u104 Z2497 104),Z6402,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3166 127),Z7023,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1788,Z5872,Z1788,Z1788⟩,⟨Z2653,(R Z6611 u44 44),Z2653,Z2653⟩,⟨Z3319,(R Z7184 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3665,Z7392,(R u20 Z160 20)⟩,⟨Z1083,(R (R Z5150 u100 100) u106 106),Z1083,Z1083⟩,⟨Z2107,Z6094,Z2107,Z2107⟩,⟨(R (R Z2882 u24 24) u40 40),Z6764,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3866,Z7735,(R u79 Z346 79)⟩,⟨Z1297,(R (R Z5456 u32 32) u96 96),Z1297,Z1297⟩,⟨Z2344,(R Z6220 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3056 127),Z6882,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4527 u32 32) u96 96) u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1496 u94 94),(R (R Z5731 u32 32) u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2528 113),Z6459,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3215,(R Z7050 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5964 u82 82),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6666,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3395,(R (R Z7222 u44 44) u82 82),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3418,(R (R Z7233 u44 44) u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z793 79),(R Z4944 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,Z5972,Z1886,Z1886⟩,⟨(R u49 Z2712 49),(R Z6674 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3683,Z7426,(R (R Z190 u84 84) u100 100)⟩,⟨(R u30 Z1094 30),(R Z5165 u106 106),(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R Z2130 u106 106),(R Z6103 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u88 Z2889 88),Z6776,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3880,(R Z7743 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1302,(R (R Z5461 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2351,(R Z6228 u82 82),Z2351,Z2351⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4534 u32 32) u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u30 Z1507 30),(R (R (R Z5736 u32 32) u96 96) u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 Z2533 113),(R Z6476 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3226 u94 94),(R Z7063 u44 44),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7269 u82 82),(R u65 Z29 65)⟩,⟨Z960,(R (R (R Z5007 u32 32) u76 76) u96 96),Z960,Z960⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6011 u44 44),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2768,Z6702,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),Z3741,Z7484,(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z5317 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2162 u44 44),Z6139,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u49 Z2930 49),Z6814,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4146 u32 32) u96 96),Z7770,(R u65 Z437 65)⟩,⟨Z1343,(R (R Z5541 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2378,(R Z6274 u44 44),Z2378,Z2378⟩,⟨Z3110,(R Z6916 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z689,Z4634,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5763 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),Z6548,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3252 127),Z7128,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3560,Z7297,(R u65 Z62 65)⟩,⟨(R u20 Z985 20),(R Z5078 u100 100),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u102 Z1970 102),(R Z6034 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2795 102),Z6727,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3794,Z7646,(R u102 Z283 102)⟩,⟨Z1242,(R (R Z5369 u32 32) u96 96),Z1242,Z1242⟩,⟨Z2238,(R Z6170 u82 82),Z2238,Z2238⟩,⟨Z2984,Z6844,Z2984,Z2984⟩⟩,⟨⟨Z481,Z4298,(R Z7835 u44 44),Z481⟩,⟨Z1394,(R (R Z5607 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6318,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3128 63),(R Z6977 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4788 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1736,(R Z5839 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2621 113),Z6580,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3269 63),(R Z7166 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3642,(R Z7357 u44 44),(R u65 Z126 65)⟩,⟨Z1063,(R Z5128 u100 100),Z1063,Z1063⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6071,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2840 127),(R Z6749 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3842,Z7674,(R u15 Z314 15)⟩,⟨Z1285,Z5412,Z1285,Z1285⟩,⟨Z2316,(R Z6202 u82 82),Z2316,Z2316⟩,⟨(R Z3016 u106 106),Z6871,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),Z4494,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R (R Z5710 u32 32) u96 96) u100 100) u106 106),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2511 49),Z6419,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3189,(R Z7030 u44 44),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4857 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1810,Z5914,Z1810,Z1810⟩,⟨(R u20 Z2665 20),Z6619,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3325,(R Z7190 u82 82),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3437,(R Z7237 u82 82),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z5983,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6679 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z194,Z3697,Z7444,Z194⟩,⟨(R u88 Z1106 88),(R Z5173 u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2135,Z6108,Z2135,Z2135⟩,⟨(R u104 Z2897 104),Z6783,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3885,Z7755,(R u88 Z391 88)⟩,⟨(R u30 Z1306 30),Z5509,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2358,Z6234,Z2358,Z2358⟩,⟨(R Z3094 u44 44),(R Z6901 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4538 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u30 Z1517 30),(R (R Z5741 u32 32) u96 96),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2537 113),Z6486,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3232 63),Z7095,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7282 u82 82),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5011 u32 32) u76 76) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1958 102),Z6015,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2777 u38 38),Z6710,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z258,Z3749,Z7588,Z258⟩,⟨(R u88 Z1211 88),Z5332,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R Z2210 u44 44),(R Z6150 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2946 113),Z6819,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4170,(R Z7788 u44 44),(R u65 Z447 65)⟩,⟨Z1366,(R Z5568 u106 106),Z1366,Z1366⟩,⟨(R u102 Z2388 102),Z6279,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3114,Z6924,Z3114,Z3114⟩⟩,⟨⟨Z702,Z4694,Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5770 u100 100) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),Z6554,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3256 127),Z7134,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z7304,(R u65 Z68 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z5087,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2002 u40 40),Z6039,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2799 102),(R Z6731 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3813,Z7650,(R u102 Z288 102)⟩,⟨Z1257,(R (R Z5375 u100 100) u106 106),Z1257,Z1257⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6175 u82 82),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z2990,(R Z6851 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z502,(R (R Z4377 u32 32) u96 96),Z7841,Z502⟩,⟨(R u20 Z1402 20),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6330 u44 44),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3152 127),Z6992,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4815 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z5853,Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6590,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3292 127),Z7171,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7361,(R u65 Z130 65)⟩,⟨Z1071,(R (R (R Z5141 u32 32) u96 96) u106 106),Z1071,Z1071⟩,⟨Z2087,(R Z6082 u44 44),Z2087,Z2087⟩,⟨(R u127 Z2849 127),(R Z6755 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R Z7680 u44 44),(R u15 Z320 15)⟩,⟨(R u30 Z1289 30),(R (R Z5420 u32 32) u96 96),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2327,(R Z6211 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3025 63),(R Z6875 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 Z1454 30),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨(R u49 Z2518 49),Z6434,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u30 Z3196 30),(R Z7037 u82 82),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4884 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),Z5955,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2678,Z6628,Z2678,Z2678⟩,⟨Z3373,(R Z7196 u82 82),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7253 u82 82),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4975 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z5992,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2739 113),(R Z6684 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3710,Z7451,(R u1 Z207 1)⟩,⟨Z1129,Z5183,Z1129,Z1129⟩,⟨Z2144,Z6119,Z2144,Z2144⟩,⟨(R u104 Z2902 104),Z6789,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4005 u32 32) u96 96),(R Z7760 u44 44),(R u88 Z396 88)⟩,⟨Z1318,(R Z5525 u106 106),Z1318,Z1318⟩,⟨Z2367,Z6254,Z2367,Z2367⟩,⟨Z3099,(R Z6907 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4544 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5746 u32 32) u96 96),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨(R u49 Z2542 49),Z6491,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3238 63),Z7109,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3536,(R (R Z7286 u44 44) u82 82),(R u1 Z38 1)⟩,⟨Z969,(R Z5031 u76 76),Z969,Z969⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6023,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 Z2782 102),Z6715,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3760,Z7596,(R Z270 u38 38)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z5340,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2217,Z6156,Z2217,Z2217⟩,⟨(R u113 Z2955 113),(R Z6824 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z4267,Z7793,Z459⟩,⟨Z1375,Z5585,Z1375,Z1375⟩,⟨(R Z2397 u106 106),Z6287,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3118,Z6934,Z3118,Z3118⟩⟩,⟨⟨Z715,(R (R Z4744 u76 76) u106 106),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5818 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),Z6559,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3260 127),(R Z7147 u44 44),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7328,(R u1 Z91 1)⟩,⟨Z1045,(R (R Z5104 u32 32) u96 96),Z1045,Z1045⟩,⟨(R u104 Z2013 104),Z6051,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2811 63),Z6739,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3823,Z7657,(R u102 Z292 102)⟩,⟨Z1264,(R Z5381 u100 100),Z1264,Z1264⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6186 u82 82),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3002,Z6857,Z3002,Z3002⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4422,(R Z7847 u44 44),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1409 20),(R (R Z5660 u32 32) u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u104 Z2491 104),Z6342,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3163 127),Z7006,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4845,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1783,Z5865,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6607,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R Z3316 u96 96),(R Z7178 u82 82),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3660,(R Z7388 u44 44),(R u20 Z153 20)⟩,⟨Z1076,(R (R Z5146 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2096,Z6087,Z2096,Z2096⟩,⟨Z2859,(R Z6761 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3861,Z7685,(R u79 Z340 79)⟩,⟨(R u30 Z1294 30),Z5452,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2340,(R (R Z6216 u44 44) u82 82),Z2340,Z2340⟩,⟨(R u127 Z3049 127),Z6879,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4523 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1493,(R (R Z5728 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6454,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3209,(R Z7047 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z759 15),Z4897,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R (R Z2696 u84 84) u100 100),Z6659,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3380,(R Z7200 u82 82),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3488,(R (R Z7260 u44 44) u82 82),(R u65 Z25 65)⟩,⟨(R u20 Z922 20),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1923,Z6000,Z1923,Z1923⟩,⟨Z2750,Z6690,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z7465,(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),Z5189,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2154,Z6131,Z2154,Z2154⟩,⟨Z2912,Z6808,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z4052 u76 76),Z7765,(R u1 Z414 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5537 u32 32) u96 96),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2373 u38 38),Z6263,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3106,(R (R Z6912 u44 44) u82 82),Z3106,Z3106⟩⟩,⟨⟨Z669,(R (R Z4552 u32 32) u96 96),Z669,Z669⟩,⟨Z1553,(R (R Z5750 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u49 Z2546 49),Z6539,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3248 127),Z7114,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,(R Z7290 u82 82),(R u1 Z42 1)⟩,⟨(R u20 Z978 20),(R Z5053 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6028,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2790,Z6722,Z2790,Z2790⟩⟩,⟨⟨Z275,Z3764,(R Z7623 u44 44),Z275⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R (R Z5363 u32 32) u96 96) u100 100),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2224,Z6163,Z2224,Z2224⟩,⟨Z2965,Z6828,Z2965,Z2965⟩⟩,⟨⟨Z474,(R Z4276 u100 100),(R Z7809 u44 44),Z474⟩,⟨Z1389,(R (R (R Z5601 u32 32) u96 96) u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6302,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3122,Z6942,Z3122,Z3122⟩⟩,⟨⟨(R Z721 u94 94),Z4763,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1726,Z5824,Z1726,Z1726⟩,⟨(R u49 Z2597 49),Z6568,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3264,Z7162,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z7340,(R u65 Z115 65)⟩,⟨Z1052,Z5114,Z1052,Z1052⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6063,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2821 63),Z6745,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3829,(R Z7662 u44 44),(R u15 Z302 15)⟩,⟨Z1273,(R Z5399 u106 106),Z1273,Z1273⟩,⟨Z2301,(R Z6195 u82 82),Z2301,Z2301⟩,⟨(R Z3012 u106 106),Z6861,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4472 u32 32) u96 96),Z7852,(R u15 Z518 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5671 u100 100),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u104 Z2498 104),Z6404,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3175,Z7026,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4853 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1789,Z5875,Z1789,Z1789⟩,⟨(R u20 Z2654 20),(R Z6612 u44 44),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3320,(R Z7185 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3666,Z7393,(R u20 Z161 20)⟩,⟨(R u30 Z1084 30),(R Z5153 u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2108,Z6095,Z2108,Z2108⟩,⟨(R (R Z2883 u24 24) u40 40),Z6767,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3868,(R Z7736 u44 44),Z349⟩,⟨Z1298,(R (R (R Z5457 u32 32) u96 96) u106 106),Z1298,Z1298⟩,⟨Z2345,(R Z6222 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3057 127),Z6883,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z618,(R (R (R Z4528 u32 32) u96 96) u106 106),Z618,Z618⟩,⟨(R Z1497 u94 94),(R (R (R Z5732 u32 32) u96 96) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2529 113),Z6462,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3217,(R Z7052 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z765 15),(R Z4917 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5966,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2700,Z6667,Z2700,Z2700⟩,⟨Z3397,(R Z7223 u82 82),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R Z7234 u82 82),(R u1 Z8 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4945 u76 76) u106 106),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1892 u38 38),Z5978,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6675 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3684,(R Z7429 u44 44),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1095,Z5166,Z1095,Z1095⟩,⟨(R Z2131 u106 106),(R Z6104 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u104 Z2891 104),Z6777,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3881,Z7744,(R (R Z379 u24 24) u40 40)⟩,⟨Z1303,(R (R Z5462 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2352,(R Z6230 u82 82),Z2352,Z2352⟩,⟨Z3073,(R Z6896 u44 44),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4535 u32 32) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u30 Z1508 30),(R (R (R Z5737 u32 32) u96 96) u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2534 113),Z6479,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3227 u94 94),Z7065,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R Z7270 u82 82),(R u65 Z30 65)⟩,⟨Z961,(R (R (R Z5008 u32 32) u76 76) u96 96),Z961,Z961⟩,⟨(R u102 Z1955 102),(R Z6012 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2774 u38 38),Z6703,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3742,Z7486,(R u65 Z239 65)⟩,⟨Z1167,Z5327,Z1167,Z1167⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u49 Z2932 49),Z6815,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4147 u32 32) u96 96),(R Z7782 u44 44),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z5544 u100 100) u106 106),Z1356,Z1356⟩,⟨(R u102 Z2382 102),(R Z6275 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3111,Z6917,Z3111,Z3111⟩⟩,⟨⟨(R u30 Z690 30),(R Z4654 u106 106),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5764 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6550 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3253 127),Z7131,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z7299,(R u65 Z63 65)⟩,⟨(R u20 Z986 20),(R Z5081 u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1975 102),(R Z6035 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2796 102),Z6728,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z284,Z3799,(R Z7647 u44 44),Z284⟩,⟨Z1248,(R (R Z5370 u32 32) u96 96),Z1248,Z1248⟩,⟨Z2240,(R Z6171 u82 82),Z2240,Z2240⟩,⟨Z2986,Z6845,Z2986,Z2986⟩⟩,⟨⟨Z483,Z4302,(R Z7836 u44 44),Z483⟩,⟨(R u20 Z1396 20),Z5628,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6319,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3138 63),Z6978,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4789 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R Z5843 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2622 113),(R Z6583 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3270 63),Z7167,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,Z7358,(R u65 Z127 65)⟩,⟨Z1064,Z5134,Z1064,Z1064⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6078,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z2841 127),(R Z6751 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3845,Z7677,(R u15 Z315 15)⟩,⟨Z1286,Z5413,Z1286,Z1286⟩,⟨Z2318,(R Z6203 u82 82),Z2318,Z2318⟩,⟨(R Z3017 u106 106),Z6872,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4498,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z5711 u32 32) u96 96) u100 100),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2512 49),Z6420,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u30 Z3192 30),Z7032,(R u30 Z3192 30),(R u30 Z3192 30)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4858 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1811,(R Z5935 u44 44),Z1811,Z1811⟩,⟨(R u20 Z2666 20),Z6623,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3326,(R Z7192 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R Z7248 u82 82),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4968 u32 32) u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u113 Z2732 113),(R Z6680 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3701,(R Z7448 u44 44),(R u1 Z199 1)⟩,⟨Z1112,(R Z5174 u106 106),Z1112,Z1112⟩,⟨Z2141,Z6110,Z2141,Z2141⟩,⟨(R u88 Z2898 88),Z6784,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3886,Z7756,(R u104 Z392 104)⟩,⟨(R u30 Z1307 30),(R (R Z5510 u32 32) u96 96),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2360,Z6236,Z2360,Z2360⟩,⟨(R Z3095 u44 44),(R Z6902 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4539 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u30 Z1518 30),(R (R Z5742 u32 32) u96 96),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2538 113),Z6487,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3233 63),(R Z7102 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3522,(R (R Z7283 u44 44) u82 82),Z35⟩,⟨(R Z965 u84 84),(R (R (R Z5014 u76 76) u100 100) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1959 102),Z6018,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2778 u38 38),Z6712,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3756,(R Z7592 u44 44),Z261⟩,⟨(R u88 Z1212 88),(R Z5333 u106 106),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R Z2211 u44 44),(R Z6151 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u113 Z2947 113),Z6820,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4173,(R Z7789 u44 44),(R u65 Z449 65)⟩,⟨Z1369,(R Z5571 u106 106),Z1369,Z1369⟩,⟨(R u102 Z2389 102),Z6282,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3115,Z6928,Z3115,Z3115⟩⟩,⟨⟨Z704,(R Z4735 u76 76),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5773 u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),Z6555,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3257 127),Z7136,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,Z7305,(R u65 Z70 65)⟩,⟨Z1023,Z5088,Z1023,Z1023⟩,⟨(R u104 Z2004 104),Z6042,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2801,Z6732,Z2801,Z2801⟩⟩,⟨⟨(R u102 Z289 102),Z3814,Z7651,(R u102 Z289 102)⟩,⟨Z1259,(R Z5378 u100 100),Z1259,Z1259⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6176 u82 82),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z2992,Z6852,Z2992,Z2992⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4378 u32 32) u96 96),(R Z7843 u44 44),(R Z506 u76 76)⟩,⟨(R u20 Z1403 20),(R (R Z5657 u32 32) u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R Z2477 u44 44),Z6334,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3153 127),(R Z6996 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4816 u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1770,Z5859,Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6591,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3293 127),(R Z7173 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z7375,Z139⟩,⟨Z1072,(R (R Z5143 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2089,(R Z6083 u44 44),Z2089,Z2089⟩,⟨(R u127 Z2850 127),(R Z6756 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R Z7681 u44 44),(R u79 Z328 79)⟩,⟨Z1290,Z5430,Z1290,Z1290⟩,⟨Z2328,(R Z6212 u82 82),Z2328,Z2328⟩,⟨(R u63 Z3030 63),(R Z6876 u44 44),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4516 u32 32) u96 96) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1490,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2520 49),Z6438,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u30 Z3197 30),(R Z7040 u82 82),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4885 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),Z5956,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2684,(R Z6654 u44 44),Z2684,Z2684⟩,⟨Z3375,(R (R Z7197 u44 44) u82 82),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R Z7254 u82 82),(R u65 Z22 65)⟩,⟨(R u20 Z875 20),(R Z4976 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u102 Z1906 102),Z5994,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2743 113),(R Z6686 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,Z7458,(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),Z5184,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2145,Z6120,Z2145,Z2145⟩,⟨(R u88 Z2903 88),Z6790,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4006 u32 32) u96 96),(R Z7761 u44 44),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1324,(R (R (R Z5532 u32 32) u96 96) u100 100),Z1324,Z1324⟩,⟨(R Z2369 u38 38),Z6255,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3100,(R Z6908 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4546 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u30 Z1522 30) u32 32),(R (R Z5747 u32 32) u96 96),(R (R u30 Z1522 30) u32 32),(R (R u30 Z1522 30) u32 32)⟩,⟨(R u49 Z2543 49),Z6492,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),Z7110,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3539,(R Z7287 u82 82),(R u1 Z39 1)⟩,⟨(R u20 Z972 20),(R Z5032 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6024,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2787 102),Z6716,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3761,(R Z7600 u44 44),(R Z271 u38 38)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z5341 u32 32) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2218,Z6158,Z2218,Z2218⟩,⟨(R u113 Z2956 113),Z6825,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z463,(R (R Z4270 u32 32) u96 96),Z7794,Z463⟩,⟨Z1376,(R (R Z5587 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2401,Z6288,Z2401,Z2401⟩,⟨Z3119,Z6936,Z3119,Z3119⟩⟩,⟨⟨(R Z718 u94 94),(R Z4749 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5819 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6562,Z2594,Z2594⟩,⟨(R u127 Z3261 127),(R Z7158 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z7330,(R u1 Z92 1)⟩,⟨Z1046,(R Z5108 u106 106),Z1046,Z1046⟩,⟨Z2029,Z6054,Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6742,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3826,Z7658,(R u102 Z293 102)⟩,⟨Z1265,Z5392,Z1265,Z1265⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z6187 u82 82),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3004,(R Z6858 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4426 u32 32) u96 96),(R Z7848 u44 44),(R Z510 u106 106)⟩,⟨Z1410,(R (R Z5661 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2493,Z6344,Z2493,Z2493⟩,⟨(R u127 Z3164 127),Z7007,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1786,Z5867,Z1786,Z1786⟩,⟨Z2645,Z6608,Z2645,Z2645⟩,⟨Z3317,(R Z7180 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3661,(R Z7389 u44 44),(R u20 Z158 20)⟩,⟨(R u30 Z1081 30),(R (R Z5147 u32 32) u96 96),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2104,Z6090,Z2104,Z2104⟩,⟨(R Z2880 u40 40),(R Z6762 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,Z7686,(R u79 Z341 79)⟩,⟨(R u30 Z1295 30),Z5453,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2342,(R Z6218 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3050 127),Z6880,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4524 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1494 u94 94),(R (R Z5729 u32 32) u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2526 113),Z6455,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3211,(R (R Z7048 u44 44) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z760 15),Z4900,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,(R Z5962 u82 82),Z1828,Z1828⟩,⟨(R (R Z2697 u84 84) u100 100),Z6662,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3392,(R Z7215 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R Z7262 u82 82),(R u65 Z26 65)⟩,⟨Z934,(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z934,Z934⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6006,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2753,Z6691,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7479 u44 44),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),Z5190,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2155,Z6132,Z2155,Z2155⟩,⟨(R u49 Z2920 49),Z6809,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4077 u32 32) u76 76) u96 96),Z7766,(R u1 Z415 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5538 u32 32) u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2374 u38 38),Z6264,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3107,(R Z6913 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z671,(R (R Z4562 u100 100) u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5751 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6540,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3249 127),Z7115,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R Z7291 u82 82),(R u1 Z43 1)⟩,⟨(R u20 Z979 20),Z5074,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u102 Z1967 102),Z6030,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2791 102),Z6723,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z276,Z3765,(R Z7626 u44 44),Z276⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R Z5365 u32 32) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2230,Z6164,Z2230,Z2230⟩,⟨Z2971,Z6840,Z2971,Z2971⟩⟩,⟨⟨Z475,Z4282,(R Z7811 u44 44),Z475⟩,⟨Z1390,(R (R Z5604 u32 32) u96 96),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6310,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3123,Z6944,Z3123,Z3123⟩⟩,⟨⟨(R Z722 u94 94),Z4764,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1733 u38 38),Z5828,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2598 49),Z6571,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3265 63),(R Z7163 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z7341,(R u65 Z116 65)⟩,⟨Z1053,Z5115,Z1053,Z1053⟩,⟨(R u104 Z2065 104),Z6064,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z2826 63),Z6746,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,Z7663,(R u15 Z305 15)⟩,⟨Z1274,(R Z5402 u106 106),Z1274,Z1274⟩,⟨Z2303,(R Z6196 u82 82),Z2303,Z2303⟩,⟨Z3013,Z6862,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z519 15),(R Z4474 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5683,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2503,Z6410,Z2503,Z2503⟩,⟨Z3177,(R Z7027 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4854 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,Z5879,Z1791,Z1791⟩,⟨(R u20 Z2660 20),Z6615,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3321,(R Z7186 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z163,Z3668,Z7395,Z163⟩,⟨(R u30 Z1085 30),(R Z5154 u100 100),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2109,Z6098,Z2109,Z2109⟩,⟨(R (R Z2884 u24 24) u40 40),Z6769,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3874,Z7737,Z353⟩,⟨(R u30 Z1299 30),(R (R Z5458 u32 32) u96 96),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2347,(R Z6223 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3061 127),(R Z6884 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4530 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1499,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z6473 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3220,Z7056,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z767 15),(R Z4938 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5967,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2701 49),Z6668,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3399,(R Z7226 u82 82),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35941 ok35941)
