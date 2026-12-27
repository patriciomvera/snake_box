import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s34146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 6936723446222775697420) (lf 57349)) (node (lf 12953329821) (lf 963875879145439248) (lf 909834881834975280) (lf 12953329821)) (node (lf 47834057990151) (lf 1080963973643681844) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 1004411579695415334) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740061028098951421958) (lf 3309923) (lf 7231862348601457147924) (lf 9740061028098951421958)) (node (lf 101716168335497) (lf 963872580610506776) (lf 909830485801779260) (lf 101716168335497)) (node (lf 1071978770998050958) (lf 8265105231896812109908) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111225898279995991730552880) (lf 1004418177570586674) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013707411) (lf 10469531676) (lf 747687705076613156) (lf 12013707411)) (node (lf 3557187621) (lf 1117015863359963164) (lf 3557187621) (lf 3557187621)) (node (lf 5839151175) (lf 666609717040283660) (lf 5839151175) (lf 5839151175)) (node (lf 8658067517) (lf 111057050402890) (lf 8658067517) (lf 8658067517))) (node (node (lf 51131384569869) (lf 85763786211344) (lf 6936804525309719674918) (lf 51131384569869)) (node (lf 7010609527555859234970) (lf 16644522042) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232471708) (lf 1004413777510744084) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3285391) (lf 6936714436824497684488) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3342661) (lf 76971183046668) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 136353803845648) (lf 1062970465587003440) (lf 88255274414891845003001860)) (node (lf 1622152) (lf 1080981565829988404) (lf 1622152) (lf 1622152)) (node (lf 7181262891) (lf 882810541734133802) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3539313) (lf 891794094777827348) (lf 11476885643)) (node (lf 1053944578863022218) (lf 1080981565829988376) (lf 107759119499332) (lf 1053944578863022218)) (node (lf 63228026200147) (lf 9298167937122211463254) (lf 63228026200147) (lf 63228026200147)) (node (lf 16309182643) (lf 1062972119954849848) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237074) (lf 13825761358) (lf 1062939679261065252) (lf 83418980840616371656237074)) (node (lf 93696104730989123407757334) (lf 1134999473396023336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189122443116568) (lf 860288693293219852) (lf 189122443116568) (lf 189122443116568)) (node (lf 1139548160517701820) (lf 122610311200848) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 121506840682637) (lf 954848888546885648) (lf 8707773021182350671910) (lf 121506840682637)) (node (lf 11658900734477227950108) (lf 123159530176596) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564941984) (lf 1004393987374891044) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490065) (lf 846751500763267080) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 8707691942095406694412) (lf 10000343173)) (node (lf 127005338443943) (lf 11274616856) (lf 945853783786258482) (lf 127005338443943)) (node (lf 8634058124478159274122) (lf 7822347334334842257472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091621) (lf 122608700391472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973579) (lf 3383707) (lf 7305739396888977145876) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 119857237147676) (lf 1062960569982451786) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 738665112055087112) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 909834883244310596) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 131952334995508) (lf 846766895268331556) (lf 12282159251)) (node (lf 35737953558581) (lf 9298167911833444024360) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321755) (lf 945832893937762316) (lf 6510321755) (lf 6510321755)) (node (lf 2105535) (lf 120953259155548) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 13825064976) (lf 8707746001783609655338) (lf 221199)) (node (lf 1581247) (lf 138554572243056) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 891817740586237988) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 7231970428395444469768) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3342681) (lf 8117477196528920117260) (lf 10134560903)) (node (lf 57727649128487) (lf 2031640) (lf 8117477220718175928376) (lf 57727649128487)) (node (lf 7315529741) (lf 1117009269645541454) (lf 7315529741) (lf 7315529741)) (node (lf 16175194287) (lf 129749620613168) (lf 16175194287) (lf 16175194287))) (node (node (lf 44533509398541) (lf 131948912074768) (lf 7748515297854340235284) (lf 44533509398541)) (node (lf 63225878470707) (lf 8043645193033766928412) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704818709) (lf 909832137216704520) (lf 5704818709) (lf 5704818709)) (node (lf 8389615707) (lf 1004413780866187334) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 1008919577168183374) (lf 8707809048879858073636) (lf 6107389979)) (node (lf 1116998273120780456) (lf 13825065012) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 8389369885) (lf 1004396185324437524) (lf 8389369885) (lf 8389369885)) (node (lf 8657969217) (lf 630578719991365640) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564823) (lf 1080959575597105168) (lf 882806686598234160) (lf 1564823)) (node (lf 1153027620231119008) (lf 1116998272381616174) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 893029) (lf 1062954526426628132) (lf 893029) (lf 893029)) (node (lf 3326251) (lf 6567707499954620760076) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 8707610877302113878028) (lf 90119)) (node (lf 303139) (lf 954876376337989648) (lf 1062957271447273520) (lf 303139)) (node (lf 14430101703) (lf 954865381221548084) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 1004418176765280294) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368171745412) (lf 3228009) (lf 8707601874500905631764) (lf 92368171745412)) (node (lf 101166412513416) (lf 981890277923356696) (lf 103361072988220) (lf 101166412513416)) (node (lf 7583965263) (lf 1117012568583127124) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541484) (lf 1062954527366152242) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013756563) (lf 783718705078321192) (lf 7231889378995314442276) (lf 12013756563)) (node (lf 3825639461) (lf 105564391079976) (lf 3825639461) (lf 3825639461)) (node (lf 1108007568553951430) (lf 1004392886252634124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672121417788) (lf 1004418179181199434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 3489857552) (lf 7453331373773036159014) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 117660629778496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 945860935041040404) (lf 778327) (lf 778327)) (node (lf 3482023) (lf 747672308155727880) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1062926485121531916) (lf 1089541)) (node (lf 125355601207458) (lf 1080987063388209168) (lf 8117396152626348228658) (lf 125355601207458)) (node (lf 7181295691) (lf 8855301946572114755638) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 1004411579963850794) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3309941) (lf 990873288056373268) (lf 1155085)) (node (lf 25841409253391) (lf 136354475016216) (lf 1062957271447568452) (lf 25841409253391)) (node (lf 63228026183699) (lf 9298167939321234718810) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389304373) (lf 891817742196850748) (lf 8389304373) (lf 8389304373))) (node (node (lf 117108525670547) (lf 15033720928) (lf 7453286336677250744356) (lf 117108525670547)) (node (lf 101717107859607) (lf 7600923341861002149928) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1004406080392364044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 129749620490303) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730837) (lf 11274616848) (lf 1062940778772955174) (lf 121508719730837)) (node (lf 139101174472861) (lf 123159664394326) (lf 139101174472861) (lf 139101174472861)) (node (lf 942181) (lf 105014366699556) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 74773770403848) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3195219) (lf 7748479264659274694668) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 136350716461080) (lf 1062947375842918450) (lf 6715398561535624495238)) (node (lf 5436432397) (lf 8855392024062220468288) (lf 5436432397) (lf 5436432397)) (node (lf 138554573168874) (lf 111057050353712) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301985295) (lf 92369915805712) (lf 8117396136133673811988) (lf 5301985295)) (node (lf 35737416622097) (lf 138548935098396) (lf 120953259130960) (lf 35737416622097)) (node (lf 8929206034056095482002) (lf 860280996443275272) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 945863680263340100) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905047) (lf 1080963977066709046) (lf 8707709969688055742500) (lf 14429905047)) (node (lf 35737953558553) (lf 100067235512366) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 105012756545548) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 1062972122370768988) (lf 2056383) (lf 2056383))) (node (node (lf 778255) (lf 15033171984) (lf 93465468338218) (lf 778255)) (node (lf 1581121) (lf 864786790262145070) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1004413778584485924) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8117414143935113560072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 990868890010124300) (lf 13355835527)) (node (lf 31339370061861) (lf 981880382318559256) (lf 101162049732664) (lf 31339370061861)) (node (lf 7315628045) (lf 8855401038958056620110) (lf 7315628045) (lf 7315628045)) (node (lf 16040911023) (lf 1004406082942500914) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907429028706310520840) (lf 10939170840) (lf 8707773011286746021908) (lf 82209907429028706310520840)) (node (lf 133603213631667) (lf 7896134290838605381660) (lf 133603213631667) (lf 133603213631667)) (node (lf 5704818709) (lf 945830694914506760) (lf 5704818709) (lf 5704818709)) (node (lf 16980599019) (lf 945864786217418822) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 1135020366734786638) (lf 801731996492890150) (lf 14698127515)) (node (lf 136352328261800) (lf 15033172020) (lf 136352328261800) (lf 136352328261800)) (node (lf 123709890977949) (lf 1004400583371014164) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 6051198663690790535176) (lf 17249050849) (lf 17249050849))) (node (node (lf 8191210140627507527822) (lf 105557411659792) (lf 990893079265738800) (lf 8191210140627507527822)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 827429) (lf 1004396186532397094) (lf 827429) (lf 827429)) (node (lf 3211569) (lf 666609717644263436) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 765688909446594572) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 136353266909200) (lf 990902974870536240) (lf 1351843)) (node (lf 14430036103) (lf 136352327270452) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040680) (lf 1062954526560845862) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2885902347) (lf 3178861) (lf 747678908983590932) (lf 2885902347)) (node (lf 10994736874783047434250) (lf 963883575726948376) (lf 990895279094595644) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 1117024663211212884) (lf 62127843434513) (lf 62127843434513)) (node (lf 974963) (lf 1004410481391730744) (lf 974963) (lf 974963))) (node (node (lf 1220629) (lf 864783498371137576) (lf 828752495148138532) (lf 1220629)) (node (lf 4094074901) (lf 16644374568) (lf 4094074901) (lf 4094074901)) (node (lf 6510272597) (lf 765688908842614796) (lf 6510272597) (lf 6510272597)) (node (lf 141304224653533) (lf 111057654505546) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 103914386186389) (lf 117653515730960) (lf 846767996390572070) (lf 103914386186389)) (node (lf 68723839311931) (lf 16644571200) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827031) (lf 990873288258060308) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 747672310303211528) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 801717706465624076) (lf 4630585349)) (node (lf 30239724216359) (lf 1135039055815114768) (lf 8707709977384637136946) (lf 30239724216359)) (node (lf 129207314800843) (lf 8855401025763917086774) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 105015306240048) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3187075) (lf 6936777493816350752788) (lf 9887580933094851559428)) (node (lf 91277957943849737030778894) (lf 95667980976156) (lf 1062958370959196230) (lf 91277957943849737030778894)) (node (lf 102158438020455122562727954) (lf 105012756471820) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1675401740256182324) (lf 1004418178241675324) (lf 1675401740256182324) (lf 1675401740256182324))) (node (node (lf 116558702747794) (lf 2031779) (lf 8707664933691781955620) (lf 116558702747794)) (node (lf 135801968418983) (lf 1117005968560472104) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 891817738975625228) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 1004423677276291154) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 1008898681950502928) (lf 6789203553321033809962) (lf 8117414157133615939732)) (node (lf 1135012671898730652) (lf 123159932829786) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843843) (lf 1004400584444756004) (lf 843843) (lf 843843)) (node (lf 3424537) (lf 801715507442368520) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 7453367388276404027404) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 12482723864) (lf 7453367412465659838520) (lf 8486322024707295297670)) (node (lf 7315628107) (lf 1117010368217661504) (lf 7315628107) (lf 7315628107)) (node (lf 7584211051) (lf 6375997488) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 102265520603152) (lf 7453331363877431509012) (lf 13892706439)) (node (lf 62126769446953) (lf 9297942725255005323292) (lf 1062970465587101788) (lf 62126769446953)) (node (lf 5704933397) (lf 860285394489851912) (lf 5704933397) (lf 5704933397)) (node (lf 9150697582724241866934) (lf 107764958167108) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677893641) (lf 1008908582051905594) (lf 8707745998485074772004) (lf 1677893641)) (node (lf 31339638497305) (lf 117659421818926) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321749) (lf 1062926485121916940) (lf 6510321749) (lf 6510321749)) (node (lf 1958111) (lf 5460866824533992112136) (lf 1958111) (lf 1958111))) (node (node (lf 1319055) (lf 95661001654288) (lf 846774590507466800) (lf 1319055)) (node (lf 96718788228421268288176160) (lf 8264961095818015064110) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990851) (lf 945860936114782244) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 882780300735184904) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 8707809035685718540300) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 1135002771930857496) (lf 7453367414664683094076) (lf 57728185999397)) (node (lf 44535523139655) (lf 8855419053356566134862) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946281) (lf 891817741525762098) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1204243) (lf 102259078152216) (lf 8117513229723985657876) (lf 1204243)) (node (lf 1089973376418857106) (lf 8265096193911231774748) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510330671253) (lf 1004423672310235144) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 990900776048754758) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 136353669611555) (lf 91264834207782) (lf 14698111115)) (node (lf 32439015923739) (lf 105565330604086) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218709) (lf 882810540257738772) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249018049) (lf 6936642379230459625480) (lf 17249018049) (lf 17249018049))) (node (node (lf 4362346525) (lf 119852807651344) (lf 891816085010481200) (lf 4362346525)) (node (lf 1728707) (lf 8265123225404600696878) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1004400584578973734) (lf 15369543845) (lf 15369543845)) (node (lf 3195187) (lf 6567779557548658819084) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 846753699786522636) (lf 1335429)) (node (lf 1351717) (lf 136353669611536) (lf 6979977264) (lf 1351717)) (node (lf 1622212) (lf 1135020364117164084) (lf 1622212) (lf 1622212)) (node (lf 1621357445551783976) (lf 1004400584847409194) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 11476770955) (lf 3408241) (lf 801722100888240148) (lf 11476770955)) (node (lf 129204361715851) (lf 136353266909208) (lf 8117477227315245695044) (lf 129204361715851)) (node (lf 62128917192721) (lf 1117012568717344854) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 105015709139000) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 1335348) (lf 909817289648767012) (lf 46732801155093)) (node (lf 30239992635415) (lf 1116988376374165544) (lf 30239992635415) (lf 30239992635415)) (node (lf 189122443133012) (lf 122604942131212) (lf 189122443133012) (lf 189122443133012)) (node (lf 1153060609606910172) (lf 1062972121162809418) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88521223348365) (lf 10469212176) (lf 882796793409601574) (lf 88521223348365)) (node (lf 35738221977629) (lf 131955220676686) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095471648) (lf 122605479460884) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375377) (lf 765686710423339016) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 7453313345080875483148) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 864776894657298456) (lf 891810588123512882) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 9298023806540972556346) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194661) (lf 103360468844592) (lf 7584194661) (lf 7584194661))) (node (node (lf 10470137994) (lf 3416479) (lf 801722104512135188) (lf 10470137994)) (node (lf 855780147877691534) (lf 105563585773596) (lf 945866979402203210) (lf 855780147877691534)) (node (lf 133605361361107) (lf 860268901815189512) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986896951) (lf 891820491177246788) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 1080959579020197934) (lf 828752498369429540) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1117012565630337064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 909804096918732812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 1062964973599031378) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 426000) (lf 7453331375972059414570) (lf 270363)) (node (lf 532543) (lf 131956428636256) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1004406082002976804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 7453313342881852227592) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 8707745985290935238668) (lf 4764803079)) (node (lf 22542605918217) (lf 14362001432) (lf 882806689014251576) (lf 22542605918217)) (node (lf 7315529797) (lf 7896161339924160348238) (lf 7315529797) (lf 7315529797)) (node (lf 7449731119) (lf 120952655151152) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854089) (lf 116561319460880) (lf 846758100785922068) (lf 26939175854089)) (node (lf 11216124835161333678120) (lf 1134992876326256668) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5704933397) (lf 882810539452432392) (lf 5704933397) (lf 5704933397)) (node (lf 16712122552) (lf 1062957271447494724) (lf 16712122552) (lf 16712122552))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 945846087204864036) (lf 1269787)) (node (lf 136902151184567) (lf 138550143057966) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 1004392886789505044) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 6567671468958578475016) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 954858784151683088) (lf 990889780730806320) (lf 1269903)) (node (lf 869299194305118368) (lf 7822284274044454305838) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315726437) (lf 990882084351082532) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 1062924286098538504) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 738671705970737172) (lf 22541666230281)) (node (lf 57727649128457) (lf 138546787024920) (lf 891816085681651772) (lf 57727649128457)) (node (lf 113813078204559) (lf 1117015866715406414) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695729) (lf 1004413779524010034) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570207763) (lf 117653515821080) (lf 6789149506826970382372) (lf 5570207763)) (node (lf 3825639475) (lf 8265105201110486532124) (lf 3825639475) (lf 3825639475)) (node (lf 117112082825364) (lf 1062954524547579912) (lf 117112082825364) (lf 117112082825364)) (node (lf 8389615725) (lf 1062958376529264710) (lf 8389615725) (lf 8389615725))) (node (node (lf 18143888187405) (lf 136353803845667) (lf 6936777503711955402790) (lf 18143888187405)) (node (lf 103916399648939) (lf 16644489270) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520916) (lf 891794096455729172) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9482761497348356702400) (lf 6125057697579801018376) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6509830169) (lf 864791188308672528) (lf 990895278289027120) (lf 6509830169)) (node (lf 14295801989) (lf 9298167915131978907694) (lf 14295801989) (lf 14295801989)) (node (lf 7986815079) (lf 1004406082137194534) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 738667310071709708) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 7231871351402665394188) (lf 90117)) (node (lf 15100813469) (lf 1008911876090232848) (lf 107757508788272) (lf 15100813469)) (node (lf 12027736550504854511682) (lf 136351656099892) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 1004413778718703654) (lf 16040911047) (lf 16040911047))) (node (node (lf 9740061028098951421956) (lf 3342691) (lf 7453223277486374420500) (lf 9740061028098951421956)) (node (lf 101716168319113) (lf 136351924568088) (lf 8707773033276978577468) (lf 101716168319113)) (node (lf 1071978770998018190) (lf 8855401042256591503444) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541484) (lf 990896933328093234) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 8707610890496253411364) (lf 14161191059)) (node (lf 3557187605) (lf 9298167905236374257692) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038389123694614) (lf 1004384090159480844) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389501021) (lf 122609103142986) (lf 8389501021) (lf 8389501021))) (node (node (lf 85835946946058649289785356) (lf 92361661284368) (lf 828753597881057318) (lf 85835946946058649289785356)) (node (lf 9224227824150620029098) (lf 138550948364346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 105013293219860) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 738665111048454152) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3162439) (lf 945832893065068556) (lf 1335435)) (node (lf 10773348927598900822020) (lf 1135024762163740688) (lf 129749620686896) (lf 10773348927598900822020)) (node (lf 1605768) (lf 1135024762163740724) (lf 1605768) (lf 1605768)) (node (lf 16040960235) (lf 882798991828877354) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3178869) (lf 909808493555744788) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 136353803845656) (lf 1062957271447371844) (lf 8633913991695749628042)) (node (lf 50033483997203) (lf 1117024663345430614) (lf 50033483997203) (lf 50033483997203)) (node (lf 1126035163082014898) (lf 882810542942093372) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 83418980840614172431630340) (lf 14228414548) (lf 6789203550022498926628) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 7600878305864728363048) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1004403881369075724) (lf 1794139) (lf 1794139)) (node (lf 1153060608667254972) (lf 12818645072) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 121508719763613) (lf 963856087935844368) (lf 945847186716491814) (lf 121508719763613)) (node (lf 106115557187741) (lf 131955623329876) (lf 106115557187741) (lf 106115557187741)) (node (lf 140752589668512) (lf 860280998322323492) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522833) (lf 882780298319101960) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 7231970430594467725324) (lf 11074084997)) (node (lf 100616656707719) (lf 92362466721816) (lf 990889780731052082) (lf 100616656707719)) (node (lf 5436432453) (lf 7896134310629814681664) (lf 5436432453) (lf 5436432453)) (node (lf 1135039063399416036) (lf 108864469516336) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973575) (lf 3506559) (lf 7453313349478921994260) (lf 1140973575)) (node (lf 35737416622121) (lf 123155772080156) (lf 990907372917112912) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 1004392885984198664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 1004413780731969604) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642899) (lf 864791194952532022) (lf 7748479277853414228004) (lf 14429642899)) (node (lf 31339772813353) (lf 1117024660258422824) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 1004418175020449804) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 122610311299164) (lf 2056439) (lf 2056439))) (node (node (lf 778267) (lf 14227767312) (lf 909820588586516522) (lf 778267)) (node (lf 1564859) (lf 16913465468) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 1004411579561197604) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 7453331357280361742344) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 909804097522712588) (lf 11208302727)) (node (lf 31338833174537) (lf 16912449560) (lf 8707773031077955321912) (lf 31338833174537)) (node (lf 7315628101) (lf 9298113889528636407886) (lf 7315628101) (lf 7315628101)) (node (lf 16040943823) (lf 129757338239024) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398537) (lf 286744) (lf 8117450179329202356244) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 8265006121918684200988) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 696341) (lf 1004413776705437704) (lf 696341) (lf 696341)) (node (lf 8389615675) (lf 108864469598278) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 1008919579315667022) (lf 8707854084876131860516) (lf 10537361555)) (node (lf 136352328261814) (lf 14227767348) (lf 136352328261814) (lf 136352328261814)) (node (lf 105181121531399715726983196) (lf 105013292957716) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8657838145) (lf 8117197971152999383048) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826967) (lf 136351119163408) (lf 891813885987192880) (lf 1826967)) (node (lf 565315) (lf 9298023799943902789678) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1062939679261450276) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 6789068428839538032652) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 765688905688498188) (lf 155655)) (node (lf 319523) (lf 963883575726948368) (lf 108857020432432) (lf 319523)) (node (lf 15503843527) (lf 1135009369000722484) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3260777) (lf 747678905225494548) (lf 1138699)) (node (lf 101166412497032) (lf 1008911876090232856) (lf 1062952873400860732) (lf 101166412497032)) (node (lf 5436465169) (lf 8855446078252865290324) (lf 5436465169) (lf 5436465169)) (node (lf 17181843694) (lf 1062972119552196658) (lf 17181843694) (lf 17181843694))) (node (node (lf 14161240211) (lf 92369915904040) (lf 765702101975515172) (lf 14161240211)) (node (lf 3825639445) (lf 117659019165736) (lf 3825639445) (lf 3825639445)) (node (lf 999917328870719638) (lf 860278797688422412) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067180253) (lf 990902975072010314) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663780156267462668) (lf 100059182202896) (lf 846767994779959334) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 119859653066816) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 945837291984273428) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 6567788562548890320904) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3342663) (lf 6936777489418304241676) (lf 872488965)) (node (lf 1026913085091496068) (lf 136354475016208) (lf 7231970451485188653106) (lf 1026913085091496068)) (node (lf 58829979639883) (lf 1116998272918487094) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 909832139498405930) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957195) (lf 3342709) (lf 81370840170516) (lf 1140957195)) (node (lf 61026049810471) (lf 136355548889112) (lf 909835983359918150) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 1117024664016519264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1675407238753976404) (lf 1004411581171810364) (lf 1675407238753976404) (lf 1675407238753976404))) (node (node (lf 117108525670533) (lf 16107462768) (lf 801730898994544676) (lf 117108525670533)) (node (lf 135802102669479) (lf 8855301938875533361192) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 882810539720867852) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 129749620613200) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730829) (lf 92362466721808) (lf 1062940778773151782) (lf 121508719730829)) (node (lf 105565801365660) (lf 131955757547606) (lf 105565801365660) (lf 105565801365660)) (node (lf 827459) (lf 90166329212964) (lf 827459) (lf 827459)) (node (lf 3293461) (lf 1062924286098276360) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 8117414146134136815628) (lf 13221601413)) (node (lf 8486322024707362447522) (lf 11677319192) (lf 846777890384609336) (lf 8486322024707362447522)) (node (lf 6241738821) (lf 1117009268706017344) (lf 6241738821) (lf 6241738821)) (node (lf 138554371817700) (lf 122609103093808) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 1335312) (lf 828743702276407316) (lf 11745222795)) (node (lf 62126769446959) (lf 783712100559470620) (lf 1062970465587003472) (lf 62126769446959)) (node (lf 1744981) (lf 1004396184519131144) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1004418178778546244) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870385950048390) (lf 136351656992822) (lf 7453367401470543560740) (lf 963870385950048390)) (node (lf 31339772715033) (lf 102266258800686) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389369947) (lf 76972794044428) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 129755190755432) (lf 2023663) (lf 2023663))) (node (node (lf 86441664369572614215221262) (lf 16107044880) (lf 1062942977796210730) (lf 86441664369572614215221262)) (node (lf 35738222010417) (lf 954858784151732270) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892515) (lf 105014366961700) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 846751503716155400) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 76972793921548) (lf 11208417415)) (node (lf 26940786647049) (lf 1008901980485435416) (lf 1062950674377605176) (lf 26940786647049)) (node (lf 12249124504285802479628) (lf 1117010369157185614) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040714415) (lf 882810542271004722) (lf 16040714415) (lf 16040714415))) (node (node (lf 82209907429036952849072140) (lf 100059182293016) (lf 990873288056635412) (lf 82209907429036952849072140)) (node (lf 837769598262853778) (lf 8043708243428550230044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785989) (lf 1004418174752014344) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599003) (lf 945864779774967878) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 981901277938794580) (lf 828753594659766310) (lf 12550627475)) (node (lf 1531963) (lf 16107044916) (lf 1531963) (lf 1531963)) (node (lf 139103053766869) (lf 860288693830090772) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050817) (lf 666607514862911496) (lf 17249050817) (lf 17249050817))) (node (node (lf 1318945) (lf 113254932578320) (lf 101162049536048) (lf 1318945)) (node (lf 1614019) (lf 8855401021365870575662) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 105014500917286) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 8707529812508821061644) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 8707628891700623392780) (lf 1106053)) (node (lf 1368227) (lf 963886874261880848) (lf 1062960569982206000) (lf 1368227)) (node (lf 127008023109831) (lf 1135012667535654964) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 1062972118746890278) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3244397) (lf 8707610881700160389140) (lf 5033517067)) (node (lf 10994736881380117200906) (lf 981897974504865816) (lf 8707854098070271393852) (lf 10994736881380117200906)) (node (lf 7584096337) (lf 9298239993616737894484) (lf 7584096337) (lf 7584096337)) (node (lf 942163) (lf 891817741928415288) (lf 942163) (lf 942163))) (node (node (lf 29139004465171) (lf 1008898686447255592) (lf 846766893926055972) (lf 29139004465171)) (node (lf 3557072917) (lf 138549740404776) (lf 3557072917) (lf 3557072917)) (node (lf 5839167513) (lf 1004396184787566604) (lf 5839167513) (lf 5839167513)) (node (lf 141304224653501) (lf 122609103339594) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386186381) (lf 123151744958480) (lf 8707709970787567370278) (lf 103914386186381)) (node (lf 33539064504349) (lf 138551351017536) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 1004423673115541524) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 747672311913824264) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3293515) (lf 8707664920497642422284) (lf 1409392645)) (node (lf 30239724199943) (lf 138555109113872) (lf 882803388868755506) (lf 30239724199943)) (node (lf 120410416439435) (lf 8855446061760190873654) (lf 120410416439435) (lf 120410416439435)) (node (lf 1941613) (lf 122607492284464) (lf 1941613) (lf 1941613))) (node (node (lf 85771370446980) (lf 3219847) (lf 7231925398996240449556) (lf 85771370446980)) (node (lf 131403384971431) (lf 10469408796) (lf 990902974870585418) (lf 131403384971431)) (node (lf 120410953392339) (lf 860264503768612872) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936099872574701620) (lf 1004423675799896124) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 116558232961156) (lf 2031683) (lf 6936804524210208047140) (lf 116558232961156)) (node (lf 135801968320663) (lf 1117009267095404584) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 891789698409218060) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 115461539561554) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 1080956277062172688) (lf 6936777505910978658346) (lf 8117414157133615939724)) (node (lf 138551150198940) (lf 131956025983066) (lf 138551150198940) (lf 138551150198940)) (node (lf 843811) (lf 860288694903832612) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 8707664918298619166728) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 882782498147827724) (lf 7231862348606289805445)) (node (lf 1384489) (lf 12885426200) (lf 882806687403638840) (lf 1384489)) (node (lf 6241738765) (lf 8855446067257749012544) (lf 6241738765) (lf 6241738765)) (node (lf 7584211047) (lf 14965932080) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 105564055535632) (lf 846758099175309332) (lf 13892968591)) (node (lf 62125695639569) (lf 837755296490618908) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820755) (lf 1004400582565707784) (lf 6241820755) (lf 6241820755)) (node (lf 17181909238) (lf 107759119622212) (lf 17181909238) (lf 17181909238))) (node (node (lf 3825410069) (lf 1080966176089964602) (lf 909817290051633188) (lf 3825410069)) (node (lf 35737953443865) (lf 123156980039726) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057749) (lf 1062972117002059788) (lf 68725987057749) (lf 68725987057749)) (node (lf 1958079) (lf 6051162634893771505672) (lf 1958079) (lf 1958079))) (node (node (lf 1564833) (lf 819750793317302288) (lf 882803388063301680) (lf 1564833)) (node (lf 96718788228421268019740704) (lf 1116992774823395374) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990819) (lf 945846088077295652) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 909801898499457032) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3473761) (lf 990868890815528972) (lf 1122313)) (node (lf 57727112224777) (lf 105557411659800) (lf 8117450201319434911804) (lf 57727112224777)) (node (lf 100949364644900102929465358) (lf 1117012568180473934) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913457) (lf 891810589130145842) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1543675923) (lf 105557411520536) (lf 1062930883168501780) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 8855392004271011168284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120960574963908) (lf 105012488110088) (lf 120960574963908) (lf 120960574963908)) (node (lf 16846250203) (lf 1004423676470984774) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 1135023665269669972) (lf 91266444820518) (lf 14698373275)) (node (lf 67623924949035) (lf 116560447045686) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890928797) (lf 882786897200971796) (lf 123709890928797) (lf 123709890928797)) (node (lf 17248952545) (lf 666607517010395144) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830173) (lf 123151745187856) (lf 909830483788398640) (lf 6509830173)) (node (lf 1613893) (lf 9298140893534214635566) (lf 1613893) (lf 1613893)) (node (lf 129757741613220) (lf 860288695038050342) (lf 129757741613220) (lf 129757741613220)) (node (lf 3227955) (lf 6936714439023520940044) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 882782497342357516) (lf 1138823)) (node (lf 10773132748219717271556) (lf 1135023662652096528) (lf 129749620490288) (lf 10773132748219717271556)) (node (lf 13289160840) (lf 981901273039798324) (lf 13289160840) (lf 13289160840)) (node (lf 1925227) (lf 860288695306485802) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3457393) (lf 828743699055116308) (lf 13624254603)) (node (lf 837765199679471754) (lf 1080980466318344216) (lf 909834883848290372) (lf 837765199679471754)) (node (lf 12396716473473078771728) (lf 9298140915524447191126) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880243) (lf 945860937456959544) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004465157) (lf 12215148598) (lf 90165322580004) (lf 29139004465157)) (node (lf 65424633258023) (lf 819747494782468136) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549291054145634328) (lf 860285394758287372) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1153060609606910140) (lf 115455096930384) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103914654638229) (lf 783712100156669968) (lf 8707745999584586399782) (lf 103914654638229)) (node (lf 68723839311925) (lf 16644685902) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668572) (lf 1062930883168428052) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408145) (lf 8707628889501600137224) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 828739302619283468) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 1008892084880637976) (lf 909824986633027634) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 8265105217603160948794) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389533805) (lf 122608163455024) (lf 8389533805) (lf 8389533805))) (node (node (lf 85771370446980) (lf 3506557) (lf 8707664924895688933396) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 113260167282716) (lf 8707809069770579001418) (lf 1071961176664260774)) (node (lf 120410819158163) (lf 666607518017028104) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986798647) (lf 891820484734795844) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 100066497314868) (lf 8707691955289546227748) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 9298140890235679752232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 1004413776973873164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 1062964968028889170) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 12214255632) (lf 7453367404769078444074) (lf 270351)) (node (lf 516155) (lf 16644833376) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 882810541331480612) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 828737103596027912) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3227993) (lf 891789697402585100) (lf 4764852231)) (node (lf 57727112241189) (lf 14630469656) (lf 8707746009480191049784) (lf 57727112241189)) (node (lf 5436383245) (lf 8043735292514105196622) (lf 5436383245) (lf 5436383245)) (node (lf 16175194347) (lf 122610311200816) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898505) (lf 123156241842192) (lf 8707709960891962720276) (lf 44531361898505)) (node (lf 1466419) (lf 7084387479601361141788) (lf 1466419) (lf 1466419)) (node (lf 6241820741) (lf 1004410478170505224) (lf 6241820741) (lf 6241820741)) (node (lf 140754200477880) (lf 1062972120760156228) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3959660571) (lf 1080969474624847936) (lf 990882084149657636) (lf 3959660571)) (node (lf 136901614297257) (lf 12214255668) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 860278798225293332) (lf 8389369941) (lf 8389369941)) (node (lf 8658067553) (lf 6789032397843495747592) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564827) (lf 963865983540641808) (lf 97863514603568) (lf 1564827)) (node (lf 1153027620231151800) (lf 7896071250339426730030) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 860261) (lf 1004423674189283364) (lf 860261) (lf 860261)) (node (lf 3195179) (lf 1062924286098735112) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9739988966106397196292) (lf 3162467) (lf 6567779561946705330196) (lf 9739988966106397196292)) (node (lf 57728185999369) (lf 1080963973643681816) (lf 8117459208518689669180) (lf 57728185999369)) (node (lf 131405532717199) (lf 1117024662808559694) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722499121) (lf 97862910869554) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570453523) (lf 131952334995480) (lf 6936723459416915230756) (lf 5570453523)) (node (lf 33538661834789) (lf 8265123215508996046876) (lf 33538661834789) (lf 33538661834789)) (node (lf 990909030104334484) (lf 1062924286098661384) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389615709) (lf 1062958370959122502) (lf 8389615709) (lf 8389615709))) (node (node (lf 33537050976269) (lf 136353804476502) (lf 7231925408891845099558) (lf 33537050976269)) (node (lf 138001394393267) (lf 105565599039546) (lf 138001394393267) (lf 138001394393267)) (node (lf 1008927827197329564) (lf 1004411578487455764) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3162371) (lf 738665108900970504) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 136351656099856) (lf 103361072824368) (lf 4362346513)) (node (lf 15369543813) (lf 1117024660661076014) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 882810541465698342) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 738667311682322444) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 747674509326467084) (lf 155653)) (node (lf 15101075617) (lf 136352327270416) (lf 990899676335603760) (lf 15101075617)) (node (lf 12027736546106338197510) (lf 1135007169977434164) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 122606687223846) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520455) (lf 3178857) (lf 738671708118220820) (lf 11342520455)) (node (lf 101166412513444) (lf 927847081589604376) (lf 945859281344397372) (lf 101166412513444)) (node (lf 8781650092016033906830) (lf 1117010369559838804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 1004423675128807474) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013723795) (lf 1080953531236483100) (lf 6789167521225479897124) (lf 12013723795)) (node (lf 4094107701) (lf 95668786282536) (lf 4094107701) (lf 4094107701)) (node (lf 135804116164807) (lf 860277698176778252) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389500989) (lf 945866985240674378) (lf 8389500989) (lf 8389500989))) (node (node (lf 85837127537679366701088780) (lf 196624) (lf 7231970444888118886438) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 113262583201856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794719) (lf 81370236452884) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 738665112659066888) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3211591) (lf 990868890009862156) (lf 1335443)) (node (lf 125905424130181) (lf 1008926169741606928) (lf 6936804531906789441586) (lf 125905424130181)) (node (lf 1663051) (lf 1008926169741606964) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1004410480452206634) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3195253) (lf 81369229557780) (lf 13624500363)) (node (lf 1433647) (lf 136354072313880) (lf 8117513256112264724548) (lf 1433647)) (node (lf 63227623530515) (lf 8855446081551400173658) (lf 63227623530515) (lf 63227623530515)) (node (lf 8389550133) (lf 882808887433527356) (lf 8389550133) (lf 8389550133))) (node (node (lf 83418980840616371454885892) (lf 14362632278) (lf 6936777502612443775012) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 8855256902879259574312) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 860290892316508172) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 6980100176) (lf 1056891) (lf 1056891))) (node (node (lf 103914386137229) (lf 1008892084880637968) (lf 990883183661285414) (lf 103914386137229)) (node (lf 139101174472891) (lf 16644735060) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 74772159791112) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 7305757406889440149516) (lf 13221568645)) (node (lf 127005875314855) (lf 927833887449874456) (lf 97863514849330) (lf 127005875314855)) (node (lf 6241787979) (lf 8043708263219759530048) (lf 6241787979) (lf 6241787979)) (node (lf 1135039063399416036) (lf 122608834625584) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154255887) (lf 3539327) (lf 828743700665794580) (lf 3154255887)) (node (lf 26941189333009) (lf 131951865233436) (lf 115455700910160) (lf 26941189333009)) (node (lf 8929188018558074372242) (lf 860278797419986952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 107758515519556) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159239) (lf 927841589735833654) (lf 8117414159328276348964) (lf 12282159239)) (node (lf 31339772813337) (lf 1135043456814514216) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 990868890211549196) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 1062970471157170268) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 14362001424) (lf 8707773023381373927466) (lf 188431)) (node (lf 1564855) (lf 819750793317351470) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 909832139095752740) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 846751502105542664) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 8707773006888699510796) (lf 13355786375)) (node (lf 57728185999399) (lf 864786790262095896) (lf 945857082321141816) (lf 57728185999399)) (node (lf 6241689613) (lf 8043744299713359953998) (lf 6241689613) (lf 6241689613)) (node (lf 16040943791) (lf 860288695843356722) (lf 16040943791) (lf 16040943791))) (node (node (lf 82208726765350394861289480) (lf 1335320) (lf 8707745989688981749780) (lf 82208726765350394861289480)) (node (lf 92487031319405306755432466) (lf 9298023790048298139676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241820741) (lf 74773166686216) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 108858027147334) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 1080977171206242382) (lf 1062939679261524004) (lf 10537361547)) (node (lf 136351858475176) (lf 14362001460) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890978005) (lf 122605479002132) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050873) (lf 630578721601978376) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564815) (lf 1135002771930857488) (lf 909828284765110320) (lf 1564815)) (node (lf 581699) (lf 8043708253324154880046) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1062972118612672548) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 6936642381429482881036) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 7231889365801174908940) (lf 155659)) (node (lf 352291) (lf 981897974504865808) (lf 1062958370958917680) (lf 352291)) (node (lf 13893165191) (lf 954868679756480564) (lf 13893165191) (lf 13893165191)) (node (lf 1108016365720617126) (lf 105014501376038) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 2885787659) (lf 3309929) (lf 6936723450620822208532) (lf 2885787659)) (node (lf 32438747488267) (lf 1080969471201902616) (lf 8117513251714218213436) (lf 32438747488267)) (node (lf 62128917192783) (lf 1117015867118059604) (lf 62128917192783) (lf 62128917192783)) (node (lf 17181843692) (lf 1004406083345154104) (lf 17181843692) (lf 17181843692))) (node (node (lf 14161436819) (lf 819747502097350696) (lf 8707628904894762926116) (lf 14161436819)) (node (lf 33538661720085) (lf 123156577386536) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108007568553951382) (lf 1004393985764278284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067180221) (lf 1004423676739420234) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736230924) (lf 105557411430416) (lf 7748479278952925855782) (lf 85837127663781805736230924)) (node (lf 35738222026805) (lf 123158187999296) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843423) (lf 1004418175557320724) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 6936723444023752441864) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 7231925394598193938444) (lf 1409359877)) (node (lf 125355399856260) (lf 1135030259721961488) (lf 846774591849726002) (lf 125355399856260)) (node (lf 50033081278475) (lf 1117005969499996214) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 93464864358442) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946263563) (lf 3252619) (lf 1062930883168043028) (lf 1946263563)) (node (lf 91277957943850287122169870) (lf 138555109113880) (lf 108858631127110) (lf 91277957943850287122169870)) (node (lf 102157552558725185994768402) (lf 9298240000213807661152) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1675407238753976372) (lf 1004413780195098684) (lf 1675407238753976372) (lf 1675407238753976372))) (node (node (lf 85771907383428) (lf 16107044931) (lf 8117369123332002562084) (lf 85771907383428)) (node (lf 135802102669463) (lf 1116998271978962984) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139091) (lf 882782499154460684) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 129757338239056) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 819747494782369808) (lf 846770192460939306) (lf 6936696433977169445004)) (node (lf 138551351550138) (lf 16644751446) (lf 138551351550138) (lf 138551351550138)) (node (lf 876647) (lf 122606552743972) (lf 876647) (lf 876647)) (node (lf 3326229) (lf 6936777487219280986120) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 846753702739410956) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 426008) (lf 846777891995222072) (lf 8486285992611741450374)) (node (lf 7315480645) (lf 8043744292016778559552) (lf 7315480645) (lf 7315480645)) (node (lf 138554573168868) (lf 5369225264) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13892706443) (lf 10939170832) (lf 8707691946493453205524) (lf 13892706443)) (node (lf 62125695688721) (lf 8264925057125391384604) (lf 129749620686928) (lf 62125695688721)) (node (lf 5704933445) (lf 74773166424072) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 990899676537126980) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910025) (lf 864793393975787578) (lf 882795692287361060) (lf 1677910025)) (node (lf 35737953542185) (lf 105564793733166) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869853) (lf 122604942589964) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 129749620686943) (lf 2023647) (lf 2023647))) (node (node (lf 1319067) (lf 2031632) (lf 1062942977796407338) (lf 1319067)) (node (lf 96716463925156082222497824) (lf 1080959575597154350) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990891) (lf 90166329475108) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 8707709954294892953608) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 1062926485121794060) (lf 13355901063)) (node (lf 57727649128485) (lf 1080959575597105176) (lf 8707854095871248138296) (lf 57727649128485)) (node (lf 12249124504285802430476) (lf 9298122896727891165262) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8855513644349823500462) (lf 882803389875388466) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907429036952849072136) (lf 100066497314840) (lf 81370840432660) (lf 82209907429036952849072136)) (node (lf 1089973376620322978) (lf 1117005967755165724) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510330785941) (lf 990896930509520904) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 1004418178912763974) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 1008922875703066708) (lf 846767993437683750) (lf 14698111123)) (node (lf 33539064487979) (lf 2031668) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733455517) (lf 1004403881905946644) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018097) (lf 6567707497755597504520) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830105) (lf 116553870114832) (lf 1062950674377408560) (lf 2214830105)) (node (lf 1630403) (lf 1117010367009701934) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 122606686961702) (lf 15906676933) (lf 15906676933)) (node (lf 3326257) (lf 6125057699778824273932) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 801717702841729036) (lf 1138821)) (node (lf 1400995) (lf 1008922871206674448) (lf 115454224498736) (lf 1400995)) (node (lf 8486466157489704943750) (lf 981897974504865844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621353597059760168) (lf 105014769352746) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 9597722763) (lf 3285391) (lf 765693303735009300) (lf 9597722763)) (node (lf 102816082649227) (lf 1008919572671741976) (lf 1062952873401057340) (lf 102816082649227)) (node (lf 6510223377) (lf 8265123247394833252438) (lf 6510223377) (lf 6510223377)) (node (lf 942131) (lf 1004411580903374904) (lf 942131) (lf 942131))) (node (node (lf 29139004497941) (lf 136350717468712) (lf 882795691481890852) (lf 29139004497941)) (node (lf 1499191) (lf 8264925063722461151272) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 105012756086796) (lf 6510272537) (lf 6510272537)) (node (lf 141304224522429) (lf 1062960575552520266) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230797) (lf 131948911722512) (lf 7453367402570055188518) (lf 121506572230797)) (node (lf 68723570860085) (lf 116562057658446) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 105013293416468) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8707610875103090622472) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3342667) (lf 7231952416195958210572) (lf 2483134469)) (node (lf 56628540203047) (lf 10469212184) (lf 882803390479368242) (lf 56628540203047)) (node (lf 129206509461643) (lf 1117015865104793654) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 105015708942384) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 85771370446980) (lf 3375485) (lf 7305712375291212873748) (lf 85771370446980)) (node (lf 131403384971407) (lf 100066027552796) (lf 111057654382666) (lf 131403384971407)) (node (lf 133605092925651) (lf 630578720997998600) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407237814321204) (lf 103361073111100) (lf 1675407237814321204) (lf 1675407237814321204))) (node (node (lf 954848892909928580) (lf 2031811) (lf 828752496758816804) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 1117010366607048744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1004411577950584844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909407) (lf 115455701016658) (lf 909407) (lf 909407))) (node (node (lf 8117414155484147122316) (lf 136350716461072) (lf 801734197529428010) (lf 8117414155484147122316)) (node (lf 138551351550108) (lf 16644784218) (lf 138551351550108) (lf 138551351550108)) (node (lf 942187) (lf 1004403882979688484) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 6936804508817045258248) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3539287) (lf 8117450174931155845132) (lf 1105927)) (node (lf 26940786663461) (lf 13825064984) (lf 7748515317645549535288) (lf 26940786663461)) (node (lf 7315480589) (lf 1117015865775882304) (lf 7315480589) (lf 7315480589)) (node (lf 7584211023) (lf 115455096930352) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190347636870) (lf 113260637044752) (lf 7748479269057321205780) (lf 927837190347636870)) (node (lf 62126769446929) (lf 864776894657495068) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704933445) (lf 860288693024784392) (lf 5704933445) (lf 5704933445)) (node (lf 140754200477880) (lf 122608700686404) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 3825410057) (lf 136351925428282) (lf 909817291662245924) (lf 3825410057)) (node (lf 11511056563710483300376) (lf 131953073193006) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8389402717) (lf 860277698713649172) (lf 8389402717) (lf 8389402717)) (node (lf 1827007) (lf 6124949611188743929864) (lf 1827007) (lf 1827007))) (node (node (lf 1826977) (lf 837765192095219728) (lf 909824986230177840) (lf 1826977)) (node (lf 106115557171361) (lf 7084387489496965791790) (lf 106115557171361) (lf 106115557171361)) (node (lf 8929278100447367282850) (lf 1004418176631062564) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 990866690986868744) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 8707854071681992327180) (lf 13745036271623)) (node (lf 31339370061833) (lf 131948911951896) (lf 882808888037507132) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 9298140911126400680014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 70926084186217) (lf 1004411580500721714) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1812111379) (lf 105564055535640) (lf 747687701318516772) (lf 1812111379)) (node (lf 31339638579237) (lf 9298113862040845713436) (lf 31339638579237) (lf 31339638579237)) (node (lf 990909030104334484) (lf 74773770788872) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846119099) (lf 108864469794886) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 1008923975214694486) (lf 1062940778772693030) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 117659958689846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 1004410478975811604) (lf 139103322218653) (lf 139103322218653)) (node (lf 17248952513) (lf 666607518621007880) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214797329) (lf 131948911951888) (lf 103359462211632) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 8855446057362144362542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 1004403883113906214) (lf 1892455) (lf 1892455)) (node (lf 3309875) (lf 7231862344203410636812) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 891789696731316236) (lf 1204359)) (node (lf 10773348927599102173218) (lf 981902372551442448) (lf 990907372917112880) (lf 10773348927599102173218)) (node (lf 13289160840) (lf 1008922871206674484) (lf 13289160840) (lf 13289160840)) (node (lf 7315742795) (lf 1004403883382341674) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3482023) (lf 846758097833033748) (lf 11476787339)) (node (lf 1053944579064422562) (lf 136353669611544) (lf 8707773037675025088580) (lf 1053944579064422562)) (node (lf 1728595) (lf 8855446079352376918102) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 1004418177973239864) (lf 16846315731) (lf 16846315731))) (node (node (lf 46732801187861) (lf 12483584058) (lf 990882084149395492) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 864783491727261736) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 189121772027928) (lf 801717705861644300) (lf 189121772027928) (lf 189121772027928)) (node (lf 1153060609606779068) (lf 120959097602128) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506840682645) (lf 85765396856848) (lf 891803991053746214) (lf 121506840682645)) (node (lf 68723839311901) (lf 117661971955796) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 1062972117538930708) (lf 123709958095008) (lf 123709958095008)) (node (lf 3440913) (lf 801715503818473480) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 8117396131735627300876) (lf 4630814725)) (node (lf 100617059377319) (lf 1080949679992307736) (lf 909824988243640370) (lf 100617059377319)) (node (lf 1053955576127045770) (lf 9298167921729048674362) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314408036) (lf 107764957872176) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10470137988) (lf 3539325) (lf 6936804515414115024916) (lf 10470137988)) (node (lf 1071961176664260750) (lf 116558702215196) (lf 990902975675990090) (lf 1071961176664260750)) (node (lf 133605361377491) (lf 1004384089891045384) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 1004411581708681284) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 105564055535668) (lf 7231970443788607258660) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 8855446054063609479208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 76972189941772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 1062972121699680338) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 12482723856) (lf 882798990822244394) (lf 778273)) (node (lf 516151) (lf 138553498501216) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 882795693293994020) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 828737105206640648) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 891789699013197836) (lf 4765048839)) (node (lf 31339370061863) (lf 15033171992) (lf 891813886658396216) (lf 31339370061863)) (node (lf 7315628113) (lf 8265096221399022469198) (lf 7315628113) (lf 7315628113)) (node (lf 16175194343) (lf 6980100144) (lf 16175194343) (lf 16175194343))) (node (node (lf 26939175837705) (lf 131948911812624) (lf 7453367392674450538516) (lf 26939175837705)) (node (lf 32439284441139) (lf 9297996768450533867548) (lf 32439284441139) (lf 32439284441139)) (node (lf 761941) (lf 891817738707189768) (lf 761941) (lf 761941)) (node (lf 17181909176) (lf 909835989198389318) (lf 17181909176) (lf 17181909176))) (node (node (lf 6107144219) (lf 954876381639639118) (lf 90166933454884) (lf 6107144219)) (node (lf 136902151184553) (lf 12482723892) (lf 136902151184553) (lf 136902151184553)) (node (lf 6241820701) (lf 1004393986301149204) (lf 6241820701) (lf 6241820701)) (node (lf 8658067521) (lf 6936606350433440595976) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826971) (lf 981880382318559248) (lf 1062947375842476080) (lf 1826971)) (node (lf 9445602264933595545760) (lf 8265006131814288850990) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258181) (lf 105014367158308) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 6051198665889813790732) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 6789140490831622602772) (lf 9740061023700435124228)) (node (lf 101716168335525) (lf 136351656099864) (lf 891816087292264508) (lf 101716168335525)) (node (lf 1071978770998051014) (lf 1135043459364651086) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129454063665) (lf 122607492530226) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 16644333592) (lf 7231871364596804927524) (lf 10134659219)) (node (lf 4094074931) (lf 9298140883638609985564) (lf 4094074931) (lf 4094074931)) (node (lf 120960574849172) (lf 1062972116733624328) (lf 120960574849172) (lf 120960574849172)) (node (lf 8389615677) (lf 1062972120894373958) (lf 8389615677) (lf 8389615677))) (node (node (lf 51129237020685) (lf 1080987066810892384) (lf 801731998506172454) (lf 51129237020685)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (node (lf 9298167940976811344028) (lf 909832138022010900) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3187075) (lf 6567779555349635563528) (lf 3187075) (lf 3187075))) (node (node (lf 6509830161) (lf 1135009369000722448) (lf 1062952873400696880) (lf 6509830161)) (node (lf 1026937276495052932) (lf 9298239972726016966702) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 882796792805621798) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 8707601870102859120652) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 286725) (lf 3277117) (lf 747674510937079820) (lf 286725)) (node (lf 123158188531868) (lf 1135012667535654928) (lf 107759119401008) (lf 123158188531868)) (node (lf 12027736550504384708614) (lf 864793387331960884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 945860936248999974) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342520453) (lf 3211625) (lf 738671709728833556) (lf 11342520453)) (node (lf 92919873962120) (lf 954868679756480536) (lf 990895278289190972) (lf 92919873962120)) (node (lf 6510223439) (lf 8265123246295321624660) (lf 6510223439) (lf 6510223439)) (node (lf 16175186156) (lf 105015306682418) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161207443) (lf 11275624488) (lf 6936741473815424745508) (lf 14161207443)) (node (lf 31339638464533) (lf 11274715176) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 738667311078342668) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389369917) (lf 945866978798223434) (lf 8389369917) (lf 8389369917))) (node (node (lf 85837127663781805736280084) (lf 95660598820880) (lf 7305757421183091310630) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 116561118134336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 122605479264276) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 8707601867903835865096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 76972793659404) (lf 7158066364012550996100)) (node (lf 92370051022980) (lf 1080983764853276688) (lf 828760193340211250) (lf 92370051022980)) (node (lf 6107553867) (lf 1080987063388209204) (lf 6107553867) (lf 6107553867)) (node (lf 15906726091) (lf 891817740988891178) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 945837291111579668) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 1080987063388209176) (lf 8707854102468317904964) (lf 26941189349415)) (node (lf 50033618214931) (lf 1117015867520712794) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389435445) (lf 1004410481660166204) (lf 8389435445) (lf 8389435445))) (node (node (lf 83418980840616371656237060) (lf 14631067738) (lf 7231925407792333471780) (lf 83418980840616371656237060)) (node (lf 135802102669491) (lf 1116992774420742184) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 846753702135431180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 14966128720) (lf 1056879) (lf 1056879))) (node (node (lf 121506572181645) (lf 1134992876326060048) (lf 91266445082662) (lf 121506572181645)) (node (lf 139100906021021) (lf 138552693194836) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 90164181729316) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 990866690986606600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 846753701128798220) (lf 10000375941)) (node (lf 100617059360903) (lf 1080956277062172696) (lf 1062947375842721842) (lf 100617059360903)) (node (lf 7315529803) (lf 1117005970171084864) (lf 7315529803) (lf 7315529803)) (node (lf 131957302051044) (lf 111063492804656) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301739535) (lf 1335363) (lf 7748461254658811691028) (lf 5301739535)) (node (lf 62125695688745) (lf 16644276252) (lf 1062964968028782672) (lf 62125695688745)) (node (lf 8929206032956583854226) (lf 1004393985495842824) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 945863686705791044) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 846766896878944292) (lf 14429642887)) (node (lf 35737953558569) (lf 11677368366) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241869909) (lf 1004423672578670604) (lf 6241869909) (lf 6241869909)) (node (lf 2056415) (lf 1062970465587028060) (lf 2056415) (lf 2056415))) (node (node (lf 778263) (lf 14630469648) (lf 990885382684540970) (lf 778263)) (node (lf 1564847) (lf 837765192095268910) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 909817291058266148) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 7748479262460251439112) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 945832893065330700) (lf 11208351879)) (node (lf 57727112241161) (lf 963865983540641816) (lf 990893079265935416) (lf 57727112241161)) (node (lf 7315431437) (lf 8265105228598277226574) (lf 7315431437) (lf 7315431437)) (node (lf 16040911055) (lf 1004403883919212594) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907356971112272592904) (lf 95660598911000) (lf 909808495569223700) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 7822347314543632957468) (lf 102816619585683) (lf 102816619585683)) (node (lf 6241820693) (lf 945860934235734024) (lf 6241820693) (lf 6241820693)) (node (lf 16980599027) (lf 122608834707526) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 136353267605582) (lf 765703201487142950) (lf 12550643867)) (node (lf 1116998273120780456) (lf 14630469684) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 139103322218715) (lf 860285395295158292) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 8707493781512778776584) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826959) (lf 100059182432272) (lf 101160438923312) (lf 1826959)) (node (lf 614467) (lf 8855392014166615818286) (lf 614467) (lf 614467)) (node (lf 827461) (lf 860280998456541222) (lf 827461) (lf 827461)) (node (lf 3506479) (lf 666609716033650700) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 765688907835981836) (lf 286739)) (node (lf 417827) (lf 1080977167783411728) (lf 111056043720752) (lf 417827)) (node (lf 15503909063) (lf 1080969471201902644) (lf 15503909063) (lf 15503909063)) (node (lf 1621357445551800420) (lf 122606687420454) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5033271307) (lf 3342697) (lf 747678907372978196) (lf 5033271307)) (node (lf 10994736881380318601250) (lf 136352327270424) (lf 945859282820808764) (lf 10994736881380318601250)) (node (lf 53331750412305) (lf 9298167936022699835476) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 882806688410271800) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 837761900606865448) (lf 801730896981262372) (lf 7748434236364146507923)) (node (lf 4094074917) (lf 131952670539816) (lf 4094074917) (lf 4094074917)) (node (lf 1108007568553853078) (lf 860280996711710732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067049149) (lf 111063493050442) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86322065875085) (lf 116553869885456) (lf 8117414160427787976742) (lf 86322065875085)) (node (lf 35738222026781) (lf 131954281152576) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827035) (lf 990896931314827284) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 7231871349203642138632) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 801717704855011340) (lf 2483101701)) (node (lf 1368103) (lf 136355548889104) (lf 8117414167024857743410) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 1117009268034928694) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 1004423674591936554) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946296333) (lf 3449251) (lf 6789203541226405904404) (lf 1946296333)) (node (lf 91277957943850287122137102) (lf 92369446043676) (lf 1062958370958999622) (lf 91277957943850287122137102)) (node (lf 102158438002440724053245970) (lf 1135043461646352496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1675407238753845300) (lf 103360469008444) (lf 1675407238753845300) (lf 1675407238753845300))) (node (node (lf 954848892909928580) (lf 2031651) (lf 801730900605157412) (lf 954848892909928580)) (node (lf 100617327796375) (lf 8265069178910537269288) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 1004410478438940684) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007711) (lf 990907373118521426) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 927833887449874448) (lf 93463857463338) (lf 8117288054694580748428)) (node (lf 1135012671898730652) (lf 138552827412566) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942183) (lf 860285396368900132) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 801715505831755784) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 8707709956493916209164) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 12214255640) (lf 8707709980683172020280) (lf 8486322021408760414342)) (node (lf 5033730061) (lf 8855401031261475225664) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 12818448432) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 100066497314832) (lf 7231970434992514236436) (lf 11745222791)) (node (lf 35737416572945) (lf 1116988375568859164) (lf 1062964968028962898) (lf 35737416572945)) (node (lf 696403) (lf 122604673695752) (lf 696403) (lf 696403)) (node (lf 16577650871) (lf 1004423676336767044) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 927843788759089210) (lf 882795693897973796) (lf 31337759285257)) (node (lf 35737953542169) (lf 116559910174766) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 1062954524816015372) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 129757338239080) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 16912449552) (lf 828760191729549360) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 1135002771930906670) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 122606553006116) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 882780299124572168) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 945832894541742092) (lf 13356032135)) (node (lf 31338833158153) (lf 136351119163416) (lf 1062950674377801784) (lf 31338833158153)) (node (lf 1695823) (lf 8265123242996786741326) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1004410480989077554) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849055752) (lf 100060054863896) (lf 1062930883168305172) (lf 82209907429036952849055752)) (node (lf 1089971177395601554) (lf 8043735265026314502172) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 117112149942421) (lf 990866691188293640) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315739) (lf 990900782491205702) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 1080980469741125716) (lf 882796790993518630) (lf 12550627467)) (node (lf 33539064422427) (lf 16912449588) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 1004406080929234964) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018081) (lf 6789068426640514777096) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214830097) (lf 117653515960336) (lf 882808885621522480) (lf 2214830097)) (node (lf 1663171) (lf 9298122879135705120814) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 860285396503117862) (lf 15906676901) (lf 15906676901)) (node (lf 3162419) (lf 738667307924226060) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 828739301008605196) (lf 1204357)) (node (lf 1466531) (lf 1080980466318344208) (lf 120952453726256) (lf 1466531)) (node (lf 13356277897) (lf 1080977167783411764) (lf 13356277897) (lf 13356277897)) (node (lf 1621357445551800360) (lf 860285396771553322) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 10403029131) (lf 3375473) (lf 6936741465019331723284) (lf 10403029131)) (node (lf 129205167055019) (lf 1080977167783411736) (lf 909834882237677636) (lf 129205167055019)) (node (lf 7583965201) (lf 8855419057754612645974) (lf 7583965201) (lf 7583965201)) (node (lf 7718199347) (lf 1004413779926663224) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190542357) (lf 11678277678) (lf 891802890870849572) (lf 46731190542357)) (node (lf 31339772796967) (lf 8855220874082240544808) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256153) (lf 76972189679628) (lf 6510256153) (lf 6510256153)) (node (lf 139104127525053) (lf 1062960569982378058) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730843) (lf 16643194896) (lf 882796791798988838) (lf 121508719730843)) (node (lf 68723570860061) (lf 123159127523406) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510321745) (lf 81370840555540) (lf 6510321745) (lf 6510321745)) (node (lf 3293453) (lf 765686708812726280) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3391821) (lf 7305739392490930634764) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 783712100156669976) (lf 8707746006181656166450) (lf 88859811120685952419553314)) (node (lf 129207314768011) (lf 1117024661197946934) (lf 129207314768011) (lf 129207314768011)) (node (lf 8389501035) (lf 105015977410608) (lf 8389501035) (lf 8389501035))) (node (node (lf 9463480452) (lf 3391869) (lf 801722102901522452) (lf 9463480452)) (node (lf 131403384938639) (lf 102265050841116) (lf 1062960569982255178) (lf 131403384938639)) (node (lf 118211795902611) (lf 1004379691844468744) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 1062972120223285308) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747780) (lf 16912769148) (lf 8117396144929766834212) (lf 116558702747780)) (node (lf 9076653869361651925158) (lf 8265123222106065813544) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 909832137485139980) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 122609640210514) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 11677319184) (lf 828755795293700138) (lf 8117414157133615890572)) (node (lf 1564735) (lf 138553095848026) (lf 1564735) (lf 1564735)) (node (lf 942147) (lf 860290893927120932) (lf 942147) (lf 942147)) (node (lf 3440925) (lf 7231952413996934955016) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 882782499758440460) (lf 2617319431)) (node (lf 31338833174565) (lf 14227767320) (lf 8117450199120411656248) (lf 31338833174565)) (node (lf 6241787973) (lf 1117024661869035584) (lf 6241787973) (lf 6241787973)) (node (lf 7584210991) (lf 120959097602096) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175854093) (lf 116559171977232) (lf 8117414150532183326740) (lf 26939175854093)) (node (lf 11215908654132681310224) (lf 1080949679992504348) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 46734814781461) (lf 1004406080123928584) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477880) (lf 1062957277017636932) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84626873552489231146975240) (lf 927847087293972544) (lf 8707773020082839044132) (lf 84626873552489231146975240)) (node (lf 106115288719529) (lf 16644423726) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321693) (lf 738671709124853780) (lf 6510321693) (lf 6510321693)) (node (lf 9445859000902036996286) (lf 630578717843881992) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269911) (lf 864786790262095888) (lf 97861903990832) (lf 1269911)) (node (lf 141300197728441) (lf 9297996778346138517550) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 990896932388569124) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 74773770665992) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 1062926485121990668) (lf 13745036271621)) (node (lf 57728186064937) (lf 16643424280) (lf 8707746011679214305340) (lf 57728186064937)) (node (lf 131405532717255) (lf 8855446074954330406990) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 909832140035276850) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 113260637044760) (lf 6567788577942053109796) (lf 3422724115)) (node (lf 31339638579221) (lf 8043744272225569259548) (lf 31339638579221) (lf 31339638579221)) (node (lf 120960574963860) (lf 122604674154504) (lf 120960574963860) (lf 120960574963860)) (node (lf 2072701) (lf 122608834904134) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 1080981569252753494) (lf 6789203551122010554406) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 891817739512496148) (lf 139103053717661) (lf 139103053717661)) (node (lf 17248821441) (lf 8707529810309797806088) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346521) (lf 138546787024912) (lf 945859281344233520) (lf 4362346521)) (node (lf 15369674949) (lf 1117015864567922734) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 860290894061338662) (lf 7449944167) (lf 7449944167)) (node (lf 3326259) (lf 7453223273088327909388) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 909804095509233676) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1080981565829988368) (lf 1062964968028782640) (lf 10773348921001831055364)) (node (lf 13289160840) (lf 1080980466318344244) (lf 13289160840) (lf 13289160840)) (node (lf 7315742763) (lf 1004406082405629994) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3506545) (lf 882786895388868628) (lf 13624270987)) (node (lf 1053937981793255562) (lf 981902372551442456) (lf 990899676335702084) (lf 1053937981793255562)) (node (lf 50033618231379) (lf 1117015867252277334) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 105015709335608) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980732527781374738436) (lf 12886237248) (lf 90166933192740) (lf 83418980732527781374738436)) (node (lf 93696104730989123407855638) (lf 1080956277062271016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 189122443132952) (lf 1004400582834143244) (lf 189122443132952) (lf 189122443132952)) (node (lf 9445872513899808129212) (lf 120952655151184) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914654638221) (lf 864776894657298448) (lf 909818389563260966) (lf 103914654638221)) (node (lf 68723570810909) (lf 119860995244116) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 860278799299035172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 828737101985349640) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 828739304229896204) (lf 9463472261)) (node (lf 96218610196615) (lf 136349911056408) (lf 8707773027779420438578) (lf 96218610196615)) (node (lf 1053962173196812426) (lf 9298239979323086733370) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091627) (lf 107758515421232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3359103) (lf 7231952420594004721684) (lf 1171471)) (node (lf 1071961176664227982) (lf 117658213859356) (lf 8707854105766852788298) (lf 1071961176664227982)) (node (lf 120410953375891) (lf 860277697908342792) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 909834889686761540) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 113260637044788) (lf 7305757420083579682852) (lf 5838921751)) (node (lf 1515577) (lf 1117015864165269544) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 945860934504169484) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 120959097700444) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 12885426192) (lf 882798992432857130) (lf 221207)) (node (lf 516143) (lf 16644964464) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1004410480049553444) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 8707691939896383438856) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3293529) (lf 909804095912099852) (lf 9597689991)) (node (lf 26940786663433) (lf 16107044888) (lf 909828285167910968) (lf 26940786663433)) (node (lf 6241787917) (lf 8855392031758801862734) (lf 6241787917) (lf 6241787917)) (node (lf 16175194319) (lf 129755190755376) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 131952334995472) (lf 882786896194338836) (lf 44531361882121)) (node (lf 32439284424723) (lf 7822284264148849655836) (lf 32439284424723) (lf 32439284424723)) (node (lf 696389) (lf 1004411577682149384) (lf 696389) (lf 696389)) (node (lf 8389615723) (lf 909835982755938374) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959644179) (lf 981897979403911246) (lf 1062939679261327396) (lf 3959644179)) (node (lf 105565532897448) (lf 12885426228) (lf 105565532897448) (lf 105565532897448)) (node (lf 68725718556701) (lf 860280997248581652) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969249) (lf 7231754255613330292744) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 1008901980485435408) (lf 846777889042399280) (lf 1237135)) (node (lf 1153027620231151776) (lf 8855301942174068244526) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047258149) (lf 90166933577764) (lf 7047258149) (lf 7047258149)) (node (lf 3260715) (lf 666609713886167052) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061028098481635332) (lf 3260771) (lf 6936714443421567451156) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 864793387331960856) (lf 8117477222917199183932) (lf 92919941079177)) (node (lf 999912930287337614) (lf 8043744303011894837332) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 111225898279995991998988336) (lf 945860937054306354) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403094675) (lf 10940022812) (lf 747687703466000420) (lf 10403094675)) (node (lf 29140480991253) (lf 8855446047466539712540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 860268902083624972) (lf 1761367) (lf 1761367)) (node (lf 8658067549) (lf 111063492853834) (lf 8658067549) (lf 8658067549))) (node (node (lf 51131384569877) (lf 136354475565152) (lf 801732000116785190) (lf 51131384569877)) (node (lf 102816351084699) (lf 131953878499386) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 909808494965243924) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3219847) (lf 6789140484234552836104) (lf 3219847) (lf 3219847))) (node (node (lf 6510092321) (lf 954868679756480528) (lf 891820483057057840) (lf 6510092321)) (node (lf 1630279) (lf 954863182198259764) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1004410480183771174) (lf 7986798663) (lf 7986798663)) (node (lf 3522871) (lf 747674507178983436) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p34146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4444187e190121f82593cc2b06a60d245934c2b965a0d2c61553ff80a20ff29feca7d14920d1c54753fb8206131a9fcc01d01114fde031824ea7eb163c2c884c0a7e71824302875685c7083c1714be1859a2f829f8c3f1020613129f7c6ed07094fb63b583dca7d70fc426253e98bf601649f3c61500fe4f96446879390d61e4a9f1c0c5055d0e1e1e18386a7c30f0c3768386a7bf059c0d953dd8c62029415042bf878e0afa9edc3c104020f629ecc5dd0c294f5e15d93d58cd219942ea451d8a0214729e8c20d011a0a4a2d1c7730b450f863bb83e0a79f4f3c9e89055089a41d29e8d3cf27a2112c82c53d38bba0fd29e8c451279f4194830846320a1304622f845b08924a62601d09b02a23e7a53bd2f514ee300c1a48c1094ef4bd453b53cd809a04b29e5c7430e721b6a9e4c27904be401a9e3cf951f5609847ed53c5a2de099c90353c388a6113c953422d842208b240fc86b103d4f0607c80390626136499893bfa656048a3d5c86b0f554ef60248226845b012411653bb90421eb640487aca773014498f52fb8c164bea9dbc11d030d4ed63bb820507bd0ab632b83bf059a031415648998eb21b8431d854b0e1219fc45b88b911314ece1d4876b07bd4ec63ae83cea75f16143af84990b314eb62f0802f26814eae3ec87c8a7531a5427180f702460b8c3f787a4a74f4e143b28756a74b0fb42c9859108294e6e3bb939aa74705442718122a743024c14847ef91621fba9cfc63b17794e76108804d04554e6e2c682050b454e662f09150a72f0434264431f877a0c7a9cac78f10354e4e1f6806901a610529c8c20d041e46d29c7c32325f54e36024931ea717026c21d47e391821f8a9c4c5850b3206149c3c86f0f6b22e43da5321a64220ea9c2c6e90dce175205ed11b22e209647d240b98172005405e424d842609329c1c09b08794bee10992faa703486c226920ea6ff4dfc9519379252d4dfe9bf844f089a41b29bfd2b708ce417a9bec3c107c14dee0e080eaa6f3115422690528903164c0698480a6ef026c21f53758dde12e429c5373a6e64a8c232906ca6e7118c2349052a6e346a42339004a6df41a49658467253d4dae2c281ff26d616649b6c81310eb21dc43a536b83fe0f4a9b4c6e502c20dda9b3c58d0ae6167a0dbc6a1021a0bba0dac1b5039a06da9b2c30309d203dc09253638bbe08829b0c60100ba101a9afc259043e4d7603e935b8f961e3e459878ea6b319843445357808e04b29aac10126a7011c9a8c1a502594d3e44286148dbb1bb43ab46d98dba1cec36c534d835602ea9a5c7670e314d26139821ea68f1c5c324534584da087a9a1c209006a088a9a0c209267f0c3c1114893915a224a99ec19303d14cee38286b2a6731b3c0a48338a66f069c09753358ba216fc1fe533389b203e409253318bd20c4c111532f8d9e0524286532d824a4cae3e787a9912a1ea2993c65f0d114c8e0e881cf057e1d2c19d41378dd614e2098c137002e04c298ec09901654c560ea81cf0a1a1d5c25a862f0ba94c3e2c685a294d31374290482387de208a346c0fd02591a1e343873d0d19208e31880a508791e16927827d23251dfe2ed878f0f261dfc3c288a5111a1ac42d7861481fb03fc07e81e88e47084413e822681b702fc063807701b6031406c872310464c3c0179315005a00a498e907907d60ff405b809b012e02f40d384ef1b9e454c8ad91590a6e1494549848114d14c7601785ed22414c3e9879315a62a00c40148211241217bc11647d58c2a4c743ea472381b2036c017802d26464c9c83c9327005e1c8a240c66b09014ca61e382bc8e4700a405e80b7034e026c8ad845122a512162c9866b09091c8639087390e454c9e98a8031005a427c0188029017a02dc0d3809b240a114490053258b261202414c86b10514c8e06c80db10454c864608896905b22c44164823805640823bec77d10454c7e108822a800f001c00085fd04714c7645888849073227441c47d991621f6298dc0070006187c14853198c3e18748dd484d910a228c98847818f02213298bc5fb08094c562f88029260d4c4e30a88878efe221a988c6150b5e1aaa412c77f10491fc62f893068faf1f5c45987f0a61f00c4017911485730f1c15c48338f0a20ca986c7d711661f6a985c8b10fa94c263f987dd915a1f72983c21104594c162fe8614a60703bc980c8730f3f22743cf464d8286051c01346498c9a16f43244145828a050401343df87820f7a97fc6eb02d214e297ec0c5059203b297dc06f049d1e2e1d1820107bd0f461dc83d08f13195c249875f0b0e03140fe859910da21cc3c5878910c61e7c44d852901d6115433f52f982020bba97bd2f706820d3459352f798560d0c59652f5a5ea30ac1a28a8ea5eb0d041a78a7ca5e7145c2888aa2a5e319f433d926ea5df073c0eb81b2a5db4bb4931846724a14bb622a844f24b54bae0e881d903654ba61918362843f082410f52e78426171c1748250a5bf4b8c97392dea5c70c1497152e1860a4b82973c2f906124492972d1130602474296fd2df25c70bf41879122a5c30c3c88852dfa2660c0491252dda5ba19ec33b91faa5bb47f433e9294a5b7019c03581e8a5b30b2c16a89e2a5af012c1fe52d5808e04d27a8d2d51ea200ac0178fdc9ea34b547b480351ea14b56016803300723d4a969c1ff079d) (ReplayFast.packedGroup 6 0x14a2a3ec1f328f952460b986f50a75523e204847ea91b1d2c287548b83e61662a44c76107a1521e384872d0cfd52163d08812a90715d4a3454818ec60f42a3fc043263d51f69d79387031151ee3b183d126db4db42cc5479818e11caa3bc05f011151d644d8680a8e7481422d9024a8e300fca37c09b017551b622c901aa8d706249c385989143205445054698406168224fc49f0a4d519e2cc946590ea227aa31c83b0f3151863309328a8bf19ac994545d8f022072a2dc44f22995166384889510dd515e9d7930101d95156133911ea8a70f041f0545184064c3aa27c81f0f8951368f691e108ce405aa10c05f00c207a29f1c7830f894c0e24c9303275d4f5e0e58880a7a703ac33f93c38f4622829e0c65f09054ec600d8088a753179ca1853a38812143a9d0c0c701d94e2632f868aa6f34c7405980cb05714dce0218226a6df198415d536b821a1a841785315842a4c529b2c3c7284130ae1068c2aa623176c98847898a821e2215ec21305794d8e1e393d6a6bf083c9d4534583e64e229a0c02f26bd21362ed884ca66300b49d1532387724daa98bd37326dd167e2c6859ea5fb11549e152d380624f4a1fec3ef07f923161df93e291870ee49d848c184124f0245fc621274122e60e99322916f0f9498b48b380724cc2458c5e9268122be1049362915b111c9bc48a780764d9244ec6c10da521de3b2871c90d7177c9a2421b8412086a1e9c3b907a50a3e106828e852708341494291841a0a42217c3e7085d219e0fd92fc8b3316142cc440387ca100a203c3e5080d0c861de83208477082c11d4237841608da11cc20b04710abe1df82ae863b0ef418e437587760dd2158c3bf056108861048220843b082410e42238412088a172c20f05c9205e1dc92d2879f0ee41e743cd87720f32257c3e9095d10161f2840489570fa425544ad87d212b2294c5870a5111ce2c584728f83205c3e04815902e20523ffc8170ffd1e8e40b87a2839721dc0e547bb90ee1eea420c8771081202643b88668f4321dc3d04011901200423f6c8090fd91f4e40487d28f2b20243ca47f790121fda3c1c86b0f05217e435885e8f2f21ac3cb484f90d6213a44dc89d113520fe44e883e8fcb22743f24853915e214a44ac8b9116d219645c8864906f22e441b487f918221fa3c3c8c10f0d218e46088629077230441d48039182200a3fcc8c10ff1220e44a88a690bb225442e4807912a201a400c895100121a64568868908b22b44224831915a20c23f5c8ad0fd5216645988588fd322cc3f4487b916221ea3bdc8b10ef5211e45888468e6f231439b488191861cda43fc8bf0e6d16e643f85b890fb21f42dc487b90f616e23e3c8830b711f1644085b883971f140e547c38f86072a3e0c7c703951efe3e081ca8f0f1efc0e540118f0e00423c1c78300211dee3bd8010a67f08242f0933ea897013c278944686ef0eec1bb45278b0e149a281c5890a0511d62c5847489630fa4258542987d650a2a12c58f2849503e1e1940e826f163c09b45a38b1a168a9f6c3c127d90f8610283e0a7ef084c9fb52d787d64b5a9ffc3eb27fd500610a9400a7df0f0c9f753fb87e24fea9c7c60b271d4ef610893bca75f07f49d7538b87de4e2a9cbc6a1272d4dde1f79376a89317949a1536784064d9a9b4c3bb26d14e0e1f79382a6c30f949b0533580964cd29bac58f26e94bfe2b792fe8e47013439142bb878e0aea160c3c70581089e108822684530844114429b842a0a6a14fc215053d0a7610a829c8a6b163c29a544787d60ff2220c3ef088110ee1f7843a88730fbc21c52f9842e4be223fc59308fd11f62c9847c8907164c2414337878a0cda19dc3c506750cf61e2833c89830fc4260438987860e221c1c3c307050e061e18380849f084c127424b8426092a128c21304a10a8610a82a085d7085c17542ef842e0bba264c3f10991130e1f884c28493084c124450f8b22143a286c5910a190cd61e2833486730f1419c478b87861e2a179c21705e50bb610b82ec85e3085c17842a3842a0a8a20ac3ed082910f61f7843c887f0fbc21f44c787e2131a284c5910a11142e2c8850a87b70f041ed43dd87820f721ecc3c107b114f62c7853c8a73163c29c45378b1e14da29dc58f0a7516762c6859c8b3716342cd45a18b1a1682a0fc3ed283d51162f7938ca7eb0fc49fa53dd842a4f729d9c20127654cbe2c8932e836f085c0db5339878a4ce2a21c04127f204b2a20c03f01111ec645787b0857b09241278605057950fe97d841ea87b1c0c88e543b820604d2067c2b9019e0222a1cc03b07e950de0929435a7760fd23fdc8af0ff550ce0b381ac8457092412580130b7608aaa18c6b1285f0fd440f88a8a85b08041ef542b8f5622a2304c6090da950a62f683fca84f18fc32085d4a84b05c409b542380c601bc20f54218eae0adc0f4541f80de182c20a541d819e032c01343f587c60fd22cfc5710b3d506e26784e309be4382a0cc6eb0ade1c72262c3f10989505e0f8838f282b056c0c3541389b24a92a08c1f310f2061c3dec8170f79503e3768382a81b197432d85d4a817058c013540980c6501e0208088a77317c49dc53fd8e761d0c38c44c58d421312593cb2727f950162c886cb081e143a262c10d0989500e5998a9d00f22862a00c3ef0c6217521c2c3c3070930ae30f808d0b72)) (q (ReplayFast.packedGroup 6 0xf140db953f1c0e356c26c8313007217a411087cf110656a26fdcdfb1bde565cad1559f8446566e358959991061f3a6fdcdfb1b3e0f141e0959b2b450ebe37b8175075d37eeada8def277237ecad7959f2b32356cad384e92b661a54adbc2e30fde228c35855b587860f1417682eb0b7e005c98f55b3ab2e0c0c6f7559987860f141e0953f2b4637bc17c9598ab6356841b055af9c1a177c2ee8d9f277237eaacfc3c507820d7cacf55ad808a511aad5c6950d6156a61e183c505da1a3c35855a787860f1407880f705d637baacfd59f078237cc1a3d5a7068e0d2c53955a794860d2458e55a5878a0f041af55a396da56863a0874f0da5567e3a083c50e9e0f04acb8def05f237ccacec6d306c1566e17a959986be37caacbc3c3078a0bb4175953f0b7e005c6ad931f0626367aacac3c5078e564e0318248a8fb195ca3e5591872204fc35e82dd06820c7c46187f9101552863b081fb05aa5282ac7c21504260aeaac6c76d0d09538e34f94e2ab171b8c3845589a18a0c4c89a55878072086a3c4c2cd0f11062605781ef03115616987958383a24c92a72c0c929c916e63c085b8ab031cecabfc74b0d094d6e03f935b044155f60b986f50a7155ee2b995798ede51a2abbd48507a50dde0ad86e306ed54ae102952aaaeb1d6c2a18598aae715042138487256555c635e813f0641559e1ae9566aadf0e5c5bf556da4463f6c1359164aad709bc88f55698bd60fd2ab3c77126f93ef67de827704d245927ded12104e2488a7bfcf7f1f7a44e413591ea9f7b09e413991109eff3e7c7de826d1efd5596326850ea73f4e7c5dc55638dc2526a5bac13b027a2dd2085d3cf25fa4a6423392be820f042c08381e8aac318ec589555f8c762f0a57ec5550aae150457e555d8966142257ac5550aae154457a555983ee5562aadc2030ae61672aacc39b0eba0d3c1e75557aaae28ac2438a10aaaf12542458c78aaab1d74370854b2989542e068865f2a15554e0b38386aaa31ce434554f198c2123c50c52e7a5ce53c2aa7d54f195628bc2478c7aaa9f553c24c849118f1553e515848d1421553633580d30905552e20b8286aa6304fca985549882e0a2aaa3c19b01f954e604c95338c520a7aa76c3a729d952060ff9480a97f52fc5158493145d53be0b393eea97f125424b8caaa7bf15d410193de855b07ec15687610fc6202c1e954bd83de1d6405794d8a8b321fca77537b83de1e843dd937a8f7f4c0407547b7827e1af40e587fd063d060e01f80b281b312cc28640d782b60eec0f780d90306035c06e87bf0f62055a06cc7b70f661ec43c380d902ad2c0602b823a87c32c045df83e117214da63359532916b0ae40ef833c87c30f8431d83a3276a1bdc5b68bbb0aaa516437086a90c922e945da856d25250f861f0863b092e1bdca5f43e18c762db41f085550ab62eecaa38ba487c30f043ac95490eee0f845c095390dc60d5c3848b79116a0b744019369297a2ed2aa4cb8117761b8ca2c55478eee4d9a580cb91160227320dfc187037e055aaa2c11503da061a580cbbf0eb21bdc5b68b0101721924563863b015e07bc53081151fd604c42b09075031a1eec2b288bb176a550e370870896032c04563547d859a19fa580cb012a8618ec05781ef17764ebca2c947d10e221bc39581bf0ff61ed40c68b7906160c0c18f5543958e1bdc31d80af2a8602e432495392051550ea9480b90c9254ec8144805900a061a580c5550ac22c02aa0c141066920fe41f887282c7058c09481ae8e6f04fc39b553f82020baaa9ec1490a1d54ee1668b56aa730b4c58847378b120eec35e82dd063e1ffc39b549b8eb6526aa9bd41d057d54d628a8c98aa67034c15f55318d7a0c7aa97c48127ba517aa96c01d02591f063e08842aa571ddc2d0552986ae4df439d873d2a4520163dd8804aa4f076429d5525910e21f2a90c23d05760ae43a59520aa4708f415f952183be0ceaa8fc4b3265d517e069945eaa3b221c40d54cd84065332a8dc04b285154660209421004d545e020942101115456206847eaa2705a42b481b2a8f707fca3d5511820204ca9c0d3812405543e021950d8bde4c1aa31d46308e5542e20684829f233f5c7c1825b1f21542608b8184aa0f219443755058b7a4ddaa81c3d1031254063dd8812a9ff1984a7ec7670d1553eea5883f4a9f34ca4a7bc1d1261d53d612382e7004d520e3b49482a9e7058c0b28026a9e30cbc177483d90ca20f2a77c8970cfd53b60b393e0a9d7058c09481b0a9d31b1c3ab54e7884e539632c8472a9c71a6c3ab54e184021dd41ef54df809a4c1aa6ec61529b7221c3e554d98c76535e062865727a553561ce875d07a1518ea3180eaa9a7031416480eaa9a315643ad8598a99f1d141c354cd8ee61682a65c629053953263ae94c4a98f1dd434554c587a2530e3848895101953063b39388a97f192490d54bd8ad21682a5dc0111056101aa2cc75f28b24ebaa5cc22f050d52de15c82bf0cca0a82a5ac7170b3552ce0e094a0a9631f4c41054af8dca109c29454ad828a0ceaa55c6f50a7952a629e853b09661602a53c49905aa51eaa3cc65528f1529616480c52941528e02380b4a9430f44a4280ea917b10f49bf47bd8f7a22f2a4fc0630499527614f8388a93751642cc537ba6f60622a4cc5ef0451525e0b4853aa92b05742a794938dc2) (q (ReplayFast.packedGroup 6 0xc0411045ababb2577c3a083c50e9e0f04aca828104fe094c7718f231d321b6c6e585fb25ea0bde2ef8615111e1f4c10e407b998a576469b95df0e921d4c0f281db00f6512c27785391db908ae66e8ced19ce086e2808c9f0a8232620bcce930a023a6a091ca21132e1454515407b998a576469b807b1b0503d62ed93e880f733143a987410e9e0f1c1e0807b2b2a0a043458e4f1d321b6c0a980ab951e4b64555407b8e9e3314aef81e10a1e0f141e0807b19ba33cc055815319aa0d7c0a98cd52bbe33742fd803304a609f465f80f38bbe02b6a6e821e815700cc05487410e9e02ac0be8ced09d61b4c6738501154502ae0e9874103b61d3c0558ce709d606bc3698a3e8157132c07c811f0f4e216428e407b83c200cc3a78cc52bbe143c26583c30e820f141e0821b02a201ec129822b00b201fc3c687910efa1ea405580ad01e203d40798123024e0bac6d7827d0db64bd473241238e820f143a783c102f202bc09185b705ee0cfc1dbc6db14ed0bde66283b70b560c7445b82f70ff916de1e2898a8b57377413e8e9e85ef162c06481ca82470f1c4c340ad8efa0f9401983b7078a0f1c1e0811f024605e40bb80ad0ef616cc47388f911d623cc20280c90b120d043db40ab806601fc3c887a901ee02ac056811e8457577c3a0874f1b8209f436d8e4301ba265a055c0f7041e0f0c1e2807f0f1a1e443bd87a911de23c416e812280f7577c10983c3078a0f1c1e082490496015400d801d0b8a171c15182f300f608ac1af8daf05ee36ca03dc1510066132c03d8e271ce2083404680f702461e943d5877b115216ac2db8e1080f7054401984cb07ca227410780f702461e943d3877b0f1e02ac03d489d87ca17d40198e17041a023444e8e7f0a0203e4a5d489d81521d040e981db09d606bc741889d02fa28fa76ec4831e3a576c2298efe8437577c1e283c71dba092c128825300aa007410d81510bbe00ccaf2c07f2bc71e3caf0c7cb043d086e01983c3078a3bd40a8821b00fe16943c787cb04420bfc1758e869dbb0f141e085f51dba3bd410d825304de0d7c74f421b82a201641f28033099601fc3c6877d080e14047998e0d04363a1a76ec5c70066132c2ef82731dba57843e8821eabc3016401987932657054403f4edd84e60f0c1e281511dba0bb47384edd81ee0bfc9954e2b8d2a384210dc20905fe03dc10d87c90fa21dec3d580ad024934deaef83c30ea607941e283c727fe511c0098015002e00a402780450096092412882530b8a171c2fa82a31a6e120c21e4d7d909e1f4269bc3c3078a0bcc0f0874f1a6e35f41f3808f2bc23b747158ef51c4e370473885df041a188410f850f0f924fac43d86971dd13b761f383c3078a0bcc0f0874f197e33246798cd1041218842ef850f043e4fac3e48edd19cd57861f383c3078a0bcc0f0874f1b2a35546af8d670bbe0824310850f043e4fac3e48d891dbb1a5c43d4e2b80b20f0c1e282f31c56368c6d7820d01ee1dec0a8878d00fd38ae02c83c3078a0bcc1048e2b0efa1dec20380f901ee39de27f93eb1cfd38ae3e49587043e0bfc2ef8e869afb35f476e8e2b19c2371473b83e5041a023402c82ff01ee5784ac34d379a9233fc6988d1b1a6e32cc6828d0f07ca083c17f80f700b2024c45795e18f061f42aefc3c5078e5776305806f04a157663a081d3261e57643a786d32aad576e1e283c7087210ec2e2801b04a157663a981e5078a0f1c241840b081a0942aebc62726ed575600d80b4aba7055403f55cda9f6088aadec5fb080556de2959376a99719e431e530983560ec2708c4e30d611ab63e788830d5938361e183c51c0f043435082f29bf7189c3214df7912618f2001c003000a0a4c98482e49be70f0c1e395bc9bd70f0c1e394ca9bcf1a5407b95b71b3f0d246adc12328561ac2685c1a5075533163a987411bce356cae68e11198a37dc1888deb1c1a1a1433c8b6a998b379cae695d1198a1d241e1874107820eac0d58718998b37acae68e111ab6381c6cf8dfb0ea61d0468595d3061637cc1418cc51c1a1a1406e867913952f3660782c91799574eae695d31be637ac70887530e820f141e08e0d0d0a19e46008c0f069229d2ae9cd0b1bd638447038d9f1bf61d4c3a08283198a383434280dd0cf227d2ae8c3c307820eb2ae6c3c3078257341d695cd1c0e367cae78d0b1ab60f0c0e981db078237dc0d6817b06222b4aae6cd5b1c0e367cae08df70622381c6cf95cf1a16356cae08df702f6074c0ed81ad0782573456a55c1ab9e0f0c0e981db07821c5cae055cd9c0e367cae781d303b637dcae681ad1565573e2f7822cab9b0f0c6f7c38f16b9379e7038d9f009a379ca868e109bcf379c1e283c32a7e37bc3a48741078218ccae68df70e360bf43828c1315b2302e1c78c0aab9b379c1e183c10755379e1e283c32a7e37bc7038d9f009a1d243a083c707824c1c2de85ef053a38446f395cd03521c641d655cd8c661d241e187411bee1c6c17e870506da302aae5c1a70261572601081329c0f381c6f783012b45571e9928414ab8b0f141e08362ab8717b4ad655c1835e0eaa569cad515a60e4456c55bf8da62db2adec09905354cae091932b115d56ee2fd8059080d56e601c812326560882ad9c5fb27b156be34b95a981f612baad3c1030265565e3a0874f0dad381e6fd82530786) (ReplayFast.packedGroup 6 0xf466e95df06020c247328e711d0e56941298e3119ce21aa07ac0f519ba10a431b8ddd06023a1a31bccdd2bbe0f141e086371b8237846d7869505f222746d98cbf11e2094cad8463799ba577c1e283c7060200f47388ce11d1110a66dd824b860239aa07ad5df01ea3ae47688dbb1dae17ec1258cd904e600bc66882208497577c75c85fb2b2a094c71e86790ffe087207ad5df01ea1a54540824b1b823be42148273147d10a6aef8ef9089a29a43d4861f11d6389a125ca810496378401e842919f256541298cec885300f42fd8695041e0f8c02c827311de261c3be887b07ea101427284d508de10a47a28f391e2a14acaed424b950217ec34a820f07c60f0c1e283c70c6e227465f805911e2094c124824b003617141518da30c3e11343e28dc510522a0c21e48f18bf6083c1f1844d1b8a23ac6d1861f14561f1244ec7530e821d3c1e383c12b2a0a043428da90daa19e45fd8c57059228ba31bc69507860f141e38cf304a609cc124824b2b2a29a400d85c50c3e0a8c66440f58c6e3774743803d1c1a03d479982531a6d18de1f195df113a37047388ef9041200f470680f51dd2094c34984d504421f243e887cf103e220c96986b314ce18dc43d489d91e2383407a8253113a378479c803d1a6f1354698d4fb0441227607a82531c1a17ec1f183c3078a0f1c6798dd10d26135444e82510b8a171c179802102020a8c6aa8da30076083430f944f07e922761f183c3078a0f1c02a801b003a018c1798cbf0b9a4b4c15188191b46083444e40f587860f141e382490496007407a4cf3807a33b61108ce78f96221cad94cd18f96221c30986791c7923c6aef83c5078e39ac7388daf1d1200f4478824904a633444574ce191e20924129821f19a3094c2fd87cb110e184c33c8e3091e300f40318cd104e623c266ec3c3078a0f1c66ac2ed05d6171c00e8250997302641514aa5802602da541c46f08092a067a584591e451ea601e8a6719c2565412987a894fb221c3094a69889a00f41f18a67041e21f43e388250fa629a4129821e94d3577c1e283c70492092caca80550036171466e8ce1087a11bc45b4a67abbe0f141e385f50bf609440318cdc947f00f4aef821f0f96221c30c86791c8528ae01885fb00b220a43c9881f080e01fc28983f4930f00bc47cc82111e71f4c10f48f188b2119c226821f0bf601643e487d10f961df43c98887116e01fc03e861303ea031c33c867128c523be2fd934e91d70f0c1e388558c62029415147a9843e1f2c7238887043719e4309407b998a577c1e183c5078e01ec2dd85d70b7a16fc2f885ed0496094412980550036007403182a305e621541fb83c3078a0bcc1e382a3043639c46d78e871c2e3a241f285fb041200bc30f821f0f921df443d84070d2639da10dc3c3078a0bcc0f087410e9e083c34a850f0da64fac475821b0f52133c774421b87860f1c15185fb043618546d1889d110923ae34a8ef51bba3ccc01783010a02133c07d82211afa12ba473c02f060222ba44ec5fb07ca1df443d88b70c42187c237843d1e29215667c8cdd19e632fc6648cd10c3e0f942fd82090d2a2136a9286148fff536c30947fd8c3e21ea10dc5fb0c2a223c3e983c5078200bc9f488af02aa0c0410d47a99dea3704738802f0d2a0c043589599115d1b962ef8271060e1b923c8c27d273916ae00b944684370d8c73241798ef604fe3e4822081eb171c179407b998a577c0f083c30e820f143a783c7078234dc2d5850f00f6092412595a500aa006c00e85c50b8e17d436d82a305e62c9c70d8e651d263a7c66a813f1d3605e434b80f4827f13bc6b580f706061474a15933081eb0f9426584071056209c3c080f51ad613bcad48e9a81eb08341e183c7005a03dc0a8801115020a34533407b998a34dc2d5807b0996094c10d813f01ea32e467985fb0bb61854442888b108e220c28e8cd11c1a339c28080f90d2612ba28ec5db060638aa07ac3e51a6e086c12984cb0e921d040e981db00b2568407a8d9519fe17ec2ed8615110a1df445b840708de14046c48e0d09d6359c2d08d8f041e1a543d3887b0a76186c9c140f580b2094c26583c5078200b40a8807f0f221ea442e80f506c605441e283c11d3e147497a8f332662383407b8e8681eb094c016815101e91ede20384af0f4b1e0441347898bbe1b96a6e88ae827f094c66295df1a6204fc66e422b954a1504554413f998a577c6bb8151005a3bd43a781e10a1e132c3a083c507821b4c2ed8aa314fa2a3c35e813f0456127470685031ce2215418187ff1bce55c2115cd7702a20f0454783c315060f1c53785db005a132c77484f701f21a4c11586ab109a2ab445488a5108e15c43c988871552020c30c84b102c21b943c4422b87860f0437b839126123aa210dcd370b56132caef87490e82074c0ed874f289613bc36985390b4208ac10d8ef51dde3ba42ed86930f4a094caef88a91156217c3e987b71b8209f4749815514d2150455247b787860f1401788af060254fc73847a78bb6185444588830f4b1aac2aa854b194d086e0e987410b42076c3a485390e9e1b4caef81e10a1e1e9479f821b1e651e9602c87410e9e1b4c12985fb0bb61854442877d116e101c23785012bb63c142138aa50f1f1454653422b83a61d042d081db0e9214e43a786d303c2143c11545b78bd2)))) (q (q (ReplayFast.packedGroup 6 0x393e2f794de9c8f163c2c98e438c4e10e2715c58d0b1e1c5c2bc4e278bba16442c995b31a6a507c9828d0c9c37158424b80af03de1d641ce82d52966540a70bc6f502e60e1a706c75d0dc253126f3c21304220a126ebc76d0db51b763b386dc9ba354743094dcb8bba371613286149b8309e410d4db78bb638426d7c36b054136a602e82389b47368c18083031ed1368e7b683131ef91fd642787f49b3f0de419182ea9b1f1db46b3d57f0da5357e257800b080d35562d186489a9f1bac29a4d498c52192a69fc6290c8d3496313843c9a431aac68dc63b0c1d3456318843e99c317646708d0fa9b6087a67fc5790b0205a429e4ced8f9e220c7084ce78bf601642024cb98c3e4f42604c323049d2ffe376871a960317f45804bcb8bf618525cfc083015e047a5b9c32305dd1fce9df94488fbb105403284228faf0e9c9ef43af806a00bc7af42e181f60bec17283af044508ce29593fa82f300f4ab44125978a04940bc84d70466132c147c5eb046b00f4ae6423386020c4c6b3412582f2132c5e284d71cd634ac6b8823301ee0bfc03d86951b1e0492119ce6b00f635c411980f705fe00e475182350446169c2d485e51dae32e4710836d2b0e0b9411887f30fba0a3a11ace6b1ae20bfc26587cf110617a4ad5423380f6363c01c82ff01ee01ec11a82e082f32f140bc8232875f1fbc3e442e185c21f2411085a90b4a0b8c3eb823685c34c2c3f78b9e846b37cc67642339a56135c7358d7105fe0f1c1198bcb1be63884673807a824b00e42f48125044108ce2718d7082f32f1426b823319fe138426b8d1b02f2343c07b82ff0bd600f41f1807b07860f141e38bff18122f2c170823104421f243e9823482f303dc17f84e102f10b7e3c3880a82f301ec1e183c5078e2ffc6048179179508ce26f8232851b07c4a8142339be608cc6af8df31c2e0bfc5b1412587860f043e887cf0f56220c09283af0d6508ce1198d67062638c403d83c7054e2f2a119c30116e601ec1e183c716fa2d3c16f8179851a17ac01e83e3041608c4119817896e70f145b942a381f61a5c258423580f6082c1e183c7046a08cc3e3877b0c36022c1514d0596ba2d7c1c78ab2801b00341724cbf8c4e192a5e3c39116bd2f1626b8bc51b6e36bc17e83c3178a36dc26b8daf1a0a37cc6d1836d00f60f1c68a8bc68fef0b943fb87c699670e745c14bc589ae36bc6dd8d0507860f045e28d0b1aa92f166828bc501ee32fc4548695060632ca65fc7ab07860f044538175075532ce2f3803b07860f0435986f7076205d4a1b4bc587860f0426d8dd703560eaa1dbc33f0e820f143a783c1076d2e7e11b85af05c5135e65f8bc51a0a38341e183c507820baca9f82ed004232cc1d68dd11b76355426b874907861d543a083c1075606ac97f8dd709f61c64aeb8dc50a4a2e7a659c3c30b9a0f1c1518da31ba236ec6aa84d700f636dc1888cb31a2b0a9c6d44cb387860f1c1e08bcb178e2f2427d8391071e2f3c2bb8aca978b0f0c1e282eb05da16fc2e683c700420a8c34780f11aee372c03d8cb31a4208b46958d0f1a2a0a9c274803b06160f141e383c1178a367c5e44cb387860f1417685bf1aee32cc690c22d19fd32ce1e183c505d60bb42df85cd078e0084151868f2b6a34946e58cb3045a34aa659c4e9045a0f8c03d820b1a42343c141861f1966352496985fd289d34966e08d251a9e0f0c1e282ed0b7e08b2692c3e31aee383403d8deb2b9e34fc68784d51a4a3484ada8253050632cc6a48d1500ae4b4c2fe82a71032378698582389a4b0f0c1e08d252b820eb2692ccff061637ac687807b078e0f046928d15054e0f2c5e44dcb997e179c2f08dbb1b8334acae78ed6997f17a465f4d95802e008405b4d89803602da6c1c0171a6f008405a4d3187ea51742574cf389aa0fd265fcdc1007a35dc706807b19e60cfc12b8d311b1232fc69b4d3199e63704270807b007a095c1838d3099e737046bb8cf31b96365401e8e0d1e660c4c6c182209b9701ec12a8253078a0f041af8e349b8335dc706807b1d8e35c401c83131b0608846c7c2551c79360e34984d92b3535f626c8693267535de1e183c52a7d358e12a82571c6933e631d93d299e70f0c1e2953f19e6383467c8d89099a00f41fa88210fa621ac6b14d6ba9f622ba67cccf3007a01ec12d8313115e1f4440f8b1a99e70f0c1e28cf32a7e0c4c6b84cf39c1a3b1c1f48d2b00f617f412d820b07860f141e382eb2a7e0bb407880211ae21a3c2e6803909b20a8c4578e210f92211c43d84b10c3e18842918ed72bae3afa676ce2119cf0a9c71e4cb987860f1c3148cb899c317ec33b861299a319f43094cc986da000a662c5fb0c2532fe18483131ad52f660d280ba963713a41fa4a8386120882540c03d29f6087a534c03107ea4e5403e46378bce0c2407ac03d1a6101ee03d8cc50c6e03d2533c9b9168e0b245af4a3f8b8a192a31bc63704fe565207ac07b01ea28fc2ef85dd1b7528fe76885eb1bb903d603d80f5198928ae58282c91611261e16a82cd17b123c633786128853189c9c14347868e2c6a07ac0f50852568a3d4c6d516d918deaef841e885333742148cdd0c6e36bc17c8db30f5232fc018869505fa36dcae886f70e2e375c27283f5103a220c35548eb8a02101a44ec4cb07e920a6009801d02651ea614095948c6f) (ReplayFast.packedGroup 6 0x14942a0939e8a4b3c642928f3c9857086c056858f0b26340c6ce8d93271611446c0421b815a393cae78d02815b02b4723821b1856356467e80ad0d0633cc78e8d610c3e08342ec8e251bca13ac6c683e91af638ee12993b89c4b3c546f2c4671ae933ce2348d92985733f410d80ad185633cc2348dda99e738ec2338dbe98571a0c67e85d9015a3c742c785931bca33cc9a18f091e2638947a78ecb041a187c1f4887d18562094152843b0872006c2e293a51d7a1404203936100b237fc66d827f049918d631a860e9e4706a42bf4f1388ce33f2784c46726861a4c7654ec3aa3a4f6273bc7030d5533ce6798de59e2a1d3439f86d30e8e13c438c86830ea21a142c685932a9e3c8472987030cf232ba67ec0ad1b3a086c6f2858f0b2610e42de94de8f1f008409a421b815a1a0c3c7821b1b3a390467e8f391e7939062c885930bfa17ec9ca4cfd99fa177c104858f0b26390430d843899fb00d42ef87c9043e4d24129825b19fa50247094e63804204b2720c3e90d2621ea10dc21b1c823592725c05726813906056821b0b1e164c21c85bd08d2119c72d944b1c8138ee2788f149b3306cc096478f9c8e02b2200c7ff043d086e0568e470d064ffc3e5888704da177c05684011aba086c6ce44018ea21cfc34286830f1e1002679c46708d23b3a200d3ff0f9200d410485910b1e164c79c843b0872022c00d861b0b8a4e94679867917562ecc5cc892d08d23cc42008ef299e71f4c2ef82091e7a3bf41f485fb0d261f1a3c7c6830f1e13c42c78593087610e400d85c5274a1062585cb0d16161454520478fa7fe1f3444987d10f2e00d42ef858d0b1e164c21d857b0af210e404581750dee186c05880e129963cb2056c6830f1e3c9c6cc85df006a02b467993ff1c76392c3a3873f0e363c8a725c58d0b1e4fa271dc7d1103e132c27883f51d86115476d4cf38f1e3c9c6cc80ad1c96115473140ad806a1a0c2ef8f4b015a3c247208cf310421f4c73b8f131c7539de2c6858f1ced3c4e1878f129e1302b401a86830bbe4ffc3e8881f27ea33ce9a1844f19e63c22056cf4b006a1a0c2ef873f0e9a132c36980ad0cde4f7c13693ff0fa21f2c40f888707ea3d3c30840ad9e9600d42ef858d0b2602b41fa88210fa64ffcaa78e52a8c7040409653ff806a21aa056c0350bbe39047a7826d01594fd69a18f4b1d961cfc3a686d3099e32366468a9ca7a717c49ff4d999e4e4f4c9fa8f191bca013498385f11b3150de38b857ea7eb1e3c7938f4b27ea116c2278f02a85754741fa53f59c9e36fa9e9c7510e7e18cc34286830f1e3c9c9a193d308aa3c246e48e4b009a19e49fa8ec309aa2e8a9fac5f1288d4fa60d4857aa7bf39042278e4a9def3bdc40d53d38f1e3c9c278845508ce3b0a9e8c04127f204ca9dfc5fd00ae099c11c53498bbe4d229cec5df043d4e5677e941f1c254d3e31482a0a68713b474d533b8c4221ea999c5fd0bf64c266d0941f1b853c9e6c084491b0d12a63bd84a910f535ee6ae869310991e3e3c78f269abb16442c985fd0bf63574a0f8d7a8f1f1e3c229845f1e05357e2c885930bfa17ec701941f1dc11f063e08472894f16d42d68d5e8803129c200877a9e9f16442c985fd0bf63b8e6ff941f1d791ede2c8858f1cfd1e3e3418f0d011e3d3c3db8ee30d06176c39f874d1e8a3cc43698f4307ce16342c8858f0b2632642808ef3283e105c7058cf10416015c1338615110a22343bd8793094e1e3c03f4c998b22163c2c98c99084e31aa3dbc4cb1e860004002803700563b3c6788f45082e3cc477986930a021eda7a7cf0d1e9e3b8c7b6c04f28513d3e22a8f489e8716442c985fd0bf63cde705941f1de53c9e6c984531b013c4e2ef9342854714941514ef7910e183a771c44f1d9d3b5608082f09b33113c76d4d4d80864c1a67bc58f0b264e2a646c58d0b22321428a8c8c880b0174300840494b71a4c77c93328d071a0c76a8ee31e26110c79346839e4e1a0c6a6844908c2296a341c73f0b221d342c7859327163c4c22384451e9e3d0ca8d84eb0d061b4c7b68f3719ee109c20b8ef70a0231aa341c68309e2366297ac4c327ea00742e393a49b3305446cc4a5b94b63c4a7b6c6830e7e16342c8874d0b1e1b4c3c78c989ed301949d24f5f8e8e1cfc2c6858f0af215ec0d5871a8b5716fc2d54a3f8b7628fa7a5c5ed289538ae2c681d503ba163c2bd8e2b03593d162778e9a9e7f01449834f398b22163c2c9843b08720084799c5cd09913c8e2c6858f0af13c762c78593014a18c42204a5b9c8e3d3a341ca5b0d063c9a78ac58f0b2610ec21c80150b7a511a341c7510e7e16343418f15090e12245534f158b1a164c54a8a9789262a5a52dce471e261cfc3a685930da6296c2138a989dbb0b5476e4f059c9e573c0d74eff8b22163c7434a5b8b1e296a77cd42b0d653bd69be92f49da33b442cc4eefa776047a774c85910353b8e2c785932716391c6a684671e9d3b763b0865503f6124475cceb907a53b46a3286809d7351d44084ea9abc6020a713cd4d09be389a74fc5910b1e1a3c3498d431cff040c2644e659106222a713c5dd1cfe389c446881f1cca0fd274dc5910b1e3a22749c10127993a2608184c29d0f0fc49cb4e838bde51fa73fc253293234241368d189cef1c5c0d4857c9ce334d4a0f8d0c9ccb00f401d8d091a06)) (q (ReplayFast.packedGroup 6 0x370c18980390bb639141368ced0441331e4428cc70bb6000c30a4bd986020c2445885b306464be217ace0103ba16ec13f947e83bb1cfc3a68f6903ba22c45ec85b305ea370c25386d50f530c2c5b642f583ba22c45ec85b3061207744588bd90f510b9626c86b083bb3da4700806303c61d3416d81dd0b660ce4127827f1b860bd43d4420f9e3a3b841f380990fde083c43d82e50c3636ba3d4c73f0e9a1ea20eecf691c023574140949f03ba0c0c2ed8e010d2a36743f788a31c21331e1368e448b63177c1368cd129b608820eec75103ce02b43d393291dce077478e8efd088e3b82001c5f50bfa17ec3a380030fee3da42d884a71aea331c18088b0998f17d42fe85fb00061fdc6af8bd99ed2337a2d8c5fd0bf6000c3fb87470bea38045ec8d7504fe51fc2df830b06220c0c2d985b111612f6617f83071162331c2d940038bf617d45ec800304a609cc13c8d751bca4e947224de5894e04449dc873f0b221d342c78013003a4c7c2df84c90da613e4a0140038bf617f40018d5f9abe16ca001c7470bfa1d4439f858d0e9a000c0a886d3062629246ba827d0d1652fc70245b18ea2079c7008eab06460bbc176801d06f24ca412840038006129c6ba802f1c8217f42fd80ad0f4e340c5ec85a50b5e16c46f292d31e9e087c3e788831cee3d0c2788f5e9bcb169447c48b18b22164c4584d5f8e8e0c241858d5e9b9309f49dc4da584e608826cec315064639d407b82e29ad716942d794309abf129c6ba4cdf9c02331e140806318112f662fd85fd099e1374271889d1e864d0c68148e7807a35aa458ce75283e37c244ec5910b263824a0f8eec8fef16442c98cdf283e331a3a3c73f0e9a56fa2d9c5910b263a54a0f8df4827f08243fb887b000a04fa0eec58f2bae340c02380030ba21d1c0ee88b10d06176c25385910b2616cca0f8dc31dc239d4714820907ce1a54310887d110e39146688ee68b67129c39f874d1b4237c418095be876709cc47340038ba2340c25380ad0d06163c2fa85b30b6216942fe85fb1aea1e9caeb8d5f000638046f893a500aa006c03287e1198e00bc47387c90fa2207c1d98de901261dec07d8e091e8a3a6c44e8f4e8767011c3a381dd0c520eca001c0470d061d1c2c881dd0b26507c00188b18c5202641d9c2a117b20e12001c5fb1cea0c042c795d71abe16bc2d6874703ba0e24714809307663aac1b6829300061f643e488b0876716342c781a507661c5c7a18d9996ce2da42a28ab28f4f16442c98e708ba302b434185910b261e9c2fe85fb1ce21a0c3d385fd0bf616bc2fa85d11a0604040238d9926a2177c080874703ba0e1ca9f83231c0237e49d2830f00ca1f8410e87cf110604cc26586b09b33011c68cc099016d1e9e68187a706464be42e38d191abb0a049fb4d198b261644a0f84208fc3096c1398cc68f4f17446ae8eff1a061e9c3f08d988f4f340c05686830e7e16343a6858f1a86346474f8d0d09a6096c36987a69b3304043a3873f03ba011c09681a7034a0e1c38e82f10ffb17342df864a8fc3340c08080ad03aa07743149539053a0a7c3fe8379002a36622e8cd03094e02b4341875103ce34246ba87e10c5254e415f809905420de40238101042e1cfc0ea874d06464be41ef85d1004e08fcace4d758b22164c99947e18b1e575c6e48da50c4208342ed8eff1baa1a4c1f4810110f61f1c44288a30fc235d40d292d50996183c355866f1b031bdc3244d759b4a163caeb8dc90e8e07741c3953f064636846d68d65841a0a9c45f4d6181320a7a6aec75103ce0afa68ccd03015a1ff46a34d1380ae4d6a681cd130b1e02b46818d191b3a575c6c083e70d06129c6ac85df041235746c38d611aea17b46f2887d110e3594668c5df04da33426f2cd191b3a1d4439f861b0d16191a6b0c58f2bae110c6c04d19815a340c2c785931a32129c6ac82090d06177c6c38d611aba344c1f3887d110e19dc3074d7b8b1e164c04d84409ac3187430f8d811e3a358268cd38b1b01129e10d84a71a32573c6ce4d19843635ec68c8d749af7129c69dc5f10459346610d8593094e163c9c5844d1b01344e2c8858f0d261a546c68e871ad13216442860e8437086c25381a70b1a163c2bd821b094e069c0248c85045a02ec2dd801b274932162788418894f086c05686830e7e1d3468187fd1aa617646898d351d3e321436984a70cf23462642cd131a6a4d0c6a1873f0b221d343698501099e3212689c7fd1aa61a0c2c98591283e343469d85d92686350c1f48e9f099e344c45186ab0b1a163c37b87050afa06a46944d3b8bfa17649a18d4307d2132c74f8d13110a34864518d209a2717f410585d910f6149430e8d131e3a34ea67ec61d10f530ae442877d26c125e60fe9302894f17ec9a18d4307d2164426585010c1e25e4442877d108e129c43d47fd9c4e3d2c6974525841a17643fe421b8e8e1cfc10d87190a4908de2fe82a7062e08da292cc2b043602b42928d7b1bca389439f81d507be33f2712c7510e8e079c0ee81a5045a4ef439182bf076a0ecc2de85bf06ae4f3497c8021293937966a387031aa535ee39f81d526fa33f66bd87030e0e354c67e8eb69af7351c7a487051d6633f60d283b499e70bbc1c445259856086c3a8873f0d0a1a0ca6f85bd0b7e1edc2928f491cb619e45e045258b1a163c2c98439176e) (q (ReplayFast.packedGroup 6 0x49dc3c28fcd00ae4a2c33e80e317824c245344a7d94fa461633c90938e7a1d2c7d6c6d3177d29f653e8fad0cfa4bfa7d6ca7d22bd2dfe01f80b694fb1d1439e85f10e363eb433e8a7d161e098413c93410b7a16ec22c8461088e3f048c29043267649c253ecfad0cfa29f458782610e8a1cf438d930316fd29f633e93030be2175c93b90db007613a499983f52326206c2fe826114f93eb63a2873d0e36424c33c8fad26831c145e04fada12619e4587826104f2462c98192d505e6089c5b580431ee20c0c7d6533ba93e19ac9c153338be249dc98190db007613a496a82f324621a5418193a8a1271d1439e871b26064a2c996826126662dfe5bf92d521260c445b553338e8a1cf438d928b265a09e49999373278d4cce3a2873d0e364cb4168874b25aa4b4c3698b90a65b1cf45898b0707360e7c584942d155d4c8e4438618a6131aa45b552ffa2921d1439e8b0f04c209e4881871b25fd4b562df85bd0e8a4b9c96a838706460424177527f8e8a1cf438d8b7f24fe2f02973c5bd0b764b9a981c04d044d4bfe2de85bb0e7a3e1c031949f18120acc96a9131221a2dfc969836d05a22dea97acb13155e0e7458452f3859e2e3a93fcb6b07360e7c5c7878b15892dfe5e08b7f24fe0e44a168b8ea5cf0acc126801b053d4b563a28383070a0acc050829ea5a750b493f82d3133226f41cb89cea4ff2b14ab78bc085e716fc2dd83231812007417942e18d2e0b823f9c0350fe546763a29550a173085ca7a50b5859a535a7afc5db0d6108de13082369e9f00d46704d6b807a35aa73bc5e11ced239e2ee88e69afb0c446be4dc18bb237027a1c5432ac53cfe03592e69e7b125ca5e4f2783f65292789c30326bd390672088ca9e13137c7124d3183fa34c26d2c5df1b493bf601a821e8b6700e42d94eed8bba50e236ec3c30db9372e2fe8dca855b0b5415640c98192539a0b0c161295d3b9e0fd94d29dc707f4a534ee18eea4df275ec02f26912c061338b00875f00f41d74377872e0dda759c1f129a93a7e10195129d3707cca68459f8ed2167a1f1c3e325a522fe10688be9167082445948178ec6205a10dc1110435383e2c792fe885710ac7074e95a3920a9c8d34e718c2617ec2fe919f233a105c22791969c8b122c06381fb118652140734e41858a241a715c04b28dd25c626c89709c533dfc13482771f09389e046861f052138962f383f49c2714ac21f4e118d9e54f2702c56d1c09382604c8095265120fe2cc883f08e9381625981690a71380e101859c9c03075c0e781ae80d301a40f44dff9efe37e613a827b2ad5172607b85c89beb17f411c4df186260c0485b4ded86020c4c85a4de986020c4c85c4d639ac601ea6f2d4e305e136be0f881fb03ee260256ac97b0a2a25fa543ca8708c6113493f4a87a4e611449384a7395aa29cc6068115150d29ce08e811714e52b5651c8ad502322b7a6d0d2f315524bcc2898c9e9b3b18c4052856f087d35d6ae786869abf198c2ea4d31859a031424c87bf275d34363b1932299db031c248865508e9337e04c82a0998f1cf43a2871899331d943694c8d8a824eba644c20107b92f660fe848f2ae9296e1a48aa88b5716ac261497180720c4c52d48b184fa5262171c69505c5227618983031b6121ee01e8d308fe31404ad747a785a603b22e4c039265a08822d9c307044110ae21581dd07fe1062215c5c91c06077439f874d0f4e34342158e0b0da616cca8d8f5e885717242158e028f4f172470187a70856382a3d3c0ad022202a42e48e0303ba1cfc3a687a71c2638ac36985b28f4f172422a8e028b6713ac2d98c988b9307741f280031e3a37a41068cf71a1a02b427185c91c8e384c2ec861f0f4e3c542758e0901f2140434985b98b7212ba3d3ce471c2633dc68684671bfd17267058cf71a1a117c70245b38a023822215c4451c090bd610488b3275622fa107c06305020c8c60485c7041d07760ee85dd0b92175c2d98f3f0ba107762d985d103ba014602887f083bb16cc2e8842b0b261644a0f85c905ea077466342f5ab9e391c3d3844f1c0507762c985910856507c2e483e305ea132c0ee87f725a6206c44380031b8237b217ac5b30ba24f4c17a842b83ba107a17ac42b113a16cc2e884a709b210ac44e85930b22507c0ee87f705ea09e46f6442b8b22163c97a42f587d20fb417a85930b22507c39f874d0da6000c30a859318c2163c644897103ba1fdc0018885111a21ec40f842b25a6380c78a85c88ba316442c993088b672f640ee87f7005e177c0018c8d198e337c6d283b306260c2445885d10b65337e0ee87f704e6177c00194dc991b00bc2ef8dc1191a223a663c5910b264e52646c7d326912f662c885931c8a507c6f647b7874e1c722e4c5910b263b8a15ec1010269083e1768379057907760ee85cb0b921714001873f0b221d342c985db05ea083ca0f841700ca1b4c6ff84df191a2f6408884a70f6e3684458803d060250c25ecc4df05ea16442c78d0309f200ec9cb9431060622c23dbc3e3015a129c68187a71b4201040808d7b041200f40138e0307ea026440c933b1bd10bd62c8858f0d261a5444e93971161083e17a8dc30412380403185db03ba172c2e485c70b8a000c6638cdf015a340c3d380410f6e2f646bd889d1dc20fa443d86211c52026401380f10202083c4584cdf85ea) (ReplayFast.packedGroup 6 0x1f243ec88bf27064ad297fc5bd1fb24b34017886b0f921f6445f92fea60300fc04b940b030536a698080e68c0318046d4559b8356331a3f4c7e92bc1230e0f8839d11852196432880cab2b2c245874f779eee0bfc7d95587822a055aabfc2191b4555be5b48a4d0a2e2d8aab5c513175506e63a2873d0e35062e0c581b9031955a63a2873d0a7e1c62ab1c039043d55469ef9092aa9f19f483641bf83de156474d932d10e221bc06e87b10f6a06fa9c3c30120654cb62ac8e9b270e0632979d32d155d0b1e1638b0f13960b145aa527fa4fe2c3c97989caaa7b32ac555903f8a2a328a13bc27704ba44024cbc9fb16da0d144cb4c378cf240fa595cb6d186e0d145554b25a5e249ac33c9268948f291c5958349164954ee02e8df4aa4b026c05b5513a2a23ff42279156aa074d248a8845b1ff953ee1419372a9eb2aac64885171955539e037824c9ef33de41308f84a67701ac99d54a581965292a6eca0f090e28a21bec1d906fa0ae2a6bc67925455356a6a867d0cf643caa6ad0ef0cf243b2a69c73d0e961b5205dc0bb212553461ae8bbea9974e6c5dc54c586f20cf2a5ec0132ba952ee17c912a96e34fd49b2917f047a0d141a78b70a96f0c0c87b549f81c612244e0530d94c22eec7d6c51517590b1e7d682c705a626da69bc0471a6d08e69868238a6770ca412740bb8176461292cc45508e5461692c867b2309496699d9164a30b19e48ae4f7594a60b2c5254cf38efa101a1bec37d014252da112c37d054102ee849918519e617c405d873d0e963dd436a94bb26fa073c10093d9044a2db4a4e8a61158e045492c8345272e2de292cd259219634dca4f4a41930a0b4c52054bb9eea33cc8c2874b0e7a1b5433d8a610e961cf436a8b6d17220d3c934549f88ce40fa7bad185017650e4a4f8f74a967022c21e54af8c762dbaa53c1a90261529604c82b8a2ff294c16a89849eeb4c0c11393bd0026005c0218f7524fd42461d282f09eeb52942df93d906b20bbc8488fb106063dd2848c5bf0b76093c17794a701ba26a412f9091060645faa53cfe9060640c2584cb0905960b445824b0996120b1c5a654a5960e0b4c4dc5185a30a33ca9fbc5fd0c254de608a818ca6cb26e416a8b5e99e733cc8495333a7ca01f297fd383256d33ce05d94a50e961cf436a8cf325fe4ccc9be81cf04024d9413f833b139a2db45638a6116f20d140579040a6cb1cf467992ff0e961b5414489cd16da5274530823d16f20d147df80dd20814cce3a5873d0daa50c297fc74b0e7a1b549ec4cf38e961cf436a8049277a33cc13f93330e8a1cf49fa92ff0e3206ac9bc52ff87160ed49fb92fe99e71cf49de80490b7e0a246799333a6fa067c05c4cf38e8a1cf49fa823d05664ccc38c81ab01660eac010809719e54cce15987450ea21cf43a583ad076a059c0cf933326c9529605d943927be527e1ab835d07aa519619f9465293b54ec4e654658cd62db49cac3c9071627345308b791736519409d858b07520e9456393951701521683680dd1fb151d65a382cd137151965e183e1139934de0d28d37025950e69e394319722500e16a89cca7ef067c4e682d507c14cce9998388a7eb4fd416682cb137d4fd65a682d5136d4fa60d580b8a7bf4f1c9eccb1105a627329e3c73d0e961b4a9cac11501ad3eb658282cd13510bce13c93c6817702ec1798fad27294ebe0a49397847a0cea9cac73d0e8a1d2c38d86d5177e1cf41ed863b25fd4d0608c8abca65b0b4c4cc4fad8e8a1cf438d932d26823eb433d915ca65b3eb48a352d5891e2e6293fd27f137e0b444d4527f85a60b5458450d9a4ea11649444fad8e8a1cf438d90d91f5a49fc38292d525ff2e4c973c2d5139d4b561ae8bc29f5b1cf43a58fad0cf64a2286cc5f10b7a436496992d5265a0b449d752d5a4ea4b54587844d05864a045aa866b2706119c82652d585a2558286cd0d90e0a4b545e050d98e7a50b498190d925ce2b1452f811516d54b9e31d92d596260b4c4e752d3971e0f2e31d8b9285e702ec94a82f30e7a0f6c93783cb0e961cf436a8b9085e702ec94a82f322ca1d1439e871b05063f6c112827d0b7e49fc96a92d305aa273c1cd89b8a5ab1cf41ef942d25aa4c7483b80dd139e26641cf89b8a5ab07440e691ab0e8a1cf415c91cd070e0a9c97f8b4b072a2d62969cb5f06220bf4879924917220d6c97c42f381764a548b287450e7a1c6c98190f306222dac99682d105e646ac12f93731fb50bce996873d25ce4b548e682f325a62dec1b69248817702ec9cb9394a75f2dac1cd8bc0a73f0b245aa53978cf21cf43a586d5177d4e5605d873d07b61d2c36a939524fe19f493583cb060a2d7a5c1d39707360e345c1539796f60e545c95395a49e4d7e5c88b6d26b70d3c53040bba30a02ea9a8d351229611547fa535188ce11347fb534988b211847fa4a7da29a119c7fc47858506108a05dca7d017645243a2873d0e361e1499dc67d22bd1e165b58bc1177e0e6c1ae8b8e8177094c3a2873d0be209f414182250e361e1493f867d235202ec99d4a698d522f0a05dc5d71fb24a8c02b80bb20da03744e789b90d5229a205dcd1901754cee3a2873d0e3616fc97f82fd0622491c76a90eea667041417740bb870e554c0b780baa5ff2dbc5ae8391072e2d7ca168ab28f0b1d1439e871b050617c4129833f0bae))))) (q (q (q (ReplayFast.packedGroup 6 0x2d32996c14906794ac61cf932ca12702ec330873d0e961b4c7d8cb11139a0b145ab4a41874a192205dc0bb14be4ac452080bb183f4c045304a418176290256bcc1f1f622b5a60fc115022e307a7d8c11915e507ae0f59341156507ae08a811716c502ee05d8649256207ac9da8fb1017507ae95881eb058e4c04a0541eba1264ac49ef930116da19ac9bc92b127be4c0439e81eb07be4df419f939483d74ac49ef930103d62eea9cfd4110b3107ae3af93df03d64cf624c933c83d74ac410081cf03d64c04327874b139a2b1c5cd80c7261a2dc4287850d09660ffc5da8545107d4de69589379273e502ea4e8bbea73f02ec95893790bde4e7c9d5d3d9177d4e7e1ab823d05094de639e874b06b21b529aed2d513954cf624689c0a64737c433e8de9a64637a26f8cdf1210a0c0c8954b358a2a2cd2999c06508fd4c8e1818313225d4c0639e874b25ff0d7436a4fb18e2e54aa7c2cf8506023ec2976c1cd0a714ac6a1c9092a55b15c427e51cda90619228dbc5710b35459e0a184c6a10f421c13c826d1f05421e8ae826b1fad205e2ab88169fd71d8c40bd36d102d37a66f490869f37159c29d4f97850e08f47cb4f998ff60c827cbc36305153e569fa8f6793964e7c5c74b09ab2a2c245c782c316a93aa62f684229ce317ec3c44e458a2a320a6fbd333198937b607e814a99cf1d4c3a8874b067a0dfc0f44b718a2e2e9205dc5c301752d6e0178ea8925b0a9412848bd821207a2456ce950cf646ac15391cc91230d3c1a48b5a90574bb48209035089a40e237cc23d06c51ae637c887e8c0305cc0b584c687c300bc75e805926b904fe83a94a71fd502eeaa880bb027e20ac4e586b907c218041648b8f29a2514c336c495177118065aa866b08eb122c5cc43e194be01cc39e83e10cd62d5416480c5171e5344a2983db26fa2ee41008ac5015e0e2c0fa80e70f361e7c3da88731d362f04ab4937916d50f8644885bd0b7619b41528b9914be07d412985d708ea0a04159823d16ee180481d83e1236d18061a28b6a88eb01cc2eb864f115a11d477e87c90f961f644438e271ce2184c2fe882322cd11d606380e7200a1e642fe883b0c2611d4442930b0c0122462eb825320da4b349ff87c1a6461f2a35cc0bb2aa204fc41589cb04320a2c35c866b16aa0b24a688b8e8d7302ecaa8813f1056272c5cc848b0bae02ecaa8813f105608641458287045e16f42dd866d054a534412989cb05661ae445e87c1201d1ae61528891043e1f243e587d9110e24b406e8fdb0d72184c04685ad052124b630c907691e7052419d48bd9dfa03743e48f970fb2389a415d439117a20ac335873d0e961b6ca4e482b8cd620ac23782530bae0a04479867b0cf2469c8358efd0f921df42028455255a11dc95a48f388de175c6fb8035043e1f243be88f30cfa46ac202845b2562105c95448f388de46a420292af082e11dc9bf482b88de094c10c85bf0bae16ec145828706ae51d41288013003a1034177841f07ee24b4099882b1ea223ca496c3f7026655fc6f48ce71bd922f612985bd0bae16ec33682a5125a22f433d8679115a0acc8358efd0f921f6471391c8915b175c8358efd0f921f649858e27234e47243008823255a4ad420b88ac917b24b42de85bb0cda0a94a1c83c904a608642eb88bd050a0acc6fb8035043e1f243e687cb0fb21fac44382d701c24b348e5808d052216b430a48bd854a0f2412985d7050237dc01a821f0f9a1fac16b80e10bae087c3e4930b054a4b348d4953b255e105c45e80cb0572208c9bf492d8b7a16ec33682a528720f2412982190bae0a1c1598f670cf22dc43e487cd0fb21fac72290110c3e24b27b3c5bd0b7619b415283c90bae2244a4f821f0f9a1faca4282d6917b16f445e4e45854a0acc16b8e2701ba3e626fbd54f20ed37866f087c896e3087c77e802f1ec924b671388bf052252cc8314891805e00d47b343e19dfa4eac713413faaa204fc448873d0792272c05c942d276608041c58bc12ace0f82448d551017604fc2e08891010a4c044488085007e16f42dd892d0cda1cf43a98751017202dc1008021012a026c9be81e908fe0d5c204814a925b1cf401f80b9016e0804a52828126f9224612982190b760a2c14383571122502c12848918ea61d4439e80130036019c03580b3285a080499e46b99f360acc7ca413faaa202ec4488b71171e272c1648df713962d543358b99018e162c0fd83b914be24b401f80730152094c2eb864f016e122c04c94a501ce08bc140823d0f3a1e645bb87b10ff620ec09d8349064211cc3c38157063a49a48db85f90d7218741b882ff027d37de4e582c916aa19ac5cc89cb05922d5452f803f016e122ca528281047a49ac1a48b7696e34fd401f80b7294a0a045b88b249123554405480bb04320a1cace8b8f13960b245aa866b05664bfc3e08b990b7a175c21183f717464e0c24591c91f2e470c75e861d261237dc3e647c18c3e2d543358b99018e0864143823d16ee2e3c0fd83b905160cfc12985d70c9e122c52f813b0f821f643e48891043a087c31e802f073639123e0c58b117e0a4404887c0a5ff272c97f8f9b01c6472a97fc9cb171e0b245aa866b1732122c97f559d84320a1c12993f528170a9433582b32816527c97f91caa93f19f4a4f8fdaa81716f42eb867b0cf23f5c8e4802f043e) (ReplayFast.packedGroup 6 0x3b463af8ed09f233e44afc826704e643faafcd15d04b2469a9d4c03b09d24ea2629c6a118a54ebe2f2822095c7111c22c9200947728ec9d78ae2abef43c426a90e2abeb1d841e955f38ec219faaf8c1512179239e26f88e694774ebc0fb81f1147557be08684f88a4f1b840ae854f0a4d1ef63de8708986b03642bf4a5b94b630d2adfc16d2b7d57b6227925eabd7150c41f546b8aaa16629e7c56b0e314bf60fe946a82174f3c08592fd08d2119494e546b815e155ca354a07940e0e7c4f455e98ae21c72572c393072a2b92af3c569292d063608a818cabc70a2c1948286a99b122c63b49ff86ae0f6a4c3c98713fe31225f3c1f703da267a4ffc2c917cd27664ff8a17059627625eacbe317920e545ea48178ec6205a6d4cda90b314b662048e1098a704342634c4f8ace1c6241fc75b107d2fd62b994cc934f269c1cd839d1339269e4d3839913ed2fae0e685a097c3237c16588d297bb2f744e84bcd979a0b541668bc897bb27d416589e897b70a9c17a4a1f97b6287c4ed4a2997ba28a25edcbdb059a0b246274bdd97c20b545ee4bdb97b60b545f54a29abc628a250fca010596287a5f0cc5305922fd2502ca0517c2315c1648bfa97c34b645f04a05940a28ba7bacf752bcd2f761668bdcabcf2a344ca82c914d9578e4ef82cb1405281696c8a04aaff1d2cabf8d5eabc3040c27955db8032008c05a48bd8ea61d4408288bca07f1d841e74cab850609fc19d4bcfa2820c0491640ab979e32ac81f80aa979f32ac0558515179d57663018414abab4a2c33c9288aba318ec7a155bfab7e14f2ae6c63b293544c684483032261570618090baab7f14ec25d8580aacb12dc28653af83fe07cc0fc8a38848713e42bd4071803e006c0098243028a01c2912d0bd06064892628d3af2ac92b761c6839907362b72571ca8b03da2b8a5e7cbed059631420c6c399183e54040c64acb95960e745e755b587320e6c56855b38c5610f2655ccab18aa0b2c5fb4097812e02540f449af892a121c4d755b1809602caad4c2dd2a615046081812ca6f3196c325534583b20e22980c13906794bce024931c9f63155c9a248b5842a084c10b88b49f5b4bcc56247dd8fba106205dd3c7017537bea6f828a983f07c41cc83ce8cd312f435140bb8cd202ec06b4bd996c2109c5b34bad970a109c5c54b9b970e2d3c16489c281774e6c05d49358ad64dd23c5c45329c91cde39b8def15651cde1cc838d156d06fe2438b60817719a405d80d6830b307c4c240d7a8222e4205dd3010cd202ec39e94b31f622efc4988935139a29845dd940d030a4df410081bf16da2de4530834501ad06fe7148fac830b4c045df865f17362eec530866916ae1d1439e864f067e0d5c5bc8b6d0276035c9d9942d0f162f0c1c58b810eb61b8c16e8737030a2eb44368e0517b22ed206bca6116f204ec5b68bbb26022efc32f8b9b091e16149bc8ac701ae2e04ad4838b074a06fc5e155a98e7a0f7c0e681cf2b51035e1c980d6ab531d143a58385036e143498655a384a20a229dbc15b07264edaacec4090a1156561098217066d52769b5932e900b0fcc20f437786ee0e5c0ad8804a7eb188c32353018cde19a49fa82c7260219a4a4e557f881250e26afc6671abd19a69e386610cd22efaa94cac5073a2f02334d3c70cd152361cf8ab8a8630814ab34669a8624e6c3345465847a0d6c4794669a78e19a29d7c3f107da1422334c66928614eae10b83f10d42175297fc1cf291919a639e93ab0e964bfc334930c96e30d5ca9488b9847a22e2334d3ab26021d2c9d593af0e7a198405d866914c22eec5b884b50a1a073c9be946507bd55a61a28b6ca67b4cf45cb8491139119a633286692aa324c449a85d4a75f0d5c9d7554f8a2a2e226d0cda1293d07ae0f58a4d14ae047451a553b8a2e297aa68c2db0d4552cea4f8a610a2e2eeaa4fca5716e22e829d5c73d0e961b4c9d554858a2a2eaa9d5c661275550e625a85089c5312d499742759c5209d47bf5411939a0b245ab4803900627229efc01304a1035606a81e8902f07fc1cc8816a72b0e9c38d51678a1e459c284483d813a0a7a0b0c161107a03229bcc115158d1ef63de8186a5631aa45b64f9384da09547c95101a202457412a91a6a20309b413090fe81cf09e412f826b220102ee05d93c7139902ee07382c90176198495840e781ce4f1c5c8536d8ec607dc2aa936d2ab14d0608b818aa5631cf43a586d316ad424e2b79496983f292c1648a5290072e341648b5286eb270424389c881cf424c98089cd0176424c32f80e72602122c5cd41858ff20612073d093183e4d0405d90930e7a07d407394e10f164ecc100838b26fa559c19f835706ea2db42df873d0f160bb45dd94e10d0e54ac2f781a91be10dd65b68b8117862de437182dd0eb6155409d859910e221b43fd818590060c74153837481cf424c9a080e726022b1a073c0e70e7a1d2c9cd92ff17750566319868681cf1cf43a580e725fe2db2073c11525624de498081f5018a02ec32f8745173602bc2ab939501ce1e643cd883b0f6a53940648185084a2ed40ac8b710ad614ea9cac14d02aa02ec32085850e8a1cf438d838b074a035c5c053798e7a1d2c97f8bc2a683424c9a080baa56307d408a80af25614d06330930116ad28ae5159341137e0b0c4db5341935228ae51582cf058a)) (q (ReplayFast.packedGroup 6 0x380a752c17508ba111c7a08f112b6e069c0d58f351b2e3ad438289709cdb08d402585ed1e9a02d404d84471e2108d62de82351dd23a9476c8461088e34b476095b71d9239b442388a3271d3a9676985ef1b7a3a946968e3f2d0b162c2c2867d27fe0384b434ea5ad0a4fa475256858bde36f476985d7061e5a9471f858b0b0a19f4136968509355a962f78dbd061e3b4c2eb84971c7e09b43e0821cad0b5a1410e4a8384e22a0a9c7c5bd2b6e3b249c780b8ad471934285545d8b12161428c84cb09c6133c6b982331d913ba611a8ed3046a3b3422e8ed90bde36f42eb85890b0a137428c885d111638fc33e826d0c3108d611a8ee908ae5172b4ac8472d31517622c8f469dd3175c2f784571bb200f46b5c5890b0a137c70783f49aaf0c4c6d2423588b608d42eb8d6b1dd25174018803b08b2110c6ab85ef1b3633ecb4a8f169aaf33046ab8dc72d2b069ca384ee9846a35ac2de8ee90bde374cadb84431b8d3ba629f85bd08b2110cb4d4e0f9dd214626b5cd070bde11646a84235ad2a08642f9845b0886175c01e945d0b7a08d4324866f1c1e02e40d396a3062600f42748d6a9c1f175c01e945d0b7e16f46a08d391c2614ac010969d098e340426583131ad70fd46b58ef6846b110c38b85d7007a51742df82351a723c1c05c8d950ade15dc26342358bae00f4a2e85bf0b7a383c6a08d270a560c3cb4e8d0109d208d2707d5b726ee383c05c56a39afe56dc6c556a1834e528ab4fc0e31cc15a7627693faa8bb1354a2e569589be175c22d845708865a54b4e945d87ea5174b4c569d8b7a352c7a08f112b6e3cd2b4dcf471aa23c5cadb8f3aad33161c2c4869309555a5601e8ddf0bde11647a6538f834e06ac6b98d7d1d4939b634985870b125a526fece6d271e37f2b4bc09b004d5a5626784aa8a37026401344ad8b1216140a884d10a3612b4b49c84710ad5a4642e8826ad1f025404d9324ab7b162c2c495bc8b6709c42d944ad8b0e162407c84acad1b040c013568b8ee6166ab44c84511115a0e0239682ad0f126cb42c8450f995a0e0d3946e82bf1f64048829302be1deab40c76b07b559fe3af85989fd707fc7f55091a12202eca71567d878a1b143ab567b8d6e1d2c190822f057d59e633081209a2b029468a5583ab061672b3bc6c30da959d639e8482a5b7006401180b6a24f4b6c12850b3a24e0c4c18090b2ace71b2c287567187e212dca0e5127a1020c0c893566fa9c60bb2acfc5e92b3d59b634e86990ead59ae69288230feb032c99447e98fd20b62171c69501f60b8c3fa84aeacd304a4095941caccf196411888c4accb1b0435f85d48cff1954248867eaaef07ecabb56638d861b4ab30c6c32cbf10249d1965d83be120ab2dc1fb00f20b3cabbd57701d9596616a95f4acaf197cb2ac7730d15594e2048420aca31d0c64c564f8eca1c62b26c4092a993fc67ee83031fe1592e38b81aeac931b0c28740838eea4e22040c0830002020277cc5e7114e1a5477c51738ede166a4ecc98713b145ae8b5917304e2099487a56478c0e1d5a5eec28327712f365e68bdcac8b1dbc2d05643ab1e009ca0e8063057d460e12a82692305590610982c0ac7f07ecaf943d183f60f42b1ed57701d54d969b28b6aac77270c5c382d517452df65c38b63071a2df2b1cd613240a13a4854516ba3d645ac8884bc796ba2f1c5b756378aee1c82b1ac7450e721a12a4ed49d267158ce39c87430da558c696e91f4ac5f0da419b41278ede4c3a090c76d0d1500160938005024137de02c86790bb209e46fb4473838211cab16c4e9051d2c6e0168b1a92e317a44b84d7d8bc235f279fc1051e7d3cf61668f3c8bc717ac2f15455834e51525f3c1f517cd3e6e3758f9aa8cb1b14a3254398d8e50e2784c0311e1136960178da4a9df179477e50938dd6424a479c6cf11e5539e30594e6a9b30e9ca77531583a64c52254c3e909514dfe24b94d8a2e745cc12b911ea2d7096c8b55065a6fe419422c8461088e4142b15d62b2c5a11642309034ac5b40ec2339252ac5749ac92d845b2081589633583ef2c4a56ca56ac46508ae40ea47ecad511f958a622b844524012e7652b8ba10a2a2e72afec4df2bf9589e288851714b14a763158438a0cb4194224845b2539419682c844320c9589601193d4ac234404b085623a2360a3c9014e459c8a322ab10d18b2282096c944561f83ae14e2b0ec44b20bd586e2a68557190d3fde7fc84431fed50be2f3803b09d250bc35a5619a04e096c7ff560fac1e47eab0bc5ef263d585622f84652405584e27384e5213d584688d921904b645c2b07d11304b645b2722ce4515362a862888aa09c8b145c722546798aa3e263af94670cfd039e0738f88ac1b13ac9e94b35966a2922450c8a12be9582eab696099f5609cc89055f3a912228645095f2a1e3138c26e84cf21e150961b682e09f2750946924f798bda4fd202ec05d27c5039e0738f931ef1581e28a8c6892ef23ec4bb851512f9431e85f84d5218d178e2f185dd22c958162ef85e50bd64aa2302c6050499580e12d8788ac0313a426c9254abff1a5435955fd89c6427aa2ac04709da50ea7c4d4551f523e247bd5455abfa515487a55fd84e609648b955fb9f5209c47bd4f8984e6096c7c455f98d261aca7c6d5f91f963e0412d8f8cabf357e48a3826721f557e612c82732321) (q (ReplayFast.packedGroup 6 0x1ac46c583132772374a24dcf2f099e1a3a1f7c0810cee111c22c85db038e117423083ef1d823b34696852b2b6e1734a2e969d10ba35cc445851f0c3236f4129938c87df0204230845d0cee111c2ed83ef1a8a34e4275852b27a6314c6838d1d06024e3a1f7c08108ba19dc2ed81c70096511c20b84eb0fda5a2472c40818bb6071c1f7808109361a6ca2393d32a363db401480451a0e340465a831304e6138c0a8877f00fe002cadc469b838e132c34d853f289613ac4c88ee910ae211cb4c8d41082e1fb4ae787f88d37132c34d81c7082e222402283eb1dd2215c42c877d11262294ade84ef1a6635e428e8e73042e04343508861134612ccaeb84451dbd21866af847d0906026c422c0d1004d1a6e26583eb038e3ba442b88472d32211427b8d411126013c4bd886114021034204840b0d36175437793750a6a03fc05180269403268c9c185350a6e1d0c0eb850c908b132c77488570efa56f442c88a507d6071c27788451a8a3404699851d1a3a111410b86a11a72189c2ea840f0816268a422c3eb00961084422897b097612e425989a3081a357cb4780269347162c2c4858518d645cc633497b8b16161caeb87330b361cf43b7958318e521162c585870d361024259895e8d3716242c2897522e625ea24dc3ef13461a6c9e984cb1dd2280442d88450936117c72c4a01a7a6132c2758ee910ae216c42388452d32126c72a49a3838e0114a2384170996117c44484eb13234ebc449c77d108e56f4b4c8eea91133bc4ade96911dd11a6e1f78081038e1a6ca258f6d099613bc22f868e90c3189431385348d1f1a3c797484fad265a6234dc3ef08be1a6c26587ed1dd21fe6265885710c2211c3e996990ff213ac6c88d571bb11fe66c58d571ba51fb62658cef1dd213ac42b969519d11a6e1f780810842117c0e394470d361fb406f8cbb19823ba445987d310c11fb62c487ed0812284a3f6c58b14111a6e22480150d36037c3f68d2509c635fa3f6c5c10b1216142048ba90b0e16249cd8a01143a16242b485671346288c39781c3037a1ca42c4839d1322045c3de469b89c632ea2e0c4e31b21020634d8f4707de16242c284dd0a32215c3be95bd1df6020420b8cfa810316242c2869b1e8e137428c83ef10ae211cb4c8f3b038e21843e9877d2b7a3bec2e084ef1b361e540a88d571bc638ecb4f80808b83511c9e984170052013c6f18cfb0b82366a34dc3ef038e16242c2944b1b36138c28c885710c21df442387d32b7a39b477d944727a6105c0148de319f617061398313115d0fbe2e0845b0b820fbc6a8869b09aa5a6442488592d091a6e34d84431e2d1a6e22b84251e76176c7a3969b0a561734b4e8d9b007635aa347d6991092216477443ef8bb6071c22d845708860fbc34785db1ad600f401d8dc729be35fa347c6270c8e1fb432543ef8b0634e46588d450c4e191c32587670dee1c5c3858d270ff20fbc34787570176345a347c68f0d321a6c6a08d1d09aa0bf4b4c86b3105f213c45447f98ece32c42c185890b0a19743ab86070d961fe4241809f087e384c2b3856b1a82135464047f98b1616242c284390ace319a1f7c3ef2802175468880230422085c7098d071a3a350401e94248fdb53049c145c1838e3b642e08d2d1c7e112476086270c8e1ebe32587670c7b02ec345449b8b16161433e80e1093517060e385c10c7a191c325876701724e242c585870b0a4e0c8498c6e8e6b162c2c380930c4210ba31ec58b0b0e186c31386291d82388c049842f105e2094ade863d1d751cce2c585870b12161464a840918dd18f62c585850c7a10245cb463d8b1216145d445c18172080ca418d548a3f176c271803906263ba442b886110b21df43e988a52b7a16cc110851d1d763a3c129825b1bf908d62e28646838f08d42f68687038d0c7e32f958c85b31db4b3141c79bbe08d473086771d4a16ec2c585890b0a071c16c8c9d2ca631da16cc04b08420b649e381270ede074410186d3016a52f4361809b2b8d0b662c5858918f6594c65142b18ede598a0e3c5d70b7a08d42f88ddf1d4a39842f681c70cee170c2e0845d088e392472c93770136012cadb82b10ad251c2158c5890b0a327420b96a2838f19dc34396a72d0e09b439a8733037a071c0e487290b12161430c8885111a223c444930b10be1f4c3f688931dd2147c459821f043a0004184830f06021aa40ab863d0f5e1ec42d6861f0fc61fe4407831f079e08ec15882d8ad4f19dc025858508ba111c6ec8dc701364ddcadb80b50ada374c2b484cf19155a262c5858501c609e424d96890c315a1e2c5858501c65a1c75e4e619d4a17b42f885d71bc6398433e826d2d0a1864b52c85d11155a1677484dd099e138c7a38f3b28aa366a774c5890b0a1462752c5ed1d4a19dc33e8e609d4b3a942f685f10bae3ba4230845d1a0e4e3c6a2830f0626349c0d48d009dd3378c6a896851cc13a962f685f11d4a378c2308d069d4b17b42eb8ea51aa219dc1fb8ee9009e01146808cb5062609cc3e08da4a75f16242c288570a313ba66a886771dd24e3e9c78cb5005e09cc3e093ae9dd30c4c7748d00a71f105c6998c858bf656f43be8c849dd30c0409a81011a393a962f6968508c23982736c4cb09d65a6479d4ddf846a377c6a585ed08c23d326efc2350be2377c2f68f4d0b7a3a947364eb58ad2) (ReplayFast.packedGroup 6 0x4c9436384310ba906260ac81e508364c3c0e881c90b3615942b3853f28a202049cd8497038610dc0c481bd192510de0de8c4883872bcc0dec4092781062639781c30e520e740578189051a1eec45d87090c664c9cb26898682b307940e4841b0b3615942b3853f28a24e6c397858b03861ca40de8c4118c62b9c504839d092e062462f87bb1176056438441bd83ca106c98781cf0392166c2b3853f28a202049cd858b086e3844b248a1118fa162c0e181bd0e52311c5768a99185a0e741a489a2886f10dc0e381c903ca106c2cd8533261e074c0e781cd0102162c2c183ed0d1e50144b3869b0a7a12f428285c08d1f0b6404045c1a81a1d5a21bc41b0102162cb3184368a6714ac3478a0c8987125c504441b8b1607943b7841b0ee610de63d84971421106e04084138e7a1cecb2f43f18b8e172c2098732810307942c480810ede1dcc6518497144102060f2939b03921cbc2c581c3037a1ca42c4859b28a214fc2b38565010231644308c4318da282c5748a91092e0e7408b8c690f7a18cc6b3408183ca07242cd85650b12020450984972712320a040c1e5261e07440e4859b0ace02040e383f1141a4c94331865f0c861bbc3c78ec087e3512c4b143778b8228320f2c0810d42264435084370392071c2c4858503ca0fc41f68409081a102c4ba8c810d3613cc27c84c30a7e15ac2b6811119422be41bb84310866175420d86a32cca327a20dc5850b1225d408080270082108a1bbc5890b0a25d40de8889264a30ec3a58d5f29a20dda1f8c6a10831079635084370392071c2c185890b0a0fc4422841b12da25d464084bb0972357c23e8483086614cc29581d103ca546427e484587e21a8421b81c90102071c2c485850812102c4ba8c8109721754218884e8d4310dc0e481c70b1216141f58a1d0d422114204840d12ea320425d84b907f2009c6af8433019a4c92422c3eb0b1216144b68975190212ec25c83f909d6357c4498483086621124b6c4bd096625b439946a1810228742c485850d423cd250ec1c7010228924b1c4e31b2d1fe639e847c8b83132ca23804f09ba170429584e3099e362a256c04f288d10de2c58585038e02040e4858918ce25844b187f9143a10dc2568c5d144b13742718f412896365a256c4b307f21ee4207869b19ea3cd429a84ad09e2365a21bca1d0ff2162c2c2896312c2162463381c90102071c21b8c5d09660fe43dc8411081e1a6c67a8f35095a365ca258539014605b60b68026886f28743fc858b0b0a258c4b0858918ce072404081c70842133c208840f1e6a12fc25e852b0baa10dc013804f09ba170250ec7f90845283626f84dd099e3b342958ec892f7005473147f9839202040e387f91da6213c22c845b1e9a10a46a547f98b1616144b189610b12319c20b8045288e1ee625994392aba142c3a186cb03ae19342ea84370a791cce6af847d090610c40ef96730ba9130e0ec84790a7907262c585870b1216140e484c3192a31bc39986678a1614240ef874b0905130e26187f90b12161c64d87b90ccd1fe60e4897b0a1a14240e781270ff12806a6183ce92f7072439d930f039e25ec28549a3831254041e744c38392288ca418769261e073c26189a30a1a25ee36187f988121fe2261c0810b0e162463f8af7153e045c0988d968393161c2c4897b0392280464d8a23290631fc2618af7002e00840818a1d153e02d408b80af1a0128060e4897b0cce16242c387b98ee6325c24b8a1c8ccf4e6c2c48587189a1cbc394859b28a214fc50e8af7073a199c3da87bb101a22ec759870905aa18cc3438c968ccf070c0c441c992f6162c2c389a30812280462d81c918ea1aa460a41c98b0e162c0e3897b0cce268c2048a0118b6257c9cd8c450a0a0fc42c181c3037a072439494830ed24e14575859b261e14fc50681d30eae2a4c24b80af18e2542433087b90f6a2f943cf880d059203940aa83d2940325ec4d184090b16161c5008c7514471da48db4a018b16071c4bd8667134610242c3955b15d64e6c622839d140228340e884b512be14141f881c30e52125c057856118e20a343b9940d05924c54a308be49403162c20485872ab62bac9cd8c450b46167c6388c751c3628324d1c58b0b0e268c0e781d10a1e59243a5848318e5268e093930f0e761cf4287965d0ff1199e2e38667261e1cec4d184c1081e459a4d1c667261e1cf42ce84eb1346103c20c49a38b8e17142c585870b123194264840b004210fc23e46678b16161c2c481cf03a25014632840b0cce120a4c8c4df1da525ee2c2858712f6329424b8a2492f7162c2c3858518de162464a865f2cc2329a449c47d08fe1d14a93488982e652aa430c58b0b1231aa3f6c7690fd9213e78884431da51fe62c5858718e51fb62b38beb1f351e3e2238ed88ddf115c26a845b088613a47858d391afe5154783469b8dde1bcc2ea451f8cbe4c9224dc0a3087d0ff600a878e87df1d9c34440818102116433b85db038e0fbc223849b08ba147c6428ebb1dbe13ac1fe80450841147e2ed8c851de1126e1f7808108b21fb434d851f09351a6e26e899087df020422c83ef0fda1a6c22e849a8fdb16242c28ec90eff133c350c84f0a311a6e1f7851f838e147c347c4e3099e512c6c5451f810219dc2ed81c71dd2215c42e8859108e222c45296990c1e18642d782532896)))) (q (q (ReplayFast.packedGroup 6 0x4cb22dcc52b18a514c62fe8dc489a3015c268424b8496507a08fc11f08ce118491944d184c6574a201d3e50c290f9601586ee846718b4298843e83773454a2f843a823f06ec08f846108aa11a492190b72476512c27885d70b7e49141199241001f14042fd83e5099e1a4c3f9800f0016101c413877d104a220c442887d0c6a1aaa0ddc46108d2115408f92450bb2490c85b923b2472512c27884170b7e17c47d7912b04e653bc3e787cb1106221c30c863b2622133c1199240823f118492285d908d2115423084d108061eb42dc849d099600cc319923b2472029404f8417236a3ebc0a8811f03760c2c9dc922704fa475c343917d0572186a2dcc5b924811eb626884cb08c21eb42759245248203e43f9c6930bf6178428084af1092211c4438d208f5b11842349242880713442308469080616e62759242880716e420185cf0b9a16f426884cb00660fac23084550c6648ec920863101f246d42f081510fe644ac92281bb06164ee4913827d23ae4d8c343917d0c37037433c82a713c116e6201861b09a2132c230845508d2490c2758faf2476490420b863107d203e42f08693248a48e49c885010bf616e2201c46108aa11a456d80f909a2132c23084550f5a3ebc91d8417087e10f492292390a4611bc2fd85010806160a3d6c4d101f2132c019846108aa230454f923b087e0544291858310a24ee43d6879504a62e7a54fc461225523060a888c08807100c42444d188aa11a49e98a9f15a6005c0788021288e16f4268815115ce138c3f9c3130fe52b9e8968e13225113469e98a9f023f11848959241248a0544268811e95a72b4c573846108aa11a42688ae924862a5c91d4ae988c24902573c46108aa11a42e685bf288e005456984d115b7490c91d8e1324812b4e2309245153e05449e984612256047e2ec80331d7a09cc3e88b5b0f561e4c057807f0016047a54fc11108c2138c54f8fae880720942014a9fa7a6118420b912b248a48e42f285fb1be251243e787cb1106221c68d86b4952f14ac2634a9586020c3c18990b0952708f415f4a9186920b2c45043e184e60f82513c2a71c4d28965698add15ca2b6a426c5fd109928860ba8134943b0f0c1e08d0a94271644a744a0f8eb233e2506c55d276d282e31d8f88941313f470984f883771a4c07c8d5a81df0104b4640e981d206ec07749a3892657424c8c991154e122454a4991890e2a5a146c75d02ba153c14649878d9225d61b4833a8a531664a8385288a0b141420f496d8eea0f6a4b3c49525f9258e1d283de91d71984a6348e186b21b1436d48ddac02431a46cc45f08ba416246bc8d728b6454a46bc44908b6452a449c89308b6119c9664893a552118495048618c4e10fa427cded03d121162e785c30c951ef63de90352076110c81c47bd8f7a494c22492508f7b116caf6478f88b21c223c6c43b20c91dee22d846722bd1cce555835318ad1cbeaaf8bbe8c87173c2e186428e530854b20424ba65e4bea11cc6c5067104960928ed7047237cc69583c327ba115475f4239824a38f41e183c5078e1ca45a58b4904722d1ca9f82dd1cd508e611c8ea3078a0f1c5a483c3169635c41258e6b05ba2d1a125c74907861d041e283c70782381c76383ad0756136438c8577169d08e61e383c316960f045a687490e820e2c1c8871b16b1049671e83c3078e0f040928deb0e522d345a5838d168d049671e807b0e5e336412f80571d4637ac3948e210e6636ec017824b04720492399c3c303a6076c1e08e4f075a0eacae7964a8e5f543c71e8deb0e520f1c6dd824b1ae20c4c5a3424b87860f141e38b472a7e092a394c07b054e3882384c3f3262e116c22b90748d4303f4105c041026503de0fb81fb132501f603e8cf10d063c843508ddb0ea2079c39f858d03aa164c72d868b0cfa03dc13f8283057e4df49ae8a2881ef082c07b8f491e421a846ed938d0b7a35ec2238f0c84173c843418e5b0cfa1d4439f868b0d42376c03e8cf10086079cb0b827f1c160afc10595391c5e0a9c5aa420b8e7e1d4479086831cb619f43458d4701c2272a07bcf491e4211846a3407d8d42376c253802d0e1203dc34180031e421d4439f858f0b26396c345867d04f2038c50788dd11c201f4513878d0f2a1dec447842d1b821ca4786405d84160172377c0dd1bed1a8634185df0dde1a84790867d1cb51a863508ecf0006184c442888f0efa1f4c10f8ebd000200e46788d93082e3d1477988eb1e611a86350858f0b264e2c79084431e191a866a380ad09c61a8401a83132b3d1ca67238f488e1316442c9805700b23cda347c5012b7503de07c80f70d1d1bbe341826d1cb51a8634a86930d1f3a1477f8f308b83124cb3f45ad81f213642c1c693096114ce2f68dfa8473023429985a70b4a08e41484533843e14cc3e485ad0fb20a42299cde1043d12f601c8400886f1dd4342443182d2080c2b481b088371b0c28443f19eb20c047a94385a81a1a2a1bbc7690ace166a0b6c17102d9079601f969683931b0c3b886da838f1a6c2ea84310a75070e0b986f5070906361a7818c837b1b0c9d14189883256b421041599362125c59e4081838e07240f2808108364c3c0e8815903120ddca47418982b2079420d930f03a607440e781c90b36159404081c70b06062446c88d707e206f43a58d5f097a14320dec69b0eae) (ReplayFast.packedGroup 6 0x1a1c5df4a4380ca21ac97d8a4318031dc44704a438d0e146c5df804117d6461459294d504d20c1c0a98a4297d71a1c6008beb17d93006a7d86d897ff29d41a08a8c97d753ec36c94fb17fe09fc600939b0d0e54f420b94fb17fe09fc0038c0117d64e6c010868729ea12dc27c84f32d4258aa5f5d39b0d0e30a46108c2717d60d143b888e118653086343851518422fac5b64c218ee2238436d86c318420d146184c298d0e29d436c8bea98031b64592939b16da30045b88c1594c20d145bc4c01980223cc59782cd024530065b68997059a2f4e537834517a52ffe021851a963f0b3c58f4bed9722500c5df4b5589c6137c8674b359e26491258bc82320c929ee1cf8c3891f34b74aea48ad966a2cfa435c0070e13005c044451b80ca0222148c76b17fd08de26792548117300453d834f1851002626e90e2800f022c0048459115a002433e823701161774579806507da146c88185fd0c262214446930b103e116c7fe8291221a0a9c003844308ae0fd48ab9163099a079404d91610b9e384a28dc8ad0116177401e851b10421f4c4354009846e22b404585dd15e600248af803d11f217742dc83f5007e132c27084db21de4cdc96540098bba2bcc20b86790e1243fc2fe8613110a1f64985800922160a4453e47098bba00f410f87d1103e146a11bc2370116116438447c18c0e1b0c20a4709811622b411b867915e6177430c84df111a207c442930b046e0fb403282110086009c456808b0bba2bcc23383f5089a1c249b8905f000e0294153900e8e130fb403282110086009c0f28099233e470c1538006846f0fb403282110086009c456808b0bba2bcc11b91a90bfa1854442888d2616207c2dc809923960a9c003851a8b73177483680370a37137c1fa423787da0194108808b046e116c80481e50886468211bc8ad0cfa0fb403282110086009c045868715e6105c22d823703ca026433e85dd0bfa184c446881f110a4c2c2218457238a4afc153800707ea133427092bb28aa43a211bc5dd0bfa184c446881f110a4c2c8328709014a027c80982b9054e2c5c003828307ea410426584cd046e41c42dc9032811722b420b806507da022c8cd92a30bfa1f048e08215052241645aa851b22a12d5666894db27fd1f0645684170116466c2fe92a315e60a9c3e091512c0a3344513c885111e4c2c3e98007043d1f0620b808b23360a9c45692a30cfa1a1c57983ed0422010c3e0905901c230544f047c187da01941088043004e1a1ca528b1705061b645fd451b8086310c0134291842a01941f6803f0a35022e3e0841705220854045914d144e24e6223914a85232bcc45686790f8224e42ec85fd0c2622143ec930b0012105c045910880130a9c30f8df500120a42513c417229a01941f681e52691022e4568af30cf217643e089390bfa184c44287d9082e01941f682110086009c0458a2703ca026498c8b55088e30b45f64b55a52e35948de4a278cf217642fe8613110a1f645aa9053144e310c8de4b5581162d54621c0a520c92d5633c85d90bfa184c44287d916aa11848068c2d854e0a425aac61f08c2403249cc41700ca0fb48cb90fd0422111c8ca81e512711f0645686790bb22bcc5aa87c1043d2d561f68065082e2bcc4568b55007e19e42ec8687185a465c2fe892b0c26009c44280990fb246f4153931a985b0fb4032841715e622b45aa86790d0e30b449581e5088e4652616c6790d0e105c2fe8cd1110a4c2c0038447054e24ac5f6c03f00ca0fb40f28027013246ea5aac5d916aa4ffc10f900320a600a42fe8cd1110a4c2c0038447054e41445f6900c96ab19e42ec87cb110e184c2fe91971273118480148ad882e224c20b88ad2c0a2bcc03283ed007e30b40138b551502085434392a1255224e433d945f11be30ee245896496ab08543438c3b05760ae439e81d1261e2d5495092a90cf6310646f849512f92d562e985c32c4a2d5261dc5d3042a24e45aa8c3b08b23a5448b4c3b8996133426d92cf152e4b4249cc2150d0e4a848cc92a9237e19ec1538938985b026c5aa8af725412d565aa8b9f08864b025aad2cd089a4ad257bcb9f255122b61f68af70422010c60a83ed00ca08440218027082e30b45aa88ad0d0e0b1c14186d916ad30b6052809920c93056a0e80bb057d2d561f680650422010c0138687082e272c05d88930132529404d809516aa4c941648e9517322e3c24794ca9127224c83b8be591262f948354b9f88b22e7a5f5cb2b11e654f49cd935b18ad2f96449845920ad2bde20b914f22ba11648b24af3882e2bcc5f2910115ee11645f54bed842a02940134441882a1714220420b8206082a5f5cbeb04c209b48814beba2ca09548d54be584a64dca5cfc44725352bce1298e8315e52d263b68b3da78e1a2a597cbed17ee14545374af9ab7e15fa56dc62915b52bce20b8af72202094c032845b15e609b412a9441200d2bce20b8af704a60194a208af295ef2bdc87e8261229d2bde136825523312bce880845b1fda09847fd4aed89162cba575cae921f2098489c47af8f5e1a1a574c26d23052b9e39d874b0d1500361b6800d05252b6e9a7829d013a0afa21ac43526492b4e13480f58bd603d254fc1b723ad230632f95d890fb1d94b28871a8fe7137c90147ad8d861432377c49728f90016a1a80048c6b02ec342461b8d9e)) (q (ReplayFast.packedGroup 6 0x33be1a9965a941f034c33587288c87085410989170572563c0e880bf0e7a193c9b793690ba6170cb1286430b4233bc2b8892b11fe232c05d8937015e07bc24b8a0e99df00642e19447122e084c9b4821526de563c2e996250c86576c8328c9b8b86173c32346438e7a170c00c9367288e51a43a295e70aea190c96d8921124e02ec2138c9a99d34514180922e99b3155ca3d4ca18422084c633417382e63282649c253192533461018573035d33062fe85df04b6185265dc5eb0bba447a658c03b196132d626e90a899633bbc1fa4ca7994e58a490884432409329e90792170896480a652c3012b3d328e26f84cf2549304e1cb8c1282fb411c943817d21a5328610b82150dea0e2264fc1f30aae12540578da8993b14f429b86eb0b01326e80f920108ce484a64bcdaf079932563b08eb89927093c7c84c8583fa126485a4c838eda1b4a63fc7450e3931de362833a98eb1d0c38e4a87950e4a0c93b844b252530a62438c2898e7177477685fb289d31c62bb84fa98df0d445b6447390822024244842708e6524a636c2d11a1908de26f823698d35a4c2574c6786ba0a12340c76105961a02632c39d2a8a5404aac4c638ee250b212ac26b04aa3e2a0c3c1f102ba061a624c6c50f812a063628336906b004441a842e94fb2a0453e4c478ee20f6a61ac7430e3530ce13b916a985315040b043ed835213e21f5c3eb07da1062613c6612ca91e9e0fa80790f4d2c760e88b1c981f07f47c44c0b8402559a5f5d12d05f244da58fd1d90602447258ec2a126512bde057897895e7075c0e781b095df197c23e448581a61212575c35907b5282e2498a0a95d34bec9b44adda6a2544a167cab9059e2662540c39d144929f65128add181529d686d83132291290e187831105fa41ea51ec7110e161d5a514cc350b01287eb3684c693571c3451f496383e615149cf49398722562a488c5410aae15445774909a95215fa3e0c76f0db509de574827715d5001e48480070eda18f2003c2c7121226ac003806526d21f0464c46238c4618943ab4909800e2bcc58848c992222324164890881ab025c06a48e1857e0aec0e8896315b519b62f58a80800f539c50f94ff24fe24e4a738a1f29fe019404480172812001c741860b274a4becaef841727361dac4708a29264619b2514c76b064642441ed466da9ea19b4a9e86cf01761d5a49cd4e7143e53fc97d89390ed623845b64a1f9356539c330868b0eda2c44a7388eb0cc21a2c3b68b91059e27324d5c649000d24e649c8c0f163e27d249cc93913d20b4c58e493985a20b544d5486ba7aa175431493288f1b189c504470995ae28f408e8a748cdb1c2c27e46138d8a16c63b286da899b3264324424b8902092a186c1bb0901001e3c68a4317d6105c266830d0cfa1c2412980870502184c50f8007112600842d8461385024da499e430d8d0e1334521830d0f1a0194020808905024da423ac475139516c605a84db834e380a25ec9cb25aa2ee2186c30d04a61334343927f13964e6c336430d94861a1c1868281161d0c36266878d082e2fac2f1800700420c342dc84bd22a2110c8ab44bd88b224e2186c0210b7241946c184db097a1164223845d232a437494c85fd007206ac2d8830d24e112f625e84431502138487444bda33612f487244db89b62bda2dcd3692b66311a26dc4591502138487944cd8f1a0a945218c29082e2fac2f1870904a6021c140800709b613342dc8613254221ac87646138c26465c86f84bd8bfa12f2309c03d1502087c3e588870c2613842fe908e8b73421487f914d22ba138401d85fd1ba20fd2266c021082e01941f680ef0bc613348a6915f14fa360c0d3846322b513362668885111e4c2c3e9821f000200f48cb8df525411336266919727ee4a82266ca81099a30cc9fb91a289b7178c8c28b25143e2a0401e84cb09b6133410f94b10b711c26032870900ca28a40448015000e290c3058d5d06564cec343841724fe4e6c1ac930d08124194a5980d9087528a60329440943f178c8c28b2529aa21ae2708a808f1b2fac3c69185082e2c9401e8a431892001c010801715e630a42f1806507da2a0410f84cb099a138426d87d129aa207c07785b90cfa30ca3c6ca431892001c00b80650112290c343878d1eea0d74555478d94861e341ae8c208f1b1a1c6318a431892001c50f878d1452050c28b8a05184e27623c6ca430d0e318c50f886b06c6290c62480070812008420b87ad188612fc6c1878c98c7290c3438c6306ba3d9a631c68709fe28149cd953c90d7290c343886b06ae0d6c502486b948631244354c5b8c363136086932e98930a04a734a438d0e290c36c8a0518922fac142823d0db2290c53b8c4d082e3654b154c4d98922fac142823d010e1b645218c29082e01941f680270176382453b962a9893290c343927e90d701944354c4790460aea622c4592269310e3b7945097ff1b0c5d5408b81162ffc1a48345181d30e628b8c9c98674b3c22c92c498630c1c27080f4985b12dc3d64c298426009400347ad82861eb2613c6c32ac910d606684348bc758142f1939894871b645214be5984e12544fa45b9964a16e433c8be52592515496245b9a58e4b34965943b034e16e2592cc290cfa535a521ca43164a3082614d2a10cf64aa2592cb2516da273453082cd068a2d5c5b88b789843) (q (ReplayFast.packedGroup 6 0x591a1f5c3eb10d533e61f5953681df0fac07741e587d607920e3c3eb038d1a6e1f5869a8f730fac3dc416d87d605b21c2c3eb070933961f5964299930facb344ca587d653ca651c3eb2cc932161f594ac97c30facabf407187d601c2575c3eb1abd2b961f593d495070fac85c4a7d87d65462513c3eb284d283e1f5940c92770fac9d348ed87d64e120a2c3eb028919361f5864c804f0fac01345d587d617523fac82303764a743fa48e98606443a1a8c69519490d2e10b821104260c4ca5b4343868623b41a8893a86870d2c1a188e892ff01ec6ee82651b6525f63618dd686e71d641b942df83f60b7a4b9c4dd194524e63ae89388d03195c3404965879229f2146c39d0519257e37593ce92b3177c5414955858a599a4a9c0731bfd25463b88aea929f198454945b38bbe16ca07bc1ff01ed25360fd965892971afc64c46639c82033a21ac6630869251e0408d84928b0204728494181023b1249ec08119c9245e0408f249227020478f490f810239ea486c0811c59242e0408dcc91a3020469e472981023caa393c0811e011ade0408f1a8c870204772442787d60a94067941c87bb07f46d44373859a4dfa0c6c1f703190c6e2ae961a85a70e34572415b9f32203a09cc1390636530418d815b0b9e008c21e909305a6033c10982151242249c21391b923120a9c8f9413982b60c6c9d9813884ab033c12a82c9059a256a12acbe1019d04e616988d107ba033c1df821704260854465892b123e031432b82cd03f61d84a4491ad22da38e4405837106e61e1c18c887f0272095448d4389a46e047c816431783f61e643cf87e31022231439382df85920f4a169c15b06364ecc10b82150636503c48e82d3123d0b763af8c8485571b0c64c415b82b623fa154c025003204b20adc8cb05524ed416e83dd02b6246c09d88e482b7247c0ad82dd019e0b2415581ef018a0efc10b802304260064059891b015e40ac8008d27062e0b7a16ec91f055607bc10b82130c360e2432182dd0b122492321c925027a23921eec31b042e0854a07891c87130c6c10b8215281e056c48e42dd819e0b2406283bf042e084c3c3880b079a0cfc540893085570aac16e838f123d0b7610b82150636503c155897312990aae9da82a98e52085c10a831b281e033c10988df123a23fc494815b03e60e24468916d06e60aac15482dd12361adc48f83dd0c86241a16ec2dd12310e2610b82150636503c1c446b78b0a033c1df821704261d8ca4088131016072c35b887e91bf232c067821104260b24720891f116b319c49847298636033c0118019116a1dac1ed88cb0166237c3948e4091bf23fc10a80af201522d610b82150636503c108891f12e646cc88380250032246417f812d12150b7e16f83cc86370c6c10b821511be24dc48688b5073a0e040b388fe921b246446880cf042e0844109821525ca0c0488382a721f5242e0678213042a427484b82a72119237e18d891e91ab085c109835b150123460678217042608548d991d1054e45e2466c0811d5d22d667c891e8d6f1adc98047bf892a1a5e3df859885c31a5c66482e08c9f085c109864e86370c6c45a831b042e084496f48b587b61dc45b6431b86361ca61ae893087bb085c1098357066e0cd439d81cf07b90c6e00f8019120e022418d464f86b22a02321c01f0422084c00c911322da022412c8fa08713246448e839311fd0c6e108821301cd033e48b8643019e2354489848f119a237a067c8cb019e245c10b8213042a563c15c874b0e8a076445a83890636243c486864f12150c6e48b831b2b1e1d2c45a821504260ae40e887291286559c4a54729922e033c18d82172b1e1d1410a8213057207641c482110e52253449e82dd22fa44ac92285df0bfa289c30a4729842e563c3a2821504260ae40ec838903a2559c5b6821712aa193e16e80bb23ad0c6e32181fd0b0a245c5078213042a1ca44a082d5128e5204468958f05721d2c32780bf116a0c6c4a24947922e1ca44a082d5042e08548eb836d235d2506466892a8e53245c3218729042e084c10a958f26de0ae43a2934512a5244e5078213042a4dbc4b2472983fa283c10b82d50e5251eca4088d1129e05cc4af85450a86240ca6c896891a3204c42087a105aa4e8467688cf80e60ffc210472987161ca448e46438c86245c5078961019e244c466897d0caa162c10b8213042a563c15c88db11aa1d2c3a280bf03b2074445a8389128e254418d89592ace25fa18dc3bd042e084c10a82d50ec207ec8eb91af22e20dc418cc37306320c6c9eb48cd842608549b740cf922e084c10a936f019d0b4e1c6891884ab1adc19e40cf922e283c68580cf11aa237c2478964819f085c48b958f0e8a085410982b903b20e243a588b504a6084400c80cf017a250416988d1119e233416e82552255250610b88df12a6252447d8d011281342e48b82530c8608441098215003225f446d82d311aa033c05e4d07818e55da680c2dd00f23eba46ac643122e283c68088d511b534063218917141e1264248896099f73b8ca3d88d5891a235267cc391123925ce47f838f12391ca610b821507020e0c0ec87450e5125ae46a895d815e240a44cd57b06d1042e1c585cf004610f42e980250b860064a2384c7021606a4a0d896b12ba25cc32a889899eb579c2b4873928d133c6244849711a9) (ReplayFast.packedGroup 6 0x15162e2858f0b26391c2a284388b8b17fc2e2858d0b221d343248c99261919162c6859302a2264230ec5ed0c8d17fe3a8873f0d15016602b805903b9173e0098d888b973b2c77f8e6e8b8b171422e84511e05171678c84451e5915162e2858f0b263ce49c5843b0a8a006c78a93a50b9611a469a8d430bc2003c34145cb8a7e354c056811109ed15162a28edb08d234ba2a2c46308ca354a1d4c4c70dce1c721d1c5551a190b0e2a085c08553358c4bf4263a2620c4cae04255802a4ec2076c75d0ac2033e057818c817b15547f5408395321454635400d8d2a1784382861f0d66228c3ec87ef001902062f894de80bb13bc7b640239a3a050c285401f9232033c15480830046017432f801f00321a2404480ed017a24540408139042e009410885c30b9e0064131825904aa443c1b4830320f204b41d4864a81db020c33140cf8552020c02e821704261cec3ba80cf2c5e03b2154c02305520172067c0cf054a0b0a041c05d00460aa40414255819e085c10882130746095415390f9060245da216c4692411020e216802300ba379c0418362885b008c02e82170426186c9c4877311f90d8624a88c886870c4c85742c58eb218ec3774255842e084410a91b1060244120bbd6630e72381202ec8cb00ba24c208dd1d70602446a089cfef06024052076c36125ee0e8a040c2170422084c089405d80ba095406780c5003e08441098019023601cc0448285067e020407688fb11ea1d84abb40ed81020844109801f0032017412a811b01120a1419f88d500e6033c06281390716085c0fa80ed0f3a1e7c3d88811079a250c09d8157022237c2040c2110426007c00c802300ba095408d8089050a0cfc46a8073019e031409c838b077e020416281f5092e25244ad813b079a203c40987b10f42072c9e3815701ca59840bb811912ee2414abd896e858b125c47d411b817a04e410b80250422006408d910f060641e409681a503523fbc88e84691936448208dc3010626426409681a5202a037c8eb40bd842e084408d405d803e006465080890c9e04e40678211042610b4162834307460f5405e812700b910b665089068747085c108834ba2220c048e742a98cbe04820f9c63b114103263b7958480bb310424b849311b5008e02e88cb004603240f9411b9ef60c047ce4113a2d20c0487a40c989164e6c4ab40239196032402e8c3b0226232c02e85c30046173c00c843d25b607cca418bf5108a511c83241139196033c164811b0226017401280192bb6122c4b588f7025a04547ef411b9196046c02e41f3891612544b041139196044c02e411b8916240a089c48b127d0326678805d82720e2c067805d0cae032446582cd018a046c089963f294211a467d411b83fa0314166875f108620ec3d1886d112e03ac2cc846928f9044e465805d02262484a3c80c9019e1d7c08d889f28fa114422a8d30823707f406780c5059a04e43d080eb023625a44ab83a912b9046e0fe80c5059a1e84075875f10ea166422994788227232c06481fd00ba033c16686570c31042e166865703fa1862064c10b0236232c49089370192247a085c9290236033c02e88cb059a044c33780230272170c2e7877711fe191421e92db26ce33d4085411b822604e408d83a911fd046e49088cb019e031402e82cd0cae04e41c5891f0ec258fca5083d11026210422a94788227232c089805d019e3cf449b411380ba044c08d81ef019e031416680af01d61e6c3da891f123224744948a0d040a167c491411b819e031409c838b023505ce84c830120f1044e067805d0226232c0628139071624dc1d2891f023702bca50411380ba033c79e88ca80bb232c2e583a30552017449488ff022604e41c580cf0a8a247c164947a80bb0aa449483a31196172c47f805d022724740b9892680bb07f42c280cf018a04e41c583bf02ba151448e8921118e0e9432c893712323a6c3ad8f430dc220fc43681f312c6187443f86a70d4a0d2c216811b022617fc02e45cb91be232c1d1891902720dac1d58019004a007c47f85cb120e04b44728089022a01e47b545cb8422084c45a43a382721d8c1d489370ec60aa4465892902720e8c48e89210dc61d6c2c280cf077e085c10882130cb21e2c3f388810b96249430d891b1262255463389068b97174c2e185cf0b961af4aa8864f12351e2e3ad81fd10ea51aa3b1c8df0552232c48f89291242033c09c838b0ec63c9ca40881310821e2ca3d48c98aaa51ea154c2a912550b0e59e88c90586234a154c93905512cf606782a5058a2322154c2a916da1dcc59e42a9842e08441548df0973b0c245b64939973a232c490891f0192520c49b40c9819e0b2409c838b0eba3c9c1e88813101a210444a80c929ca249c22a845302e624e448e4b9d82720ea43bb893712324d9c354892289eb2e74b138a5d0a262ea2036c4bb025213d2034c06d00d134f63af948a9a7302bc9bd4d338aaa1702696cca5035d18c60528631053d1c7eaeb843f0c5a1c7a695c3032249349e06880268a53594443b41f382ba07cc2944d21893207f4a2b4d1d8a12384436382ee9a3717a418482711a2f3d7c688d5990439342e2f686270c96530432344738a9619542394d018eb218ecaa14a0b8aca16840e780d88c3315545054617809e040c27781328b4b18642d2861690d700b499546038c06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3a38011011a000a008c1d50006004439f874d0d061b4c21581dd04fa22c49de8365064600b2008c1d50006004402c94fb199d01662c78591116a00447198e870006086c68184e302a2016427c8a568023000c00880510006086c12f80571a0622d439f858d0b221d3405686830da6368443584f90f2a127441083e30b95004602c80ad00b2000c0ea801129f6000c10d88b50a8a01f42c685910b1e334c743824280b301440014011845e079c3a882bf00060144008854500fa06ac0ea8003043622d439f85910e9a163c02c8cb703c6347a02cc1d5000601641078f1d29f6338c2278cda841f0754001821b116a1cfc2c8874d0b1e386466581e39d0e0a0c27c86830da60984599405983aa000c10d8d03116a0a9c5a784f9093a3bfc2e5805908ce0a0ca4c8658815b000c10d8d03116a136427485ca80b316442c78cd31d0e33aa016c0030436340c45a8cd30cb2347c1f28e328007083c05681e307d2015402c8cc30ba2356401681510d06000c2ed826727cd0fa60f180ad041e0fa402cc20f03c61a3c01786831a06000c2ed827300b2054403f8795111e129c478864487d3370c66185d11ab24e942fa86830bb6099c20183e883c7004445a811103c636c49aa844083c7083c05680110a8a01f4a5384f10996078c66d85250bd200f4a1541e3841e02b439f858d0b221d3434186d304e60774a5c88ac815b078c00888b5015a3a042ff864f26aa1e2a056c20f0afa02b42c986628d1f0c4c65e46638a8a01f439f858d0b221d3434186d30d1e368466d831309e232f2253c4a71b0d164e1ff8804815b15f4008854500fa1df440c8593294e02b426581788b2715f41898d02815b004445a854500fa0444a5384f11cde4d540568d2e8afb078c008854500fa1f846ea8501099e164c6df857d104e1e0425780f91ab2188627894a68afb083c66181e30afa37522c9c20f1986078c6ea8f0910321df42bec68f0d0514963fb8cc10d0511060568d08841f11041078d0303c6004445a854500fa06a402094a7025a518c26584f101e236c47408e6f0d2617a443d444183c6004445a854500fa16442c785930a4a06a402094a7025a518c46f84f1004239bc35e84411cf2110c73e45259a06083e39f874d0da61d4410794c70a4a129a107c7510e7e083c34585258b1a52fa107c89d041e079c3a882bf0ea21cfc2c685910d1602ac72944a78626373a107c01103aa1d540f3820e87d31e6c661805910d5004625388b51cd200446dc83131ade04042a2807d015a0fa469444a7802222d42a2807d061e0c446d88d59020202b468483e9834e4d5a104c03707e9078e2a2807d093a4d0c2ff408da9f60752008c4a70622023469481e31c3e083400841e3809207543a881e7260e4ef42de827d057e3582008c58f0b22086c0f18e87094e0c440468d291d6203e434983e90d06176c00185250f8e082466b802d00b200440498cf71d5908262c7859103aa086c0f18e87094e0c4475884d90d260fa43418283277251fc75385bb18e63da4755408d8b1e16440ea821b03c63a1c25383111d6203e434983e90d06176c00180330412387c106808d0a4a1f143c1805919ae0a0c9dc8e831d4e119c75b45258b1e164c30f86210cc63ada104c4a7062208240288ea68413129c1888f1d089e3ab20f1c8b51cd20c446b441d583c60754746830f062223d20eac1e30b1e22d473385930d0615f4104882b1b6a08b469181d51c3a14947508e431d2e01442278e908a4b078c2ed80030b1e164445a8e671d0e3a7434983e90a4a22142338e912772094c30a41d58e7e07541bc937d075920ae10481e30b1e151403e858d06263c8c6b6420983c61a0c2ed80030b1e164445a8e671d0e3a7434983e90a8a01f42c986f70e2e3a8446a8e9109aa20ac6da8209062602b4691938b0d563a5c67e88a29057078c46a8e910a8a01f438b8ea10afa08b441548d583c615f446a831300a236d246ac54500fa512c6b6457d83c622d4733854500fa15f438b88d51b6a17cc18983fb1ada234e08081a911a523562a2807d0e2e3a842de85f11d22163c2c9843911ed20ae2338d228afb16f42a2807d0afa17bc2f888d50356078c2c78593087220aa46ac58f0a8a01f42c6857e8afb078c2a2807d0b1a163c6da83131ada06a42be88d509e217ca47bc44d1d2d23d62538db4916b0c0c45a48e59eea04644ec48b5916a340a46fc0132a5922d618088b491ab151403e858d0b1e50da45ac73f0e9a1b4c10d86830ea216342c88dad1b9e1a2c33e953c8daf262c1a0898c83c7078c18584a683c723542a2807d06120c146dc81a903c617449a18dd5116a0cfc39f85910e9a1b5c28088db1986055455148db8082518a45ac2f911692356184830b1ab1232e3ec8cb883c70cfc3a6873f0dae0cfc3a681e3045e0cec46548d389e204d2465c33f0e7e075477a48c78dee1aaa45ac3091b611e9628088450f4a56ba440c04102590b861b682e0800b00ec00248458a024d82421c0352b3d1fbe5b38b690a862dba2ffc58f0b2217fc743864f1b191f9e2f483012bfd1f8634986951baa3bfc6d847a386063be23cec02109911e6e11787e104ce330a3c5c0ad1a851d8e01c96028d7b3a042808e748d670b2caf946639c863ab232cc3031d15193e1898dd48bff22746ac83011ad117162e685bf0c8d) (ReplayFast.packedGroup 6 0x28ae3438e83145601143ca808900c630cc5884a2b8d0e3a0c12a8a2b298e197cad98795198528ae12a8cbd0cbe1984ad98a2b089d32f634382552caa1a2c3b6841900ca02240208cbd1a4a1e342048da099871ef422788d704d22c4265ec98b0f791d8e2fe8762950b22b4aab961093e7220407f820e8d072a148f3444f93e61a0c907844f204132de01f8d890111262e4c58b1099674c34a1c94b28013138c0044cb1a22a0c4c84f48a7914e5622642c30f05fa44b2614c463242d0cd619c9595028908961128213066914ee29e853b09d616024c1c445256641a4227929e888b11144c14c13982640a4a3690209827304c90184672435304e230845b24112a2689a866d24a52a168f28449202d29feaca8c8494cb2a2453f8a8b14ca30a45424a9d869e2a72608cad51826117c81a4a5b94b631522adcc111606156c5784ca5889a4982650c1090159323e8f0845b202d304e56a9256982315742b08c8e980f07c4500c75d1401062ea80818a94f7304c60342d385a629ea59cd5dd050d2a3e326850c92132a3c48484fc944f1d9c6b349439286504c2c94983967230444c14a138c821d9c51388ed14251e2e3b3878a99371ff41c24c73850a543c1444a1f8ece08bc03d8213143d24ee49d81d49877424c5d84bc796de30ec5af4b8397062f1a528ca5114a52f4e5e9948d172531be4a58a0c917b22f41754c6b994632620dfc1bf16d1319e2aa8b92989b531c1da4397872e2dea0e3c40b038d0d361a68b6c98830e3c6594c3b873a2aca5fac55514c52946531839114a12f4e1cd839915912cce5998bd3228e09bc7e54bd384e209ec7c04b33a49a44cc1398fb484af095c89990fb04ca451a12bcb3304e2095c8c84b3d802610520f3c07b03cd2ce694f8c1120a92cce8c0825b2499248e207841112452cc60eb80a702892b6e1e28145004e02b4084833c893705b424d48d791ae2b6c7fa444588be111422b9050951f13f427c81970a5e15fa046c08d1efd262e6378b6d069a2a3a0a1c143131524c6365893087db15fc1f6857895c72cc4ab98b3895b7235c7fb4ad595aa499c22d903c954b58647f74aa3a22a0c048e94a9b888e418a54cc1ab28dd2a5620880268c5f18bc0ea4a7d8aae343250fc245143d28f6189909c943f18fc32088ed12c128363b38641070926ae117807b04a226ac3c149f38d06116c221901e93d300ec83c432d865a0d8a4f3d015023e47724ecc15302aa3daa453c309114d25fe4bf937c844b1b3419c40a1814208924d6c29706f21b3419e49a184023b824c7cbd316d9262e25b850a930f313499c49838886418236ac6c30999182630486d50d8a09424c0c56b026d25fe3b586488297067c0a54977935a0d144c149198036246206ac193012e2a9406a4975a84609424b7c96f083d0a6e14d829d002a16f4983470995ae1c2454d496fa93a507a4b5c357051525a60f383e8927f1c5c49f49638c7e1d9c320870d12c31b340ea495da5f610824add123060641f24abc1df12e923de1138229002623da4aacd8326ad25260038418804706dc011494389d2164a49fc1d103b23c12378c6250de2175249dca130d96175249cc9e913120d244f349378b9a0a82498c40f0c1924ae0fc898c8b1b0f1c2c6939292531464b5285a48cd31a6c334492780923462083c10727d524960d5931c8d9b1b3436485d492471a6c490c16d0a75052e6ca80b70296025a48fc62d03a92476010934e92372b6c15d49198042052a48ac301205d0fc607080e307e1241e24989f2920b1c3438981d492074fd415f48f182aa23c247fc64b0dce175247dc8fb208d23f60518d2491f7038406e8fc491ef16ec12748f58ece18d2478c1531ee123a6af88fb491ab08bc03d80ad028a0fa245ac27f26e522c60288422836307640e881b0802313840a88b1b196220840058010914f0c2c842489d8d8a326243dc5950a31213e274831301e920ae18990bc904f040415348058bda192a3fbc26d04d63f2a0f1cca303c51f8602580b68f8f261c1b3479b864657721c3d19d070d1e563b6878ba9a61a2a3c1c1e704a11e0604b80b68eaf04040134755862623a23a8c05f266504663a88119131204744c04119822e04644ce4751931e27b408a89a08e9b23b438c474782da14e239fc69b0a691a2605d82bf0d123e5236ec5e92ac51a263b986888d7b193428546a18626434a153c2a705dd05ae0b7816b004d1a3e45288870b491a36929815321bd1a0e80d920308924802331d38115c6484c22192088cb32a54695907e8c9f0a540b794cf265119162f683ea8c470de49b54603884e0b02035c06b00ce02b22ffc27301e917d62768e888ba3176c98245cb89d2229c9dd8e248b2757dc26984e521c116460f8834f2b0d163e189962c83bb02b465281dc80d3179410e4003800601a22c6c0030c0515f6001966e81ab000c06a45458006188a292c003143d129e0018a3c8883000c427442b80061a82201c0031bc9025e001809687d3000c89343e5800659f21f1c0030db90a9e00194e28487000caa341078006041a10dc00314f9083e001951683d3000ca1041e780064fca0f1c00312750776001868c81fb000c07e41d580061d5a056c00303d1023619f8df904ea57ea03ec09b1a16349202cc5db0d62399430a400f8bb6003a016c02f04b2344a008c79510d5)) (q (ReplayFast.packedGroup 6 0x52d25a1c77326b12cfe5a1922695c74b8459f8ae29873137c27190be986719dc2d249238d9a0cea35ad4e708411abe49193fa8b531ad42d486ae982f19fc9908cec982307dcafa4c07a4d23eec1399134970f0c3c9254b43860244d2415c82b22652cfe184911295e31dd46444ae9820a0bc2571d2e123bd2b56abe81b70385291e6088ad524a5241e24b890693d72bac23e498388d2411a004c4df001123661ce8c068d431a848a0478fa62e1e3c46c92a708c24152222c4451306291c4f544c38912130a553d1410ec6462a552c30120592a869c38ffc86370c6c5784a97860248ca521cfe50892434232cca430cb129265d38b87073a2af2107d503041d291e232961c948b068c0cb80ac86ef13f41bb84f8941319dc85649f5833e064c056424b8496539a4c5ca5f175614545dc4977885a2db24a4c31120f104160828ca09287141c20c4007996e001a48fd20301ea446a07ec0fd0265224e109832903b9164e4a184e70b251f1e1b4835f0ede1e3636286d28ef72da428b8a4c8c572a847224533a90a297a28dc62b0871133670985cd152d12361cd91de88ef13e427e8a090a563cca21dd5a5055110b652491110626426a1bbc52f09910d1e9e1867e84ef05cc5b642018402406c21692048403080423184652051080691084672049020e889866d23dd001e10087c7000e2e5412a8045154d001e13b80072436080420b921924164084022808308d2485c007921509d632f4a2342778402020c3e382c684032524100420fa29a1dec7fc42019826001c741911b0402479c9019219083209c40328c310112010485242019826001c741911b0106189c12a820f087a080490190a509c205e440d88870c4e10f49cd92190832102413b835919824bec8b842778f1a3682107c949041e08ce4c5833f0db1083e00391e718260da41af86c50f8e1332003c0830f8e083c00393b9008a08cc12a808900c609dc2dc815928a62c22119c007008a105c9dc820f01061f1c12a808900c630cc0ac9453046630e4299837710c10b1e313861c8467001c9dc820f082e011404480631866017c03087c71316291ca698c77090629141a3849112ed001e3e382330876001caa682c68877083c3e38c8f18263394741843b04e20564a2986d9131510ee7f7845b22290f9624a8c8a8467020c3e382551a4a304c449867d08e9083e28d820f273608cc02284170f8e02244fa84bc8467146c107835927361f1c9b98159097a2ba4ac98419000e2a9422d848c841f146c1af86c5078a020c12a820f024e1dbc2cd81d1168608cc1f284770875083e1af851b0f8e12f4571820f123d27d602f89f495c7001caa68b08923f304c36284cc841f105c02293c7041d146e1b4939b06ca1f1c25e8201123e146c96c8da0923f105c7088cf68a371f1c041939b04aa1e346098cf7000e3842100c0410a360802315c62b123d083ea3b848284032e541e0804111020224100805f041e120c39e942c93eb4f1c24145438a861aaa4f5d05308a64a5a4d9c9b3092e12244f549b393ea122c60b415982b2125424989b294930c2c1849078947b0bf4187912a908b33042ef8d0e8f7333e488f47518ed21922399ca3d22251a0e88c830123a9121e08095ee8107121c9b98083008a1f1c5ca8255154d121e9b9894901071f1c22780450112018c041939b19fa33ec9cd83690d0630cc4e68a490e66125c0a990a4810726443e3844f082e011404480630ea2018400f85ed0106338c243944724324084905911b241e45c42298cc1242e2214275877d108a4852041c5ed003e020ca238e110a161ee41b284eb18662b8c59f4d018626429267ecb9527a2556c4404cfba78e1dbc36c963307ca0d7a670cce1138533e618990aa8eab15dc27941738eaa05ca21dc76f0b364f1c241843d087616f42b28188932333e467d8991205133ee2308447203d33e6810920f08aa486a4c8c4492425121e4c8933d29ba121ca664cf78246125ca9e4487890e581a25ed33d0979020e456953d0106584263cd021241e114c90b40838106122463c4cf58e5a53224b0c3c512c105ee943906902f643aa672d207204e116c90c4ae995d255325a1d5b304660752523c06100c631dc6198a468e671ccc5a14c39a3da405c8f391eb23c63d3c8884aa7817633941634aa198722a845534c398a2630e2678c4e7214933ae52f8bab0a262e8a671c6c304aa3142670cba109322e8a42acd150386215266dc4830e8b1d2c3a286a315d52ca601c8ce096474c340a194b2897312e439f4a45948a2c8c1a48b2899a7137c26e9204996b138c65a448d99a6481a041c48d0105335e575848299a745bc12d91148b97172c88742358b7608d25cac01727f127ce2ee8ef707e9083e4f98191041d123e5d089c3091e2e52667d1e9202e11948f04645803e1912006c2fd00190fae00f83ea841b07dc10645cb8076172a665c54b1a0101b62b6806c862f0b2418b47a3ab1e33e2274c4e90f45193e065864e997b14ac27585bd087e00842df84c69523021c042801f004d2a16320863f003e17520f3c22f03cd20d61f38834841b195c548415f841a057a515c2d52c7d1f1e12a8b7f15ce1a1c7418255003e28ac65e8417008a17b40448c5100c2542c0318b49150a1dcc9cd87c7070932f612a8cbd298e197cad98cc38176113a65ecb4906d2) (q (ReplayFast.packedGroup 6 0x20a09bc6590ace314c350941b195d01c6029882b0cb20c942e28649040e01c409b8165123a0bc20b2c3c506fe0b9c056809d15220a1a09bc6590b8a1924674859302de0bc45be8109026e05920b7d63b1c2e0c6c2a3816480e30c9c19283c50af61c442538d2f00e233a470b82f115d200840848c9d08f610f2029c649255a20ac32c8327064a0f142e28649040e014c3148071094e13f2038c3c500e2339c5744071856a20f2029c659017217143248053090e0bc2029c82b0cb20c9c00f93e105ce07640b78a9100a6009c038841106ed07762a88c1b1839029632480a5150606640238d950266167c2e28d1929da3b54a9295cf003e07742f68c7b097a28f45b641dd96da029454180470b8a192468c95252b9e4ecca768ed525be06640238d95026602dc04a90930b9e007c1b181dd09921d52541c64915064ecc6c6c00706d2323a541c0a51506573c6c5c65916d92a0e6ca95cf0b8a192417782f129da54e468c80871a8518c63188493092a272a318c9c9092e2ee2052c6491b16393c9d980a50c6115d61b48ae3011a2c1a052c0a50aea362c5b6864918ea4bbc9d98e4f25be0d8c19e823d1f2a1f5e972830f05fa443a052c57525d619249d98d8b1c9e171476a94ed0fae0294318d27f06d22b8c5b640a58b8a4be40808ed50c9231fc72780a5002a01046c640a5814a36445b640a58c62029454185b89b271e6c1434d91a64a12f445e840b1f2a2dcc3d145758aea19226c6cd432a65362e32481b50aeb15d42bb94b2865f0cbc1424d89884e2b965729328905720ac5c3c309060a0c2c83f482b90562bde187831120f92bb657684951399102e205830506124502575c41908460194a03460d8aae2bda205cb872269091636685d515d60914205860c9b0b12f44534d7f9b0a35fa51dccf71475342e68592249b0f477c17e91ce9b0b0c14185909c9aff477c188909a820b041417548fb8ac223ea4b2c9651f1935ee207850885834e4ca0f82c082cb435c1899144814f05940534d2f878a0c9c2a24a3b947654f459786571a5e519a4b8c971242935e625e86a099e333c490b46058902539c3024c7b9a4e2bac9924a119422125c2458c7a942328bc2448a109ae7422c18990f48ec7429488d921922e20c4c3b140339ae600cc01c8ff89ae7421401a8fe682ff1da447695e882fb05fc0be4d71a566456c8e382f521d535be7d380df204935b690e84d9215135ae8c38501231935a68f8916d23ee1e948e84083ac1e020a6b3c19b032207a2518c5e90bce176c8a74a2d945a124c24a8a309acb349c2414d638626433a6b0d2070cda447a6afc3c305d5356e0b6853c83bb0f140a481dc9ab305e44f483f498b71e8c62d8d4a9aaf2cbc09182cd2a7904de09b831a8d5b1ab410e447f9a4e079423f4d55889e35042b388609a07137c0924caf9432125c6484ca98502001a3bcc3d70ef131f665892f91545317e2798cd509912b6e657849118f92a963368aa48987130c50b848b18bd01c60388ada8007066400148fb8a9a32a20c0c8fb1a0505fe0bf81811fcd3356af084fc917b47d4187911a856f33542be82b711790ae621382b896730d5c59c4d53a6d613ea6a8d21720d203747ea4d4ba7260afa6a3c4fd09e6040c9e642b3a5fe4c3a0f1c21504820acc0f1440789fe101a488c4810979151e187911c863724442a3831a8c0b11fc23e80d10c092c5653580791629351602695109a8708f41434d419a8251cc90b4d41ac2a406c22b9020849b09441ad824c9a4b0fac68ac1d903a206b2656c28706d129ee843911b243209cc7d24a25a78e109c994409f813e34920a2cd2b02660514080833c92cb0c3c17e8d1521ee099c89742d394f628944b282d294f7259453d8a24945b28b424b8cac9a4f03346934d35890603344304d1f8cda0c3c68f4c7f8e7a31fa63ac73b18e934be6d788a0979f3e4c7214a3d947a2f3a695c0152b9134a6053864c8c0313743004d2391da1c7268fd13d060248aa34fd53f25f21a7caa94d1d803a302260dc54118350c6e488831a984b1cec612469da65e36821c1ce1718a60e0a300c4df24e50e0e1c183810d3a18022a3c5470aba2bea0b4c1690a6d30963a1874b127515462a88547184933a66298e1726d532166428ce89a2b0bf47be40e9815e03a2104c5e70411344e27c81b70cb11a8668986a097cb4f1c1538658920f241c5f24d13861e0c44842462d8c5a4e0a522ca450b011a6e0cc87808a7b1a6c29e4c2f83524ff21a0cc4b16da0d046174d0f939202bc5614d0b86160be48584d099f82037482148fb91f603840718f5c9a0740648fa80df1f412c9e5938e3499fb040420146d78dae24e267dc8c12ca9052e05b801b0295281e51a83491569269e8fe870323f1267e4d38a07133d18be6f9862f19bd33e632f968e99cb027c21f4b3183be2cc262ac1d1199206ba576cb6d15520d3c62a446595da3394232846724d9339682084632079338e37683aa996f2ae405789be994b16fc9834ca185fa0c448574b1999422c642318ca4800704a40c78003004d328692d926d0896498a596c289191d2c6692b845124a12bb692d925708d240d2164cb2d05922c624d8c4ef0a1112d625a84f8935f26bc57689b0991f1b6421193b9011a2c42645d561161d300e7dd8151218927664ec8c029913310c05c4c778ed2) (ReplayFast.packedGroup 6 0x3f6c12f91aa8f732f4c5e347939f060c047d746f39f7a47b4937826d22750e4e5bd839315711b562bf8c5e8d57176c35546b98bd244842ec911e8ce33ecc1808f868c530c049244535a2ae0c0491f417f82fe2ec2170c61f05c112d6abe93dd05421bcc29a42ef8ce21ae207bc0f7125506fe07b82ef03ea280a087c1df021e349a0b0c1bf02c108264fd820913c50bbe07b892b151508c622b9208841308c44da41b7a50e4b2c921800d238d01c607a80710daa2c0c21180f500a606dc038828305022db420c8c1d081212f43b1811b11b64d5465741b7817603d40388b0308460a0c0438281003e0bbc104835b06ba1b0c7ca86d326d21e8c3b784bd185a1eb43c981b71be1082607a805304123074a594487ab4e25ca104cb03084603d4029828105de01c4141808704a6132c2438419183a102425e8208890f02ec24387a31f2a0d5c1eb8b66841337c469b8209152e4532104c66d21fe45747fc85fd1d860822177c0bb26ca0dfc1ae891b1482014a07ac0711606108c14180870502094c00f8ae712620bbc3c984b515ce19bc64195fd01ea32c43dc888d103e356225accbb222a177c90340f5946213fc5f2891f01ea1024a78892881eb247c07a91ff107a45ba177cb03084601c4498841908120bbc0438b4906c60f140a4951f1c86329c651844e85df007c5818423010e01c4573858d04a60a04141866f1262132c5f2835706ba1dd425a82ef16d912d631493b3110212d2177c7fd18fa116c177458d804212dc54742ef85de16340b98d3702252f9690c91712406446c2fe8cbb1ba205e2498cb03084602ec14080711262531c090808708320d8c62d80d681eb32ec07a9117107a43d248fd11f01ea481a41ecc2b1989008e70880228b1b50b44408d1280e32c0c21182830502163441e835b06ba339c20c891f09ea32243b78127188630740e681d3026201c43248be500423552038cc1d00e21922673cb03107a108c042876d083120f641e8c770b1a368248fc0bb1f2a08d46a5483d884610642c68b03010a20f22c6cb0308460a0c1408253003e339c5118ce906b60d744a587651932594420c86290e9616345b38f950996247c318811a99d3339c511930c923f241c48f4ce79606108c0428ce7083219243b6c76d1655339e5818423010a4c3420c8cfb0c9132be0d48d408f7335cc9fb87b8994702e40d08780993b02e42224c7780a6307663b8648952702ec5498f94981b08f49b445cb82e6172a0eec1dd181a343460e4c1ba9224fea5b3c487054d2d8605d8f95078e07525aec541176d24ae0fe892a8f3b1e7421f4a0d9b2a2832153cd5f054d05865b08b4716ce05845ae469b8172011c34d45cb8b96445484f85c923a5301e2e28ed4970f0644096458d8b1a0afa595c8c10d152c0e003842295f71c5c0294ae99eae099c7ff45cb81ea172c83c4a839b5e28e2366c7f32c451a0e366836288a71a0c229811293ff27fc4ba4a3b8e964ca21f8c17307e237c2506c047026527fe9ef94469387079c12849adaaae485a4cbc51517dd1c7e38f8afd1606152c57d498f993e07047d8491daaae1d8a481cd7f16d923ee2058b6c91af48bc946927b0f4a463a46acb6d2aae28f2457c8c1298d0dde6a883771add20f646096551b411ffe25f8a908f2734acad38a8e84f7301c13d8fd704e23e0a13dc27b04de45723abcca30db5107620e94e716591d5645785df0ffd01fe3c9800b00fd029e68a80a684cb09942e8471f8aae23ea365c7692bd10346068951487771b2c6bd4291874a0a4210bc2170ead0c661dd8318842b08544d646f18426235217dc09b0e3d0b8617d82e08c532834343459f90562db22c9cb9325ce2f022bdc82b28c64b7a2bac6f12aa515465ac89cf059a2f022a3c1d703be34a2282cb6f156615645b4447b825604a4013417d95620b34562417b82fa05ea1bfd47516d50dde07180e11ec50c6e4c78b2b059a265a15acd27264905fe2a68ac282df02bc4e141658176246c7ca413781760aec7ca40a593922ee416a8b8c8107054c0aa8f7280a7007c324823500a604dc3b5816501060294a218422826f020c0298e4f014a49fca21857481072db402980a50c9204c45118053014a04c426582531c9e02e411a85c50c92007c041876b026e4be40b2816f1102008466a856b10c2347c46b416f803e192411a8053084605962f6944b1a4504de727835716e24fb496f81cd1daa518c9f080152a65020e02980a501060d8c09b828111b6186c9864137814a014c04183630262108c2778109a65e4c32041ce4f25be236c145407196c6506c5aa81b727de3412029c05329322db432c882b06ca0c8c00380e71621014e5b6807100a6020c2e2865910560d5c17781b7002e50a49da941b293d020e324876b078208d42e280830bde0144a8786470a8a0424368850509f104263b589fe810719242e2865910560d5c17782ed036e04249f08d3f0bda13e2029c05300e3543c458405380a62db42f68071288e005c3238d3f014a171432486330cb220ac5c38ce905de0bc49748d2f1c2e4f843b4831b03b2240c9978f95147501c65b68235003e17b4324817f07f2191c31393f50b8a19644158363064e0f1425384f7021a31ec6bc405396da029432c882b25d20d8c029807110561964324876925d204dc38e86eb0dda314c2c9963b16fa)))) (q (q (ReplayFast.packedGroup 6 0x2e400f896302950b2600a809b1ab50aa6363866882f705ec03a417f82fe01d2104c01f100907862e3937511fa12e20edd41f066d074e4d387071405049649380b9008e02dc04d800d0d36573c0d394df0b7e014450684f3024a54acabd93670e72579c73f814906c629dc58c4125834e014450684f3008e02dc04d800d0d36573c0d294df0b7e4ef409296330db2525c1418e7f0a0e107a092c0510e424c340a48381024a2db209ad1d105f2477a092ca87072a2f0a091c1a70e4102ae6c1813480f70c146c3400d801a1d040e985a1034e2552006ca1d03b608240f0874f078e0f0400694550a1a5684055400d801a01ec681400d815201ec26b8123178a37cc7188e371c2a00347278e5e824702a403d84d71c62076c0d3807b024a00f410c83c30782048c71b85b70f9e220c3f386f705a5076e054807b09ae049410483c7078237cc50e8f950e821d2438e83c3078e38c472b8e151c6e1394383836d001a30f44fe8c3f05ba2f5a091c253087501ee03d83c50782001cad08367191d01eead095c52b2e1d040e9930f00f6048c0f0874f1b42105c2874123841207843a4874103a6076c3a780a909de13c428685390b420f141e383c1024652fc52d8e9880f701ec117828884131d4c3a083c10d0a082416f807b045e393c14242098ea61d0434294452b4a0aa43a0807b078a1d3c1e383c10da608241648b2691cb546c03847d584ce1f54580469fa90630ea2a5c04b2a490dd61ba848b092a2e5a2a0c5410a962d021c0c1670d3e0e0207fc0ff170d211601a825b10891cb63968b6c9083025c04c83250d3d0b9634982e4900f34d472148058c4a1c7432546258c4a23fa14ac021002a0a5430142598bca09623efc32311ed09be36c87a8844317a4017830904de08823e0c07308451e9e0a8800589c20012399c733061e25223c6c0bb298d03d640280f487431f7c40383a08e5b3284685461f96da2a74625422b9a4e523a091d53d02462cbc69885412a6a08aa2e5c1b907dd166662885098b1a2a5224fc8e51799124639d8c3488e70c3c520425980ae09645be4413803e005c00e8d951a59028666f80a0877f58e42e540a1814206ba1a9c285000d0d1e9e5871885bf0f14ad0836285b715842ab8bbc85a31b644bb42b38b7e16ec68e8b7282fb0acc209415f82ba127a05ec0bb2b1a3e5203aca35158e02f403a8ac302fa2b144cc849902be145428b8c01157e2af455c951f05aa1ee457e947a817b01d4561817d158a266424c82d11572281c55c815f159201d456187b901790b6640988751a650b460be8ac500ea2b0c0af85991591072e362952282fb2b1c0be82d9157d05f603a85151585057e03a8ac30a2a2b1c1558abe80ef0b441a983d280eb01d455f89511332057c03b8b49158d01de5578079158a4e6c03b415f93321cb4b2a815f15622b14563876f0f1a1b64b198ab506ba2ae424b820d0c6618ec56485712c9d057e03a8abf02be144c5118abc82bf01d455f8ac702be072c559817d06b62ad49cd967916ea2ae45628c11101e1fecad48ab72a620b6c406889515921ee41da81c319962b02167c53f22e5072e36c8ac682fb4e6c55c833f140e3124563415f93322abc03c939b15720b3c0fb8075157e144c55e8077158a5a2c5a18a230aca18cc5648ac10f72555203bc2cf1332125c0038fa480eb1cb4563876f0d862e4c562841313322aec063849100ea0f1c0ea965115921d6403b82052ace2abc7d6863b068e1e9a03bcb93158a2b1c396876f0d8601d41e381d52ca22b243ac899908262aec24880c703ea2ae45ba8cef155e519450381f280eb2e4c5628ac713321cb42098abb09221954063858b03ea1b0c4808ab102fa0efc2398ab90ec233bc55787c1067e0d6c16f82ad1a0e3b744508ab5102601d403b85d90c3e04ec42081cb19da057c47744738e5a104c55d89990d861dbc1e0952b03aa5944564863b0eb20b1460b889f07fe11cc284852d15812e4e16c8ac68827102420994f7090507ce32a848903e52dd65628ab905aa2662075c8a110261e84420925901d525462898abc8e5b4f1c56342b388121cf4159467f800e323a2ccc5990e5a2b1a2ccc9990aaa1d6c5e381fd0b3221cc44d82c5156218ec33788710ff62e4c33f8abb01a62b1c3b88c4712a2598c51a833f156a2dd4b3d86d297273eb45c98771158d2e4e1ed835d158d1cb631d866f0aaa2f1c4cc81fd0716526c3968c0f1f5a0d745c98a34978f12544cc4b938ee259dc28a8abe970300640128132926f0bac1768021126d0a4e30f82928d5b17a435646b18bd208743e788830d6256ac3499240947730545b64a0ba65e143451d95dc8e8715942598a0b0b421d0c976432783aa0c9c2be4b7d805e579240fd1db1f3a09cc887410f83b2043a167c2cf155d0bce179881e923f3d2c2f6891e96df06a45b3d6332c9d2c0e23d8da08f0715c4390432b83aa0cac3c14a978ebe2efa545d4b3055613d2534d0ed06264572520cd63227928c6275944685972d645c982cb17811cdea948b8e82ff155c0bf4395872a2e021c9c737072634124fdcb7d13f5280e3829220872f0e5c5c948f991f258c238dc7690e3527ee8fc91ef089647ca498d2b114d22dba495c2eb05da005c6524929842601bc01340a3814610f248fc13911da21da41ec5e70bb61784954481fa446) (ReplayFast.packedGroup 6 0x3f94869817908b6117c86790d7058e134457384a6876f105c038436d809e518a0c5c175069e04540c58c96862b05bc03a42f5943618ec50b41358bfa1f5203dc07b02690b8e8f387a921490b8690c85fb24150b7e4c3892880ff0c4c03f42dd85ba0b7a0f7c1ef17ce2a0a16fc3b705be38d216ec2dd0e921d043a783c116c10b7e1e082de855f220469581a909e5093e05d843681bf40a406f921a80af015c43593e5049d09ee06e80e320d902c606e80b0849f099c2e841799486434a05ac657055d015685581791ed602d412784cb2a363f7c02a90a4849f41e47b582731d7a1f2c44385a50cde1f3c4418d81262105e605a90790bda011420b8a312156428485385db0a020eec07dc5fb179603cc442800119e502d605a950f1ed503c61298058816b429485580552b9e3f7a02ac07301be014483c85df04e60f847258b5b2142422c22490a3003e17b430586270baa01a44ec8625058e134457394ff0f361a8a017c055213e00bc2f790ad08b24292017c055213e137c83c85f302f2206c4438cc1211600bc75440558be241e402a825304e6001c7b5405587f617b48568055214a170c2de845d0cee118422390a90b4a3f7c85188852b6e026c9bb8847214e009c29184cf01e2160a02ac3f70bda42b42de801b00aa428420690a5087a111c8514055803a01542df85d70bf6003c5e590a7110a4fac3be8406805f22d483c803d07e657f40bc88210fa62564654909a805b00b40288ffa805b00b4835845d20e600bc8378069997a13aca238015002e1332017c02f0a4a3fa2017c02f20ba013c835845d20e613c4a25802d197a5444818906f0b7602d4267827b0f4a1fc421082e3200e214418a8063049e1f4c1298068805f41ac22e9073005a013c27880b5289632f4837951105c206a481880fb0d2616f420b8f65005e133c11184b10a460ff421f42238bca21443e9822285c340c42f2904d0e0a0b8480888551046553420b8f65016e56649d642e18bca0b82172c101009e04ca13dc4ff0a0241bc27793f10b7e12b2016c02d06d902d6180830f206241340d482bc805b02d4226802d088e4a82016c0b5088e131417285e5005a13c427590ed09b24b12016c0b5088e131417285e504324b5c2dd95cb21da29a401c84e305ea3f5c2108151005a469c037807f04a609ec6498c09062a2cd203fc0390dba56e403f87d085eb02d422384c505ca4cd4ae590ed09c600e410c8a6925ae16ec02584170a4a4b142968e110a5e4a240d58925297a48648e48bdb05ea24b48d3452fa67e1c143e788830b5114b66ca93ea8a4b179426cc12f1165131605a8451088e4b22172c0b5088e113417292a0895f15dc2b78c5285cb02d4223836d1a76457205bc4cf2bf102d695a8b9f06da117495e80b7016a439a055c1a7015502d605a836c81f316b442887d3116502d62238b9f08ba4af405a91552c1a4ae417280f90d26138c1888d7d114622a442387ab095e4cc42808fd3082e4aaa172d3e9250102d601c8447173e117495e831309c602d42f08223025e4ae427585e104461f3c44187d110be16a41a88705247a4a0462984c5035614bc296853b09fe21ea097c7cf11060c4c17240b789e2572a05ac447173e117495e8633016a4fa40dc40b580960fbc05a9483016d02d60258f0f1b0602d4b4784bd0fda1da42b8852509864ae426c812f21cd174e278813086db0db42308a9a86db0db483545499aee209a03bc1f700ed057e2a4815e801b003434d458d802e1632154c5d3055116de3b485b6837f0d6c00340f7837e165407b43c587e6198a124c24f0b8e084c2dd8ae504910dc61e2889286330dc418c447f96720a2a1e3c03f08fd000e023800283c70f1c0f141459702051232dc01f1b110ade66e82b68553171c15445b78dd6313a2d0d635269503d632d80f48a1f01d405789a883df07b40f781f1131913b61b18d4306d1135e05d82d089a317b465f40b3805202cc7a844b9aab63ad4a829446887714c49f284d0816f02dc1e1d68f09790eee1298006872b00fca9243818db229821b6c45525690cbe2fe875485bb1d043a9868a83c3035403881e10e2e15dc211863f003e19043b38757065e13e472788db05b90cbe0f0870b0e2e0354211863f003e19043b380710eae13b43208d4d12da190431f8767050a079c9d5935f0e59091631f87ae820b220c35540d5820a3d2cb45863f0c82017406a87af29fa197c5e7820986ea31e20f0ca230c7e190400f8c6b0f5e03543b39389070a0784721814baaae31e2082c14b020a0fe432093070c7e1d9c00f838529fe082471495dc829704141fc8641260e18fc0a582098f5e108414082d082971d9c0378b2a820b18fc00f864118d60fe498387670f5e288c9c4891c81ab03543a994fc81ab02e42bb86410c7e1d9c0a5865d0cc2197c05d8209034a067c1d380d52b9e077c1228105064a0cba122cb4904ed052e31f801f0c8231ac05c85770ece052c1228125034a011c1048d190b8e53b476a807105bb4b7c5b64245817215dc27e414b8172012c16e8781029615dc320863f003e284c61283bb120a13bc579414b80960b743c087e1013202e4a76863f003e190463594830aee1d9c0a5891904122bcc2e38125048a3b5446a42dd817201f4849863f0c8215dc6ca8767039e06640cf82090b8e501426484f68297)) (q (ReplayFast.packedGroup 6 0xe560d48f9706a73e5410042a380e20d4c04085ed1e96013c15e801f2766520c37b8f6d00ba132c0f081290b8a0b1c69f8c7b29da14bc25e8ed52236483c8eb9217242a1f9c41782a286a70af400f93b32906077c038804f1e9600347b681e1025233241638d271f2a12f463c42bd8cfe4ecc1af889d06d10956a418b690a7e1254a3d42238e6655ba108d11b12e24292091c1a50245068608d911b1daa3402083c73d0146068204fd137060248a2036c4d100e2151410886d92d161064036809f081209545ca8aeb08ee368204fc5450c4e01b412a843c80db1514268862708320194108968b00e21b641ca864b0bde28fc0d0801f298e021c24d806d0872208c04f841528c2041c11180ad03360dd445380d70d99088e36c81490445041e1d882072afa141c056406d89a2106403886d90ffa11e420482bd10c22a440368cd50762081c083957c857b10cc62f8da080db2184548806d1b41088e53b8a468423134410882230346168c03882a98db252ca111c211034259542c042118ffa134420c82110c4e15cc2b683ed1c8610243ce4211989a0686313865f0cc210e40d0852b09a2192c03885ef0422101c20e421180e2198432f81e988320f041a941e586ba0a2a0d0c6270cbe4e0c26880bb1a81028e313801f0c821c5c345865f0cba283c21c95b301462f3c9d582a9126a006c5958188832b1d0c39d8194816300ac05841958e7210da07cc5dd07e901f603e84e3128e10a4468807d08a2133ca2a86b680fb114421488d100fa1ca40ca89410096068435b96991096211c41888a301f213c44a38d7d119a24940d5890d0e6a169a07cd6991092209442887d30096161c9e9890b01f2245cade89470c86069c20b82bd127a0ecc48741a188a210a446881951282012c2c585870b12161403484eb1462170c0d08c5d190e320425f822a834306544a0845108522344275858b0b12068462c82b118c10686275933502fa15a20cac45100fa1ca421488d1032a242c0d086b7089a1c9c29595b70b9a5a742c78946834300f42c3969901f2088c4a38301061e243c9aa88cc832b114421488d100fa1ca40ca893d03420124226946f0e4d06862f08175034e06ac4a388cd06221e9a0cac42911a20844228807d0e52118c4a385630d6e16d40ba81a1032a06ac0f488cd0e0a13a4487810d03ca113439345b5889a51c4393456380925a64423844d11461c9c6be809b269a2332231c429024a2342228c07d0e52244c22884631281114648984dd00fa1ca421488d10e06161c2c485850a32216c434856308a205d42d3ce2b0e4d10a603e8729085211a4489442980fa1ca42148467128110a621486b700d2115439344298b1216143bf407d80fa169c4a088d1006e137c21445a780fa23442f685d70e4e023c2f2858b0b0e16242c2851910ae216441688a50e6a10bc48685a70b6a231c6a445e58996138c7b689468baf189c2f682c70f5e2512214c5890b0a383c712407d8cc6179403e86490bae10a4a2f80b927663e522ebc0b90b0e161434f407d8cc6192405c94830bae424c2b7807d2a4a0e5472c8e3f00e2011c0248ccd1cba584c21685ff1b55198e4a286630ee618f2331c9450bca162c2c280bb172e517ca6388028bcb54e43318c270bca198ea9c858b0b1216145cb964d175117968e680b88baf161c2c28bb08ad313049f585691b051756a578b6a8b5b3efc7dd84611eb516ae27181788b0716ac260457d83f658f2293c73b28a1127624e85268a8b1344211453b8842539c11344e780a20a2a269cd6d09ce134c853452f81764ca47ca452d8e42338c38c434392b60c041a144e789ce35b216ec11502f103f616e80fc8a4b0b74420452385ba359a193c2dd064d0cae16e832a8a370b744b1400385ba000a27fc2dd148913ce16e8cfc820f0b7408344d985ba27d226ac2dd0a35133616e8a12898b0b7448244b185ba24ea253c2dd12d101ae16e806a88930b742be444185ba151221fc2dd088110ae16e842a88070b74201409785ba025a1f4c2dd07d1090e16e824284370b7410d41e985ba07a20eac2dd03a902b616e80ac886f0364259961e881b21dc02944078bde17b4038828a81d707ec16a8655018e03ac4a6439798820e5a150c97b05410ff63b381e126b10fee36180d885cf005c173833483cf079c14443e195962f22017c02f21550bce34384bc84c301ec5b6425f85ba1e02113c253000e039c11383e104be094ca4c846705e5097e11380e704a6098413c825f27724662130c22701ce094c1fd826127723e3a1fdc0e704a64ee47e843e187c2089c073825307f609849de8f5487f70f840738253277a3d921f0c22701ce094c9de93c8844f039c12983e1044e4ef4813422787c2089c12980e727724f14a4c846724450f86113825301ce099c1f093bd1ffd0f86113825301ce4ee49e2826708ce52648ba422784a6039c7d493b91f46089c0248ae907c2119c7d543e181ce094ca4c422784a6089c07342b384fa0acc98f43c1abba4cbca0f417982f2436c86983c108c23f921e0d0d307c243441e0854b219d0f860bc844721b50f060bc90db08b2434a0bcc179213a02ec86983c121a2110c867951b01721f84aad968f06e90f060bc909d0c4e01f4867807108ae42f486b95b721aa13541e08ad32b9e41fa1e0d5cf105505e616e909d0176) (q (ReplayFast.packedGroup 6 0x53b41d39539036900460669639024617bc0508109003e4eccae7950d2a1e06d47008013002e1c4c0a08c7102ca0bc42e689230c12187c0084165ac7208e430f8cce82834dac99c8339044a1b24313817280230af4084825302ea478484d8f9f0bce0042091c0cd014204249d9872127fa331c0ee8051074e0fbc7ca9639024608b402485bf028247848f49525089647920a0c04902ca4ce419c83350c3e050404d84fb02e7424c2644165a6d631c430f4123ac723804a26861f1aa60ce2083ca77289903360668165024602849d981071f2a520c25e921b242e11a481040cd82ca1c840918109198e4ff405093b3020e3e540d780410a4606840b980cd0402105c24141a18342059439083a70212077405093b3020e3e54a9f8b6d14ee0d2a0d0c165024602849d981071f2a06820d7c16502460af408480a12766041c7ca828b034301441004173842e0cd20b2c0a1020e042415e816502e61c4c0c881a503361c347278285094e184c1a9806b003e520c3678333015a03345814173820e04240b94165820e059437683a70819059605093b3020e3e5415e825329061bdc2e284bd02ca132c7278ed50342446c8eb85e91a221f9a0b2d483020e02849d98f95097a485c2e28f6d2406139472781a116c5041ea7e94830176331c63f81070cbe069410440a182ca042415e81af0e961cf466386610cca31fc11181b92a4222e411e80a1180e0cda0dcc1af021202ec33586612766520ca698a77097a479a0d7c165037206bc2d08165021206e40d7876704460af43c5801f2906078448d8241099a3682111c6ed0f6d06e60b28109057a548c11e93fd18ea0e9c48d41af82ca04240dc81af03bb1d941a341af837206bc1d3810902ca4ecca418a7703ba0694a9f846500a218c459f8b6c83bb4ecc53b81af074e04240b2948303ba54bc25e82e3244e4314181936483bb0bac17680210826173458e41b9835e0e9c15e93b30e26131448d8449048206e453b85c503ba24fc2f783ea83bb1714368810929065934b3584bd2126497c59f8bd88373042436c41af82120594390817398ea16c40294165a9fe05cc24081650aee15bc08493b3290612f40d793d30372419411a85c51c9e17bc69241b980923654ae78927084e06e499441af88164d945ec920e82e715bc6ce945f0fe9059638a871703560e9c2bb856f26b254bc3fa816527a641920b2d48303520e2c08493b31b0a4d9412a4109a766520c08482a304460e9c19682772a5e059438a870f097a05cc9b280bb064e37c20b2c2770446059417d82a303ba042415e93b3198e06bc0e886f9057d06be0d783b306f905ce11183a707160a8c08482bd04a64ecc37b81750422446c9b58d0102e609564dc825516bd09de19693b31f2a0a8c0ee8109290618c488d8d0116d9059611183a70546077408487130e1a0ec43a5832704ee088c19683a70546077415e93b302ca3e541d9c2811f2d0ec6196822305f60d4e262870d27661c4c5b087171ef23502196c22305f607749d99483065a1c5c320863f06a6131405d865f020e08221a9c01f0d050cb6ac0876705f60fbc05d8cc70cbe15bc26a899084470d4c0ee805305f604240da87110aee0a8ca41863d04450bee08493b305f60ec41d381ab077e0254196936b07660f8c878963a87c71f8427d43b387620e9c196936b077e06ac17d82a30212520c37b8175076631c49b584d319c208421d9c0950fc10cb61df80950fc20cb20b9c1732236475c8528cf10bd21722196c2a302120f8c1d881ab065a0af4129817507650f8e1df82fb054604249d994831f2a4d9406984bd1be10efe1d882fb0546077408482bd276613641b18325152609da1d9c5e3077d0ec619683538e4258dc15181dd02124ecca41836316da1964257869c865b0bec0ee8353065a0ea6389805286a7077417d8afa865b0bec1968c7508821874038432d83ba4ecc386819f06a6075403887e1065a025a1a9c2fb1ef201c217dc2bd067a078447241b1867a0af40f0951b1b2a1d9c9d98c75036231fca0c82fb07520f8c317941b28c22e6c4fd433d8ece172cacd8684854701443c282bc83bb0a8c0ee805100e10776151801f18de520c9d982a3057a077419e80bb06b61d94084936506a60dc669f85ed00e10d4ea7684491be10cf605d87650d1618c20eec2a30212520c0ee85770e2e088a0eec2a300e20a8c64c82bd0d82252c542948302121d949e3835b18ea0e9c2248173120e32d436193b3067e0b1c849833d099213dc0ee433d920e007420981d10c8a26ac3b142af8dda4e52151d48319324ff42bb8a8a853b01ac14341098546520c1b882bd05460cf41d982812766520c0d48363198e0fbc14e861702110a760d48cc700820ec40a281290f46007c291847b074e048c9d982af06a6188c9ee829d0c36424c2e68e7e876732641d8cc2f09210cf6151833d10fa0a8c5b7833c872b0aec9b48b16867b0a8c19e948306e358dc545435385760d4a19ec2a30352331c9fe83a702460af49d983ef06e20144a6f87230b7e3b541b1833d03be2a4c1004371854606a466383ef27fa0e9c09182bd2766520c1ca83710e720a1c7cb92e90c2e3e54351863103422db21b8d3b3057a0a8c09183a70352331c1f78395009e06440cd828700d61c6427986eb0dd20d8c7cb83711f2a33945b68453163d) (ReplayFast.packedGroup 6 0x13440948c7b02960edc16483c116923e5a164d54b00e1052e038968b009e108465482b91692035c0a542af80e2013c2f6801f1a6e239468c87e10172132c27787fd0c9228fc32585cf001a0254164955b0aea3b545a4843529c251841b18b8306524cbc20a8d6911ae0abc4014295815e01d210bced5052a085a196c22303c236820f5c1eb02620352195c33f06122faa193c37519f218c218cc0bb0785046608c8a7305aa1c220c8c191033602b217dc167170506562b2819485eb2b5c098817885e31d944af402d88c200b2177c2c71ef211f2030c54100c22cea175c1d506f6100a151ca2d05ea18ec1f24209833e097a0f3c773264d032612683a90655015602a80c90ea2166a064c1e700e2015416385ed003e0bac9a384210c920a8c11a8f790c4a1b2c15880c9167a511a02ac1e700e217b4b2a968b0b4602ec7a58203041201542b881ea83cf0bbcb2a968b0b46595c3a5865d039e0bc40f384d11c861f74295850c83cf0bc417785a3040602e4b2a80bb03ce0822178c2ef2d16168c101965501761b6438b85710262240a177c6d918ed0bb6008864885d7570c511864885a331a428c42bdaa560d8a14fc5ed0c8e110436182a30c92004405c82351a7e0b1c14f82bd02fe0ddc4e642bd8d86353c25994b285472bec324429f944653e44ff427781761924a63812101ad0916038824509a241ac810822304a602ec2f686491a920484104919d053e01d413b84ad27a63f9c0d08ff884ef408432484d1003e0a8c8349497055e200c13b9460855f15545ae42a387e618cc29f856d08da20e44398bbb176a27345e181fd2ae90a7e0ba82db20d216042bf84eb11120ed41699046848b41ac81080710bda091481082230bda0b1c7ca8d3f20be0a948078137117e372414087d91ff23d843e48ebc8537137426792c285131c0c943427b84da177c200427783b2315213acfe721be119c87742738516088a06ad0c5213603541398459219909ce22d8fe32b9e41f41f9844308ae430c864862727d256dc46e882b051d035685f90c5219619f41398f6f008a105c00f80d5219a1a1c223845d08c2430c8648fe31c5601a404d84b90db21af4a9e40d584e63dbc20b8045218a432c33e85ed288e02ec1118275058e03542684275a1824314861847d08e20dd4b2a8b9884e7431407186d91399099e13580e316b5088e133827304461dc413a9663161509ce9ec827284eb4e6c133427384e6099c3c68b0e84e709cc3c6826684e7099c1118bbe84cf49fc05d81211b1909566378a268493001c21042398a2a2d92111c22306b208c6129800712ba089a111c22304a6001c13a42258d2a0c0c9d4422384a64ee40038227180250fa108d39b0979076e99c84150c0e076a104c773003e326c34341dd83ba0cfc4d0935e83cf17b422741dd867e1e520e3c705259506e69ba842308420fdc0e341b183c216820d7c3f70e99068e0808d9e80ff176c139807e80af099c02b41a180720c4c36e87890f9e16bc4418db6833b092411340618aaa2cda02fd4bd00c2017a06fc27b01bd017e02f84d8830702640c14197822a0e640bc4173a5d232b20b2c0110171058600f8a0e80fb01f4177414180fa0c62091c07d28b1042603e87c2820f01f43c340cd80fa21fa050c0a113d24452050c03d0072427a00ec01d243608c4910401d803a480c22e9204803b11646144017a13e428c22690ac80230284084801f276600442b78577002e06a400e8f9501762e6c3b3878b0b96190431f870b1eda12c44b085f514ee08da00ec0cd002215dc00e8b62819b004400b81a90aee04245718d4500f5007600e948316d214445b2401d803a004400b853f02124ecca4180cd020e4ce45b489b916be125468688911499041e99792f8819b007400880170aee02842e686e70d8e1a8c06694ed1a560a7a066d32f2a7d00760088017033a15dc2b7853f0142042415e801f29065a7408184af0b7e5364a6f828b02c20104693842a802f00442bb856f0142042415e93b329061bdc0ba80cd1f2a041c38b870b0e2217146bf890716c6048c25784c1098e4ce400b801d2a1a270c1424123a8360144108410782121b6409180a1020e4ecc0668f95021210b4008857727a606ac08493b32bfa187ca2641238022041c0d18197014215dc2b78109057a2d8c38a8b6d0b62184cb3b86c10d7e0fa4260828527a6506a083c0cd021202849d98f951afe12442d88b6c819b042415e878b0ece00442bb856f0142007c9d980cd27a6048c19e82af0d0a560447a829b0cbe4a740838141165a0cec0218b30828309fc4b74123802215dc15e80cd27a604243b3856f0142007c38585ef0c7e573ca86950f0026005414489c310c2330c4b040cd821202849d980cd1056299c16840cd82121d9c00887170c6a0b42008c0a102120af400f80cd0022048c0a08767050a0a2c03181651356135c28d4165836206d20a0c011019a042405093b31f2a0b42091c011019a028408493b3198e07741f78f9512ed004606680a102124ecc37b81750022048c3908cc703ba01441d383ef12563e54b1c814109fa0d020a0d1e1213613a48e741238142004408482bd02461c4c386950d2a1e004c0f395a2824703342f7822d0369004606680a102120af400f93b3024617bc028814100223e5405d8a1f0c7e146c57989228283))))) (q (q (q (ReplayFast.packedGroup 6 0x27345b6807f017220f4152822304a602cc7a88de91b46027413140b38022088c129897b0262132c4af81bb052a2a9456e407f84460d741ab80630176014c5b68011139a09f465482410ed60a4422483c9003e01fc99480cb2b6202cc2e981af026102ce152822304a602cc078407f844609f465482410176112400882a504a601fc66f82a11ea203c66f48da304c6176c04ec0dd0cf21fa47f8407f8022007c2de82990e9a56c42e983f080c7088c05d805306ba0aec15f809d05224f74008822300c641949798183050d018e11180512a960a1c5918a9080a71dac05d88e100e217b43b5822306ae0d7400f80bb048232a447681d500a61c5c0318a85053e1b42031c0710bda088c1ae85cd0d32191c11181b11eda43c4a4f4053803e088c120835d0176014c266832c80b322c4145400f801e4072011c93117490036011807f00c601640788ca917ba01143f0854b0042026400680b90572073c34381452ab60dfc2928319147903c60318059082e32a401184f109de2f7403f80f10e4204a40f380fb252a4a3c93e8143252103ee2ed884504b64114824850101f5079e3909149227e450c8a281438e0614045d741298e42464c8c78d6b0e062eba078c41709e213bc022850b02864bbc096405980c62f7402c807f0046132c34388f908ea05e447c914125121a84021803904f616bcacf40638db2016403f8023025213bc278841700c65a2caab927925164a14007928880c7079c02c80230252105c27784cb00c6284493c92852512102c2fd869301e1018e0118059025213c4022808900c62844943406383ce01fc02c8023025213c4390806304ae28445a287032515079e011807f025213c402c81250d0e28449458a1113064a1a094c17900b201fc34388f9155628440a9924a80b3014402281390046105c0f3805900fe0c7c1fb820b11f2262a02cc07f03ce0c7c094805901f1079e0948179082e553403f82252736079c5028007008647ec8fe911323e2094c594422580fe1a1c09c80450046105c1fb820b2a9a355c67b80428417199c5f084b71ac904a601183f7082e011409c84f10252349c6b28cd70e7a4f1c2cd8cb2825304e420b802307ee13bc03f84f10e4204a40808cdb03a201d42ce8b2305b6363c9498c850ba906fe0e8967480b34e6c03f8007050223e49b48f9500b105ee1118042829706d40bd407f827201140118417029604bc02a837500fd04be32f812e80ff052c3378417004617b4265928924f217ec2ed860f110a2234447888b108e217c3e98883037e05e428e922d1a9a450407c86a10dba16a403f82530dee018c51f8c08837f132c27784f1250a4a1c28086930956150c28c414b80aa105c1778649046a12f494492790bf60bb405c80530db2247c5ee803322824a2411a805301e61b640df8d5d2c4104bea858aef1aca13443138807093612ec4c04023825e3db401186d911f23082097d3d3025d051602191fd088e47ca097c0f90047008c0988023008a05e4a1488f90d0e1c22011cca917ba008c6218417008a50a447c8687000e0d74097820b083618aa097c1790d0e23e46218059278e127c15f81df2c9218aa011cbdd082e01140978145004636820a2c045082e2f740978139028a082c4148d2b02621af4581414597ba362a097c05527360d8c47c868719522db40a2812f0cb105160988527028904bea8885ab192103e636c859e80ff2a9c944405984a605e4399911323f645b401c832e808701fc0a5800700b24294021911b06262db42f484e304a60d6c36e87cf025e220c90a95ab153d01fe7d28059214a010c88d921900af0544271807e808701648528043277203e47d2814b04fa486402b9170829701640a540f980b22f740a5404380b2429427192030076108c021921901f2089440d91d7110e092c1599171044e174202cc0590102108c08dc05929f64864028826480b30ad408d8f4b242e18cc1578277223648642ef8e4d05ca546c277921504de1a4c1718da500b23e9420b82e085c70b9417191d702024d4c45e42e5856a046c7a592170c660abc13b911b2432177c726826f2236408401a82af273a4862137c7cf0f96220c44393110b4a185437f86fb04dd0b8e15a82af04ee446c90c85df06020b9208dc2b5055e09dc88d92190bbe0b8c8eb811b05cb56ac45588a50fa6221c6d28bcb1f4a105c90542e3a432486c15a82af04ee446c2ef82e309de13c490a92170d2639dc45288871796482c17284171f490b9690c827724360ad417184f1242e13bc90a86931cee22ac3e98ebd22350b8e17282b5855e09dc88d866d24050abe129800714f509de3f984dd099e485c90a80691e9651544c8426f8bee17e40914265a3ce480c2ee824b214a1fcc0929021006e0fd440d888704ca22d48b8424b84de479a124cec301f1052e36c82e28107020c60140e78a62547407c40618e8a0ad202ec2af00e202042f684d1003e192402e8a3f2d161cfc0a58249076e092c5a480e700c20ddc4da42498492052e00f80710bda134451f805d0e7e1924b458d4902961c7c199842115de32a45a4936f04ee26b2199c01f00e217b42688a3f00ba1cfc324968b02961c7c3fe8a0f298e3524040804f2a962d241648101076a32145b642c998f6196c1e0414b803e01c42f686490ffa283ca63805d1eda35241578081009e) (ReplayFast.packedGroup 6 0x1fc5dc8199032901fe2ac807e83330474759881310120a342a78e0d08aa52520a4c15f178201d408e818d171e3acc409880902922efc0ce83fb033106760af818d0e6e0ed417a4195832a2eca0ccd32f093a2eca0c6cbbf0d861dc436d835d06b208c4587415f85562efa08ecbbf03322ee4111811d02770d6c624411d83322ee409d9483023a4ed45c7815f14be2dac12c82f50ae214a20afc199177204749da8363033904760cc8bb9044604740c68b8e823b0e2c0cc8bb90276520c03a8769033a0cfc05d83c903e22dac1d586ed03aa069c29f85710ace2e8c5d9811d030e1ecc3da8863101a0f3c3928bbf02be2ffa0d3c19917720f240ce917306c504ee5b581a7171e04ec5e0819d03322ee41b18a5f139655e40768074834f04ec0cc952b177104ee5e08199177204ec2b99309174504ee0d3813b1395069e0cc8bb904460636a188bbe827701d45bb819d14be04ec29f8bc1067e2e3c3ae88c3101e1ec45b5818d01ba16420cec6d9177d066652f8b6b033a2e3c1a78198833b067403a822318162efa0ceca5f0b2a088c5df851517561b0c3188c9917821d6c2ac8e9b033a21e436d88150ee22dac5c7834f183d067619f835d00fe2e3a0ccc07f0332155c03a4199802215545e0407f8a6601fc2ca86311a1901fe5b5859507923e5403f8feb04b20e6c0088bc0817f2cfc05f94ba831f0d0c18481e682d32bd42ad4139974618ec5d3411b90ca5252056c9a9161a12540bd409784a60672030d60904f209b47c3405da61a1664a594047aa562262001c00302f6049450681a50272063c0cc805d008e017403081250332578c04b405d800602b40d28199034e2834a758139031e32a410d811b0022529402e86871f29018600180ad034a06640d38a0d29d604e40c7836300c205a410d4061815a0d8c001806102d32d2404a809904c901865068125034a04e40c78199008f0a7423d4003834a06640d38a0d29d6136c09c818f00060c9c10d4003808e06640d381a509b62834a7581390842108c00184ef07ee091404d806106e902b60568357034a53840cc81a7141a53ac26d8139008e09bc00182450136026404b8919024a141c0b484cb02720bb411582112c6e06dc51e87ee84df02b41ab81a50332069c50694eb0272063c210821b07be025c48c873b13621062056c1a5141a04e400380ad012a000c21040ad8332063c00384db034a02b4137836502920ca4192812516da2594456426f834a318a132c52f0085098e1138b1084b70564021423f804e08fc3d14259873201d2112c495044903ae24480ea828f0c1457b4015802a051a12bc02105cd01de3b08076804b00942c642558db223ea125c04b097109160cc85248483282c285407d8cea01f2112c0af131d082e09c857483eb0a9c19882ea83cf0be4185907a83c70a544e641bd99ea57ca0d8c15d12cd06be2aa95cc83071d6ca35415b8ff251420abc605044d053600881dd0c91051e01080990c0505161d680110755050e26f866c81cf177407340fb9e960172078c1fb03ea2a3204ec9a515fe0b145664029857e0ca4056401981e2010402682230516006427680d680330104111804d051603ec09584cb01e2013c023802900320d6c0a182551f2a288c04e414384460a1c117828b067e01d412987b9076a051433681431a1226120a2c223051644f47f9846700e245220a1c22304a619b46848fc124ea26fc4dd89cf029a03cc46185f902b504a604e8f9481f703ec0788223009a01047cb80d681f703ec09880f1025259e4621809c825302ec0908f9481e303c407dc041009a09ca078c04f01e201c412740f184460d5c12980bb009a013c0238029002a03c40298777276a152407d9347294e132c2b281bb15ba19b41a8838881f703c4a95805281e3088c1ae940a819b119c88a40bf86122cfa059c52d0769027e195809e8147189c32586470e26028a052c8f305be3142029c223013a0d5c1ae833f00a618c45df8bc3139a2eec5bc8a6116da07f405980a50c921cbc96640a590e21fec3d886a50d4e04ec4e681fd126624bc3ac82a50446094c33c8673014a1cac35d8615110a4c2c2aa949b06220bf40ab93bf063902ce6998bba814b0ef4438886d0ff6033419086df10990276318806326ca0294059809d017e2fb403180f7014a2e3c02985930a2e58ec28a8b890d8603c4aae89a3171503c61ff8409170a031c32a8c67107d027605f8bed00c64d9407b80a5071602745c780530b261ee45c185170c9e58ecaa78223017603c4b2481bd07f60ffc5c28b8b018e1954af540f186b6007c0ef81470c9a0afc23d83f904fa344a04ed3650736027205fc9bf26ca018c05280b380a64db42c9409d80a6164a03fd64d0979018e8bf8a5e80a702ec0298063057601fca7f963b002201d40529365023a0dc409894d52a7501fe11183fd0176018c15d8053067e0dc40b280a526d212f49b280bb057e077c05f8011003e088c1ca80512a960fe403f96710a1501fe03a8817171e26fc5c48cb70ebe327c28a90051ff20964836406380a6004403a833f0446018c05c8a8b03c24d9431882451a1e205c65b406380a6088c05d827d050208f4120801106c6326424886c30756018c14b81e30be60fdc27a4063a8be0b0421040538022088c05d83c906ba0d5c3b58053052211240318ca904fa)) (q (ReplayFast.packedGroup 6 0x3f6410880b10206288204cc0992d41042607a806f1e9602fc07fcf4b259a1c1494440bf831a010a040c707038d01be07a8121010202fc210804f017e086c0ce8dc90c2e04cc084806f0d0e010c07f939b01a103fe2768a0480df013c096897b0c1601bc07f86210c2e084c3d6824d283e06e418641098c1601bc02780bf0436067430b81330c42084c0d2819b2ab6058c084824d1992064499d868706ba04d2084d55b1b922db4343804300221de405d81f50f26042406e89cc826704c44148133044a090c21094b30c161eb49c9824c833b02fc0ce86d9162212b42f8828a844b06a4701419d833a02fc1fb8dee843702fc0098e4f037f1b640b0c28b162102fe6548051017e06fc8ae40bf99521b6402180bf0c6619e461040bf9952014410d8161017d0846267829b1e964b1a0b0c61702c2084414d421b8b5e1a4c10d82f70612185c93240bf995202fc10dc05122be44d40b0814d06d902fe2ed8ca900a2346c0e480bf0202086c77e93532075086e2ed82158f96221c5e5841724b907262ed8d168103048407a80810392085430b91a3099e185c8d18693002646a48d38621234a010c73b86790d1d08560408617044a456434984cf0436457c10a85db0bfa010c8c286110c42222c8ad88831ced089610a86170436010c3438621053601fc33c822526aa211483642258d620c04923421b8102004c0e442158102457410a8013037d08569668621259234dc234906a8423013c46941c98db20a1458841bfa4d206de36c8b9c824303d471d82ae81eb010c11181bf024209fc7e781b7254617bc0e48043044606fc090827f036e4a8c009925301ea26120e4c0dd045a414a07ace4f01e9048610881210222010c11181b72546004c1458073039201d492981bf017601545dd8215298e29dc11e80d6842b273454b8224842306dc95181dd80261b62090c043036e4a8c00981bf017608440ee81210d1a018a0eed2a30026494c1118a77047a0772108c211036e4a8c0098ee112fd084695081b72546004c929914d21be16cc3e78801060e010c111825304220f243468354842307240db92a300aa081a0eec68d030907260db92a30026494c0ee8011036e192495141bf8086088c0db92a3002631ca0dbc63300864a840c6c687034d06262cd81bf0b39060606282cd1a4105ae0098d4903c2323a0b0c6d9017e2db20abc4df2165034606882228297000c9ab414186ea052a09ac129008503ee584804281eb3f3c0a790de819319ec08e406780ce0632051c1fd0d2d02163ad85550f7d01c61ae81c8802701c42f6801300221ff4064801f02c25954a6381210c96021406b804306ea06dc204930c810b01c404285ed019219840098011014603d41b1894f047a07440ef80cb12364dbc07d87e1042a50ca07ac8eb01910216b3c80c8802703240a0801301ea531a009c0710282014406485ed0146004c1438085010e35241da8075003e00341cb816b070d004e038814101f6032405c801f01460a040ab801304221ee40c080751372261405a89ce8027032405181572caa0a04038814101f6467426880b90bda007c6a487fd0026062410d8421026a577210dc3b5029506261fc8af909d60b242104013828228fc03885ed1a9203240ab965501f6134402894470b0205a40098251054a12041ba8d7082af01c40a080c90bda4de20a0c0c90ece4e2434580bb008604f602a83748193028c02a80c9008604a4068c35d03d903260388051058e17b400f8055014612f432482351ef2189417780d109020edc0648286825f12f420482ee821324547fc40a380aa05ec084812f014601c44d7865f15ce004409094c709a2147c302895706cd042608480070a7504be17680a380e217b409780a3027a12f40ab8158827b04bc0a08ae7298e13141da412f80e217b400f8631028204f41db8045031204bc1ba41418cbe0dd209ec0b90c6204f411194c70d16089c3b3850f25ea406209ec6b50213042403894ff09a204d62408374821301c41638910820f0e4c37687b8816b0e7c16e40918ec20b540a08349016a20441e8813d03f60ee4062810906de024205ac0c50ec20b5424b879f0fca226c43380b50dde1a0431c81348123050408387a1113e0242083c49702aa219a048c3b903f6031409e8141069e086c083809105aa1f8c05a84970ec233bc37786810c720a4c2fe93130fb5086e3b082d5092e1e6440588971dce0f4437782c5015e0e8465c4141892e03143b08cef0cae07ec16a894d11420ab42be9577192a203c40586390ff61f8c05a85fd026a1854a9888850282232a108c51b076907b6029940a83cf088c7b583031f39046e08d8eb283ab14fc1c5947a8037004c00d824714fd06de2de85cd0c4e27aa044c0410112148c46f41a78cf204720cec6d91621066647888e8831b064446f41498cae1aca03fca5f029201fcab54149974606345118bbf029206740cc817513960a5405c811d000e3d5a0a4c149161e06760cc8bc10ac205d452f811d0db2272c1ae829516d61ee40c58b8e8293052452f4199833201fc675419980ea2efcabd818c832b158469c407f94be01fc0c6c11d02bf18c4021407f80fe556c5d1807f29064c245e0414980f2272a03fc11d00ea07b40af8bc1031a2e3c39b8eb310261eec0a48b77069201fc5d189cb0abe01d414a934080ff) (q (ReplayFast.packedGroup 6 0x3f1404c8fc1012611647e6409380263ed422d845708863d747e48fc32d06024a04ccfc5013201b47e6409980423f1422e8461088e3f247ae8fc300d23f1c34984cf1a363ed47e2802100263f3404c845d088e3f247e1809b03425a840bc40998fee3e82049c219067e03e2043c86d1a79020e2b8852c80cb07c4146811b073a1154706405d82ce334202cd25b01924782019d2f1023900ae015843a80434a24010800d24ea0164010800d24ea4a2422c92950886002494082ed28e100860199147251201340109295002603cc599927500ba115c221929125025a0c427817880bb01349448021252a03cc02c9274804318cc02680208067013402e9289006601b4016929480674a2402e806d001a3f2c032924d024a05e40a7803323f501b600480f280bb4a2493a90d900ba4a52032d28900264a54028845924e90176ae7805988b64132019c8f901c62652013c15102f1008647c807e80030004013903a800300840008ff900b2094c184803280b3088c810400180420fcc0008422809b0024343400182f60a0c0008380806b09f43ef4001804e40ec0008ff90612008402182690067239c8354001804e40ec0aa8f610042137c45a90050086097483586d90bfa372c073888500024c2cab4823a804f009c12980071ec241ac13c8042804f009c7fc803329f63d82019c02107e61f02013c1430043414c0288ff920d6414c0138fe700420484019801320760c1c738905b2a9205ea019d06d017e41aa013d05300a201bc823802720760c1401a81211ff21ab42d782f720d5009e01a9053024201bc04c906d0bc2411c0138ff9061e08743e78883016e185c8334027806a048482985f10f2241ac80286170ba2419c4458693099e0412012c0090c910086088805100650026004813d00410026004865f15de1a2c3b384d10831008600986d90042002400f804315ce088c31e878d010e106402a876701ae1ff451f85ed07d6032c02e40218026323c084841f00130084008800900aa0094a85876d2619009651f801300120092010c0090026009c51f8021004b507c01284148043009c3fe8a3f00120154010801f0026542c4b6876d233a013420b80590bde03fc2cf8041000e081c09886d500ca147cadf8d2680cb007c0b68479086610fc4a786f080b30024013804d082e2b9ca85876d0042004c4b680b90c96189c28f81df00b2088c227405980aa004c3de80a519562bb412a404d802601646474027a9fa0024009865f1182507c012c0651659002602a84090012190431f87af06ea010a004c409002625f402a8021004a009c05c858102d200242cf87fd00263db44b6806d14920b4c026897310460e0a036c601062a412a026ca4905a6306c4b9400980aa05a42c080b90ffa008400f85ef27a6192c313806d001225cc026809280db004c18a904b12da2922013c025081e0154010801f004e17bc6ba93d31a921894325862700da06d4053842319fe15e43ff8e8280db393c013c021002625f42cf802100262bc44be80250812104402a8f6d1a56007c12a8423091e2bb40778236804b10240098055004200947278082804b10240138e4300aa009420b806d0afe3272036c40900260154010806d0bde020e1ba825480db00940038d49004a105c26580550026094c043806d1aea2dfc0a68327151101b600f80210812009c72180a715ce1422012c0270ffa3aa40b5806d0846020c01283f90cb5020e010801300aa10244b6840f1d52082c041819912fa0614081408394a20dd40414103aaae04ba036c0210812009c02a857f01720502013c40f0026007c25980271d5205ac32586270a7a075c0ec82411659009e20b84f88043040c0918055082e00843b3871703c218f49c4804319a6123a010c123010e007c009806d0042009c4be8133026a04342a34135802635d414241338246021c0998209017104ce3fe8021026a004c01388f312fa29dc0994135803e004c3ba83850bde0a12099c01300da048c20b87bc821b35242f780fe804b2b9c0124027947e01b40918087082e019420a88c10902147ca6381d103be097c01340a594ee1ef2013c0130f2a035c2274021947e01b40918087082e019400f801315ce008445784150902147c4ba8d2704ae0eb2010c12304fe2b9c8ce806d010e094c00f80210a12102420b80550996009c4bd8908804f004c0a6802680431024009812304fe2b9c8ce8a3f0ffa01b4043841700aa0194129801f004207a44ba898703b60294263951102e252a40a68c39004f0dd4544402195ce467400f86610266250c010802701de12fc0868579031e00245b140218042032c26384ff124104ce5478cff1c121112097c083155229944648aac8247108c084c01309cd040e0038013191d03fe142826281e70154009812f0db233da058d5b507c102ae0018954811f0bec3dc4081a242488c0d090ac80c30184ab64035806a01bc04c808f01020a2204cc0131c9e0952049c1030d5e4faa047c081251500d603780f5024213c408493d31e964a2c07f915f006a4adc03492c7099e1a4c18781c8806b3d2c8af928b01fe13c4027808f239600d4055906c806b024c2788f4b0069023e07f8f4b22be4a2c278809920da023c01ac5df1dfa1f2c44387d10f2e00d4794804f0e021bf41878bcb01e6169495785af0bee17e420b88430246) (ReplayFast.packedGroup 6 0xf40238051114d011e01e804727d213f2023c6d900aa58ac026822314764d7c5b8940a807b013431880551a6e00f4023806e807b013431883f300dd00ee008803b007a288c02d80610032015c0bf946300f60144278809e80f7004402b80090172011c026863101e9016e026805b009a01ec0288a230012004405c80570c6209d4185962a80f7013451180610c62229c02bc04d00ad0186026805b9446057a02bc0d1025100f607d80550f0600f402b804d03d9015e02680550f06057a01ec0fb00225a0401e804915c63a4c03d4049809a2fb201ec04d17da35fa01dc56b0dd600ec36580090e4100ee02a85b705e200ec259930c80771bac2b5957d0a7205140e6876b26fa004c4af403980aa002a01bc04d013100c610c87d6801700c47d5803b2412002c20b920c801700ec9049223007217ec01b84cb09e213bc910921f0d26002c2cb8042801714041688519001633cc42b4037809a0ffc0218037244213742cb807f092e130c0c48a14806f00c47d592230bf600dc89080390082001ca53951104a61f5c17b403b806e448401e80311f56137c01d9175000e094c91185fd049100ee26f8037224200c47d58ca923da1bcc31b403780623eac45a917500623eac0288039024a40a4904803729f647b405e805109be4822018c03100920144018c07300c200e401880ab037d00c681480312442117c02140318062013401c84f10086264406f8069243e133c03f8a1909262e8462185d2807300ec01c80311f5500ee028912100723eac8568057244500e685692230076105c90685fb00b647b401c80512241016e003825329f6020201dd0ad2412138401d403980721b9201dd0ad0076001c129805b23da30c4890827f22ea02f6073922280b7001c12994fb0cda4482018d209009244842f5805b215a2c6c41087d3224217ac01880732c16087a02dd2090092448478488210fa608848f680ab1825012602481251825012602690ad241213840a8804318260f14024946f00b6295c4ca955b0926264a02dc04d01f2010a02cc38b01f61ee2019c03300aa013402c80f48067014405b8033017a02dc00380b70066111c02d84612072013436c8417017228440ad94be80b700cc2a580ed04a602dc20b804d01fe4e6c36c8a2f1422315c24580f12a9a2fec502802d1866118444290370efa101445b831700b6039207fc6d9297d03b633b867b23d502f60909269226a02f4037841724ba17ec20582f6817b44d406a92690bb2558c10a92688067015493591ed009a00ca05bcfbb016e3edc0368fbf088e16b42a58fb8816f02dc02a8fbe816f11647dd405d876a01741d6409580aa2d9a041c557015e02544b3406b869e0f240ba806b01fe07aa035c17507920154041834f03e21dbc05b806b0db102de08a817504b214fc2b280b702ba061c63287b5139e20344a683cd0c7a01fa05bcbb701da271a035c175002603fc04183b5032e1dbc08a825903de0cfcb2281d100d60f3440987bb016e02f42a68186816f05d43b7801301fe020c1da81972c8a0744035897b2946237c00982010c2e013cb1980b6817b05d41da801303a62eda035c17512f60ed40098223017618f405e806b0a5e028c15f854900fe164c25a827d190a0b542a789c681071dbc04140ff8ede05d412c80130262065c1da852d0a7e041431e80ff2c7504160ba8259031605bc07fc0ff0207013403f40ff80ea045c2ae84cb03de0cfc0848103207e204c28985170f764d0407f82951a1e04140be89c4821307bc084851317120aac5c8410980ea045c2ae8013067e40fc40985170f764d040c382951a1e16dc4e341058cde01d408b855d099607bc19f8103207e204c28987bb2682061c0f18295138a271c4e089cf0d861bd424481f316c23fac3b78d0e820702e40098cb7079604fc82740ff80ea045c2ae81ef268203fca0b8295137903fe5298b7b022e505207dc05510f903e624b807e81e72b6c51940ef962a277a071c35b039501962a6806481af013407d40c9892606ba053c24b1c55028e5498222812f1b64130405580aa002601280110012077431880b903c6000204ac1c10145022649c86d7069e0d144fc4029a9aa00a4855406b8032504202fc1010295011e00c962b0f1e06a4832897b294e518c09684cb0846022402682530db218dc107827f0b72550418d40299412010a00ecb691a622d1a001c04d0006088c00e80031f2a007402f80b9008e1cf439d80030326067c1b18029047a05140ef94c5026d017e023801d00061dbc0944047803a000c05c81ab28d204a200ec003017206ac009822306ba093ca9581ec8007000c05c81ab00260072001cd3b008e013405c819f035616740218003082e017c25e8413014d011e05c819f0326011c143806b04a606ac001804b196a004400987e11a32097c04a95e3012e4b5c2dd808104a2518409c4097808e02e40cf804b04be578c0d580972af60af204bc0470172067c025825f2bc63464143801308425774021945f05e5011e02680c9008e096c05c8193033e089c035822700961f8468c825f012a0ca404b4047817206ac02340c9817206ac701804d017206ac0018cb50022004c02181590546018200fc01f047d02fe00f810e816f007c3a340a7803e0f1a052c6770059024e211809300a23e0204dc04d161d026633b807e8127)))) (q (q (ReplayFast.packedGroup 6 0x14012822300a7020400540378156255469b93da8003040c0008053006d01860ca889f1176521a01bca5d14a600dc530405380a6261416a8061000a0432030c00114b9014e000863b14ba00145314001930a1654000806500fa018406e806300a6088c6058b711476021a030c595001201840838a6280fb261400081fd1496195c16686190022298a032c001130a07f424b88e300c2298c5fa863b03060dcc438886f1496214c3fd883708da11ac212806508de12141ff840914b201f40428619038a030406185e70e62194c328850312f2036c044407d80c6088c9b48c0d181608bc5278a3b2ae101964c2849703fa0184531818310da20ec5fa875f14aa031c67688cf07b901860088001930a125c14a80b9000101661cd88c880570e6c00dc01b00fa015400d83c9000a039c030401b80362db200ec35d0db1006e00d8b5f0ee229345b496630471006e3bd8b6300122db400d801d0a0a0bc46cc401d803614fc1e48b6d149a1dec5b18b690a2a02545b287ef1c0a01b437a83ac80370f2408189b905aa01945b68a4d00561dec5b18b691dc6343400e8059067e00444488b4717061b1400d823d15020ba4047812b29a6085a047cb69149a0f2408189b905aa01945b6802b003a2d1c68688910d8a0cfc9cb81cf1dc60164008808f071606b4054815512f100ae5b4810300ca0f241198b0718da14fc3bd8b63001229345b6867f0a2a2d9c1af8b652a3e1fba00ecb69020601945af81ff2cfe21b43f18657054a299c7c48ed10bb234344dc801d030200ac462406d8d860364259843700da4bbcace862c81130f9c044842f106a20b441988190f8a12941fa4089895220641fa84a309424f8a043c117016d01b625983fb03ae14da032c49716da021c4f680df000a00dc8b98c4313ee2d7c29f8565133a07bc4cf89f101a618ec03686e100ca28044e88223011219ac071408781be2624069817d0a2627ba03ed39b16bd01b6152803714ce001402a806d092e041c4fb406d806e001403e806d1886267a036c2a5006e299c02a8107018a00dc5af8761000a29e46778b21027630141a4820d055a03ac036817d183101f601b8b5f000a195c03e80c51456528431d80af18862b6203ec98913ee07dc31d814880db18ec0488c2280c303c40054037840a1ddc9be835d0446004c00280610015003e15f80d0800b001401c8a23290604c49cd80f300aa535407f40058846520c05c8769261e07449cd9483144604c402a80050f8e0a043448114800b045c04b805500da10b400586b9001e57f4002828f240e00dc84f4005814241e46d3911f222a054c9d48e25285e00142d78691103a1c0c22c89f310ba01f4043852080db01b404b81190db2045c02a91850132054c842908108b24222036c09702321b6408b8055230a01b404c8153210a422422380e1017a420c0538fdc823306dc08bc11700e600cc1dd8142822f01cc0198055012e311489d4097812e53ec36c803d16d9025ea7d86d900a2045c08c9453009257f46698d45294e025a08cd4fb0551045ea7d86d9174903d60238102811703d45929207008f19f402340898116125c044403f807e2a62084c0b90211045601c8c128223004401d8130819b043c00480cc821f310c0088bc2821b009400540cd80160044066410980720802083c63b001501360268128820b01340d340ff809a0472031c04d00c5014e0268052813b013404e40fd809a164a07cc04d145903ce026811881e301342ea40ed809a322a051c04d0145039e026936481cb013416540df809a241a069c04d1365022e026808a81a301347ca40cd809a1cba05fc04d2c7502f602694be814b01345ef409f809a29b204cc04d155501fe0268bfa80db0134517406b809a2782034c04d17f9016e0098c128073016c01c404b80963f7a02dc04d003e01fc052804280971184021401f809a003c009800b0086007c00184bd0172310c008804b02061c1496e404b809a03ca00fc04d0086003c028805b120e014400180b90156012c05393b51886556c0be843128a212042c1873d264a11f405f84171b260da2007c00f0db2015400f800a806f09c40d0400f806e010c20b8055001611844c8845d204a01a40074037806e086436c806a808f19dc00540378086011c0368037001501ae0468160808f014488f401f809a0594397400fa046003c8134019803e01d41cf80190e6600f40984019809a006402b93b50b26041c38d40198af600640a3401f809a004404c806b044602ec02393db25c6051c7ca8b8302020064327801e808f013404c806b0736004402393b504063a7c7ca808f170606b40d9864f003215cc04081bb2a2203f429a80d31759011e0268047044502660268011013215442c993b500a64f6a04cc00b0e6600f418787d71fde544402780cc80d71c14005403d807a4e6c026809900fe00f401d805500c6164c31d8bed2af6016405c83b500ea413c0358cb6813300ec0268055001601fc31d89cf092e010a040c04d25a501ee233811280c301341ac835d0462322a02dc00301561cca01ec04d0c6200f402b8042808f04a40298c0b281500f6026803d0c62011c028840a808f1b640268631007a102c023803d007601241ed83d927b61cec0e78d4714524c32023c04d008d00f6026803d008f00ec02a800b0db21cba01ec04d0c62) (ReplayFast.packedGroup 6 0xc3c0194019800a086402d800a802f00342118003002e004c00d800d0432006406880571f2e18840414019800a0fcc10c800b0226118403740178006006c00b82ff002600a200bc103002600140068019002e19e47ce40198026009c00c815100c5009e0029099003f05440004019800a42ec08f8fe0802f00140068f76800b00140068219002e0064002c00500820864006828b003e4ed4011c0570071007e0028219001a0a2c00d896b03ca0a1c1eb83d5056e0e9401e8022800b0014016804506bd00660228064800b001410c800d0516006c00c805f008217a400f800d04320c3c049802704ce1a8200cc041043200341458013000a040c00d801900420174027804a80bb1ccc33c8a74800b0864006828b00ba000c002405d80820864006828b050e0c8c0278101034601845128172800b0864006828b00360a1c191801304a63d4404087c90fb20514034836b00d6015c002805d01fa1aa405f406b80160c4c84a8cb91fbd01a61bc893680cf19e404d406584620162030d2f90b8e54fc1288f3f00cd0116191806080830034211402d801a086400bc08d00b100360068041005a005c00d821901564b7a020c02d002e006c10c92df0062004c00c8021006704141809230805b00340208064801b005c00d83bb061e00340348b550cd9005e00d80730612021c001801700660fcc037806b005a005c019804500aa18a400d406b8066005c1f9806f00aa03d2022c04500cb006c025c03d2a2100ce019803f8006015400d804b007e040a025c0550036002c189804a807f0c4ca6a4033802e006c03983f3061200ca014c0290205005e1dd803f0082005c33684cb294e121a00bc017023232a4001801b060201aa02dc07b154500fe00b801b0776019200bc3bb0286005c07f80550115005e00d83bb00e6086400b80412a22132c3368309010e32a4055916f1ac2211480d4017802e000c02d801780aa002c00d83bb00e6021c03683070cda119cb1c8fdf007e005a036c01b00e600cc183909e80cb0864032406ba46a40b4422917a80d30864239406582ae19b4859400f8176003a00ac01516fd01861138058804f009c049405980aa088c032800501590046008939b00b100ae0a88086802300ac5a68a4b16ae00445828b5300e214545a84059969a00ae5ab83c900d603ec03c802b00b201845fc957b016201f2030c06100b200ac00d810300f20b540fd806b01f60e6ca44880d112a01a4abd807c80d3332c5f8406180b20044582802b003601e40fd806b01f6015408180612af615b45358bf900da0d3c1cd863b17d2493c1ad8bd115aa56445a5406180b2040c03c82d503f601ac07d83c901625224408889b00fa2fe4030809c80b3040c03c82d503f601ac07d8069093201644a68d0d102614fc43a807715aa040c1d182c317e501de02c806b01f60044582801b020601e416a835b091a2d6202cc0790206126403580fb00360b541a7805914e100ae0818079169e01dc03f855300563b8a03fc06b01f601dc5a7851714e101de03c806b01f6040c03f8a6b188601da03fcb5300362d3c289806b01f60ac43548bee80f301e44ef81ff00d603ec4f28103130a006c16c955880f301ac07d89e500222c141e4876f0276274c00d86a905621b4c5a789db130a1afcabd8be71336564405a808513aa4be40e189dc80d701e403f83c900d501e603c8b4f0716015408180891dc614fc2a9851716ce29c2044c079169e145c4c2407987160f2403c806a810b1584081863b0dc223641a4898480fb040c0fd82d5092e01f4568863b059e06f203ec1030ec20b541e88813092e0b3c69c407980aa040c3b083c9000a2d9c36c853f0aee0cfc00d80f7207e204c43a85c114d6277c0678acc80d72d6408180550c7601f2034c079169601ac5f18069071a006a034c06b169601e40728be3010a2b4403489e516ae5204409887514e2265c28b8b4f191a05dc5f9408580d2279424c838f19b101ae5a586e300f2022403589d7010a0e44064408980f207f404480a5092a060c43c8815013e556400d408983fa2d2c371807901122f54064408987220b541b0407f800a2d4a03ccb570022007458240538012041a008c25300a6094c008807927362fda03cc2530112024403f8a6f00f2088c04a40898b2a002403f82530111025630680cd159d02464f1825300a5023e03c80008113088c083408583fa07e44c2405380222c14012c23106b219fa008c053002200140428103136e009403bca711c3628da012c22300220014012800b010a040c02989b7160a01dc03c88130f42125c31d80e915a102160818011000a088c0878025020d004608182230012002c31d801101f2035a008c22300a626dc0fd8497011203ec1c594891026021407d838b0022088c4db8acd1a7214fc04a4089936e125c008805300122c14111834d01122b34686853f0211022602989b703f61d841118b05069a0f4c40987a1092e29f407780e8810b165400480fb03aa2d9a041d52b00261dbcabc80b2810317a410f407d81a2002a03ac9cf14c601e4589406581da002a029c22300ea0194004805280eb26fc5c8801100fa088c0328075020600240408ae105e22b7c28b8a38810312643af80fb0716020a03acb9101f600441c5807d020601d43af81b080c31d6424b863b0ac2018203ecb8d00cb)) (q (ReplayFast.packedGroup 4 0x14111801b0466005c009800b00ca001c0228019001a044403a87d7002a000a006c0050446001c00c801f0041001600280ff00aa00b4002803f0052003c1b180a30056003405d80550066008c008400f800a00a402a80ff001e00b6028802c801f003c1408422801f013400781d1024d00461438011007100a600286d9009100160028051004500160818005002600a40238042802b06a41da400580360154020801500a2478436c803c80030014000403d89be00f45d240418db24d7a013cc372081008e04b8422802b021c08b80170046009c4a9828b00cd004600a80108007000ca1e403f854a034201cc00315b900ce2dc801080632dc4008402d80064612015c0cb002100a6001911e804f000c89c4023800644ea010c00320f100660018f7a802f000c888400d847a0042002c02b01a9000e00180590036005c002800d043209ac1368f84802f005c0018058802f00140068219103e0c0400d4003801a0864145801b002e000c18780208007000c00d8013002e006400286288033005c00d8301000a047c8184017802e00649da801b000a015c0184019802e004c01180030792177c00d8253000a003410c83af00324e7420f87cd08fe1fac15287e905ae19e455080dd0ce1008e00b803f0c4254ac0114017802e004c00d80050062) (q (ReplayFast.packedGroup 2 0x433f40058006009402c4001800a000400d94b300762f0a002c01d0005000608180090002015c08340018006040c00d80090db200140188c15010e002c06e8001006e009a000cc150001002e0298102800b040c36c810b1775000e00d800500064c0c1118229005e0c0c01493bd2932019402289e68007) (ReplayFast.packedGroup 1 0x49cd8002800300044e68005000600044c2835d0ee22724b3b85151389000600d8001000e0164004808f04460064981822303ce006401a82268013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34146 : (runProg 6 (evenMask 217) (s34146,get4 s34146 0) p34146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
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
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h38 h44 h58 h60 h72 h76 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,Z6921,(R u1 Z3 1)⟩,⟨(R u79 Z787 79),(R Z4853 u72 72),(R Z7523 u88 88),(R u79 Z787 79)⟩,⟨Z1783,(R Z5518 u90 90),Z1783,Z1783⟩,⟨(R u49 Z2610 49),Z6260,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z166 u36 36),Z3773,Z7043,(R Z166 u36 36)⟩,⟨Z1004,(R Z4996 u76 76),(R Z7709 u116 116),Z1004⟩,⟨(R Z2027 u104 104),Z5839,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2884,Z6428,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4127 u22 22) u86 86),(R Z7185 u116 116),(R u65 Z440 65)⟩,⟨(R u58 Z1297 58),(R Z5188 u60 60),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨(R u44 Z2191 44),Z6031,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u58 Z3190 58),(R Z6603 u104 104),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨Z691,(R (R Z4733 u72 72) u76 76),Z7332,Z691⟩,⟨Z1494,(R (R (R Z5361 u22 22) u60 60) u86 86),Z1494,Z1494⟩,⟨(R Z2400 u102 102),Z6140,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3324,Z6753,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R (R Z6952 u88 88) u104 104),(R u65 Z28 65)⟩,⟨Z888,(R (R Z4892 u60 60) u72 72),(R Z7562 u88 88),Z888⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z5574 u90 90),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2719 49),Z6310,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7086 u88 88),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),(R Z5044 u76 76),(R (R Z7751 u104 104) u116 116),(R Z1074 u86 86)⟩,⟨Z2089,Z5859,Z2089,Z2089⟩,⟨(R u113 Z2958 113),Z6488,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z482,(R (R Z4282 u22 22) u86 86),(R Z7213 u88 88),Z482⟩,⟨Z1366,(R Z5234 u90 90),Z1366,Z1366⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u60 60),Z6054,(R (R u44 (R Z2268 u36 36) 44) u60 60),(R (R u44 (R Z2268 u36 36) 44) u60 60)⟩,⟨(R Z3228 u122 122),(R Z6640 u104 104),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z712,(R Z4761 u72 72),Z7375,Z712⟩,⟨(R Z1525 u22 22),(R (R Z5399 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2504 u104 104),Z6172,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3397,(R Z6795 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z6980,(R u65 Z63 65)⟩,⟨Z950,(R (R (R Z4921 u22 22) u76 76) u86 86),(R Z7612 u104 104),Z950⟩,⟨Z1923,Z5725,Z1923,Z1923⟩,⟨Z2790,(R Z6364 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z302 15),Z3881,Z7109,(R u15 Z302 15)⟩,⟨Z1181,(R (R Z5083 u22 22) u86 86),(R Z7815 u116 116),Z1181⟩,⟨Z2130,Z5963,Z2130,Z2130⟩,⟨(R u127 Z3049 127),Z6539,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4410 u90 90),(R Z7241 u104 104),(R u79 Z550 79)⟩,⟨Z1395,Z5309,Z1395,Z1395⟩,⟨(R u38 Z2350 38),Z6079,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3252 127),(R Z6691 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4791 u22 22) u72 72) u86 86),Z7451,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5416 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z6198,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z6829,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3732,Z7012,(R u65 Z116 65)⟩,⟨Z977,(R (R (R (R Z4950 u22 22) u60 60) u76 76) u86 86),Z7663,Z977⟩,⟨(R u38 Z1940 38),(R Z5821 u60 60),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2841 127),(R Z6395 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z369,(R Z4039 u72 72),Z7131,Z369⟩,⟨Z1248,Z5143,Z1248,Z1248⟩,⟨(R u44 Z2151 44),Z5998,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3127 63),Z6572,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4634,Z7281,(R u15 Z634 15)⟩,⟨(R Z1442 u90 90),(R (R (R Z5332 u22 22) u86 86) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u38 Z2368 38),Z6112,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3273 63),(R Z6724 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4810 u72 72),(R Z7502 u88 88),(R u79 Z752 79)⟩,⟨(R Z1657 u88 88),(R Z5462 u60 60),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6226,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3525,Z6888,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,Z6930,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4876 u72 72),(R Z7529 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5525 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2635 113),Z6272,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3795,Z7051,(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5007 u76 76),(R (R Z7715 u104 104) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u38 Z2033 38),(R Z5845 u60 60),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6442,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z449 65),Z4194,Z7192,(R u65 Z449 65)⟩,⟨(R u58 Z1303 58),(R (R Z5197 u22 22) u86 86),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨(R Z2236 u108 108),Z6036,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3201,Z6608,Z3201,Z3201⟩⟩,⟨⟨Z695,(R (R (R Z4737 u72 72) u76 76) u90 90),Z7345,Z695⟩,⟨Z1499,(R (R Z5367 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6146,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3335,(R Z6765 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R Z6957 u88 88),Z35⟩,⟨(R (R Z912 u86 86) u90 90),(R Z4898 u72 72),Z7574,(R (R Z912 u86 86) u90 90)⟩,⟨(R u38 Z1874 38),Z5605,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2733 113),Z6316,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3848,(R Z7091 u88 88),Z247⟩,⟨Z1141,(R (R Z5052 u60 60) u76 76),(R Z7766 u116 116),Z1141⟩,⟨Z2102,Z5865,Z2102,Z2102⟩,⟨(R u58 Z2984 58),Z6498,(R u58 Z2984 58),(R u58 Z2984 58)⟩⟩,⟨⟨Z492,(R (R Z4298 u22 22) u86 86),Z7219,Z492⟩,⟨Z1375,Z5260,Z1375,Z1375⟩,⟨Z2319,Z6060,Z2319,Z2319⟩,⟨(R u63 Z3235 63),(R Z6645 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z716,(R (R (R Z4768 u22 22) u72 72) u86 86),(R Z7381 u104 104),Z716⟩,⟨Z1542,(R (R Z5404 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u49 Z2511 49),(R Z6178 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,(R (R Z6803 u88 88) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3699,Z6986,(R u65 Z67 65)⟩,⟨Z964,(R (R Z4935 u60 60) u76 76),(R Z7630 u116 116),Z964⟩,⟨(R u38 Z1928 38),Z5735,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6371 u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3982 u72 72),Z7114,(R u15 Z320 15)⟩,⟨Z1190,(R (R Z5087 u22 22) u86 86),(R (R Z7827 u104 104) u116 116),Z1190⟩,⟨Z2135,Z5970,Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6547,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4458,Z7246,(R u79 Z557 79)⟩,⟨Z1400,(R (R Z5314 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2355,(R Z6090 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3256 127),Z6696,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4795 u22 22) u72 72) u86 86),(R (R Z7471 u104 104) u116 116),(R u15 Z739 15)⟩,⟨Z1606,(R Z5420 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z6204,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z6835,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R Z7018 u104 104),(R u65 Z127 65)⟩,⟨Z981,(R Z4961 u76 76),(R (R Z7670 u104 104) u116 116),Z981⟩,⟨(R u38 Z1944 38),Z5825,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2850 127),Z6408,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z376,(R (R Z4066 u76 76) u90 90),Z7150,Z376⟩,⟨Z1274,Z5166,Z1274,Z1274⟩,⟨(R u58 Z2156 58),Z6007,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u127 Z3152 127),Z6578,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4646,(R Z7307 u88 88),(R u79 Z648 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R (R Z5336 u22 22) u86 86) u90 90),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2378,Z6120,Z2378,Z2378⟩,⟨(R u127 Z3293 127),Z6731,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4815 u72 72) u90 90),(R Z7508 u88 88),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6236,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3546,(R Z6898 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z6943 u116 116),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4881 u60 60) u72 72),(R Z7542 u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1800 100),(R (R Z5540 u60 60) u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2669 u60 60),Z6286,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R Z7065 u116 116),(R u1 Z211 1)⟩,⟨(R Z1046 u22 22),(R Z5030 u76 76),(R Z7727 u116 116),(R Z1046 u22 22)⟩,⟨Z2040,(R Z5850 u60 60),Z2040,Z2040⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6456,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨Z459,Z4210,(R Z7203 u88 88),Z459⟩,⟨(R u58 Z1307 58),(R (R (R Z5206 u22 22) u60 60) u86 86),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨(R u44 Z2243 44),Z6043,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3217,(R Z6619 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z703,(R (R Z4745 u72 72) u76 76),(R Z7350 u116 116),Z703⟩,⟨Z1504,(R (R (R Z5371 u22 22) u60 60) u86 86),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6155,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,(R Z6772 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z6968 u116 116),(R u1 Z39 1)⟩,⟨Z922,(R Z4902 u72 72),Z7586,Z922⟩,⟨Z1911,Z5640,Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z6350 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3866,Z7096,(R Z268 u22 22)⟩,⟨Z1155,(R (R Z5073 u22 22) u86 86),(R Z7794 u116 116),Z1155⟩,⟨Z2108,Z5879,Z2108,Z2108⟩,⟨(R (R u58 Z2989 58) u60 60),Z6512,(R (R u58 Z2989 58) u60 60),(R (R u58 Z2989 58) u60 60)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R (R Z4306 u22 22) u60 60) u86 86),Z7225,(R (R Z508 u76 76) u90 90)⟩,⟨Z1382,(R Z5290 u60 60),Z1382,Z1382⟩,⟨Z2329,Z6066,Z2329,Z2329⟩,⟨(R u63 Z3241 63),Z6660,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,(R Z4780 u72 72),Z7411,Z720⟩,⟨(R Z1550 u86 86),(R (R Z5408 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2516 49),Z6184,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3434,(R Z6815 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,Z6993,(R u65 Z71 65)⟩,⟨Z969,(R (R (R Z4940 u22 22) u76 76) u86 86),Z7644,Z969⟩,⟨(R u38 Z1932 38),(R Z5741 u60 60),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2808 63),(R (R Z6375 u88 88) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4002 u72 72),Z7120,(R u79 Z344 79)⟩,⟨Z1200,Z5101,(R Z7849 u116 116),Z1200⟩,⟨(R u44 Z2140 44),Z5978,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3068,(R Z6558 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u44 Z580 44),Z4498,Z7255,(R u44 Z580 44)⟩,⟨Z1408,(R (R Z5321 u22 22) u86 86),Z1408,Z1408⟩,⟨(R u38 Z2359 38),Z6095,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3260 127),Z6713,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4799 u72 72) u90 90),(R Z7490 u88 88),(R u79 Z744 79)⟩,⟨Z1630,Z5439,Z1630,Z1630⟩,⟨(R u113 Z2537 113),Z6210,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R Z6845 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3760,Z7025,Z139⟩,⟨Z985,(R Z4965 u76 76),Z7689,Z985⟩,⟨Z1978,Z5829,Z1978,Z1978⟩,⟨Z2860,Z6414,Z2860,Z2860⟩⟩,⟨⟨Z406,(R Z4075 u76 76),Z7159,Z406⟩,⟨(R Z1286 u90 90),Z5174,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2180,Z6016,Z2180,Z2180⟩,⟨(R u127 Z3163 127),Z6587,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4665 u60 60),(R (R Z7313 u88 88) u104 104),(R u79 Z659 79)⟩,⟨Z1464,(R (R Z5341 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2386,Z6130,Z2386,Z2386⟩,⟨(R u127 Z3297 127),Z6737,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4821 u72 72) u90 90),(R Z7513 u88 88),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5499,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),Z6244,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3555,Z6904,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z6948 u88 88),(R u65 Z22 65)⟩,⟨Z864,(R (R Z4887 u60 60) u72 72),(R (R (R Z7549 u88 88) u104 104) u116 116),Z864⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z5565 u90 90),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2673 u36 36) u60 60),Z6300,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R Z7082 u88 88),(R u65 Z226 65)⟩,⟨Z1065,(R (R Z5034 u60 60) u76 76),Z7744,Z1065⟩,⟨Z2050,(R Z5855 u60 60),Z2050,Z2050⟩,⟨(R u113 Z2952 113),(R Z6466 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z475,(R (R (R Z4258 u22 22) u86 86) u90 90),(R Z7207 u88 88),Z475⟩,⟨Z1355,(R Z5220 u60 60),Z1355,Z1355⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u60 60),(R Z6048 u88 88),(R (R u44 (R Z2263 u36 36) 44) u60 60),(R (R u44 (R Z2263 u36 36) 44) u60 60)⟩,⟨(R Z3224 u122 122),Z6624,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z708,(R (R (R Z4752 u22 22) u72 72) u86 86),(R Z7359 u116 116),Z708⟩,⟨Z1512,(R (R Z5394 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2478,(R Z6160 u116 116),Z2478,Z2478⟩,⟨Z3392,(R Z6790 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,Z6974,(R u1 Z43 1)⟩,⟨Z940,(R Z4910 u76 76),(R Z7598 u104 104),Z940⟩,⟨(R Z1918 u102 102),Z5662,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2765 38),(R Z6359 u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3875,(R Z7104 u116 116),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5077 u22 22) u86 86),(R Z7805 u116 116),(R Z1176 u88 88)⟩,⟨Z2115,Z5958,Z2115,Z2115⟩,⟨(R u63 Z3031 63),Z6534,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,Z4358,(R Z7235 u116 116),Z512⟩,⟨Z1390,(R Z5305 u60 60),Z1390,Z1390⟩,⟨Z2344,Z6071,Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z6666,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z4785 u22 22) u72 72) u86 86) u90 90),Z7436,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5412 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6192,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,Z6821,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,Z6999,(R u1 Z92 1)⟩,⟨Z973,(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z7649 u116 116),Z973⟩,⟨(R u38 Z1936 38),Z5817,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2826 63),(R Z6387 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z359,(R Z4024 u72 72),(R Z7125 u116 116),Z359⟩,⟨(R Z1204 u22 22),(R Z5114 u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u58 Z2146 58),Z5990,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6563,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z618,Z4538,(R Z7272 u104 104),Z618⟩,⟨Z1427,(R (R Z5326 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2364,Z6104,Z2364,Z2364⟩,⟨(R u63 Z3266 63),Z6718,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4806 u72 72),(R Z7497 u88 88),(R u79 Z748 79)⟩,⟨(R Z1653 u88 88),Z5457,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2542 49),Z6219,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R Z6867 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3764,(R Z7039 u88 88),Z158⟩,⟨Z989,(R (R Z4978 u76 76) u90 90),(R Z7698 u104 104),Z989⟩,⟨Z2016,(R Z5833 u60 60),Z2016,Z2016⟩,⟨Z2872,Z6420,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),(R Z4097 u76 76),Z7176,(R u1 Z415 1)⟩,⟨(R u58 Z1292 58),Z5179,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6022,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u58 Z3182 58),Z6594,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨Z682,(R Z4685 u60 60),Z7321,Z682⟩,⟨Z1478,(R (R (R Z5350 u22 22) u60 60) u86 86),Z1478,Z1478⟩,⟨(R Z2395 u102 102),Z6135,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3316,Z6748,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z765 15),(R Z4827 u72 72),(R Z7518 u88 88),(R u15 Z765 15)⟩,⟨(R u100 Z1753 100),Z5505,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2596 49),Z6252,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3572,(R Z6910 u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z6922,(R u1 Z4 1)⟩,⟨(R u79 Z788 79),(R Z4855 u72 72),(R (R Z7524 u88 88) u104 104),(R u79 Z788 79)⟩,⟨(R Z1786 u36 36),(R (R Z5519 u60 60) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),Z6264,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3774,Z7045,(R Z167 u36 36)⟩,⟨Z1010,(R (R Z5000 u60 60) u76 76),Z7710,Z1010⟩,⟨(R Z2028 u104 104),Z5840,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6434,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4158,Z7186,(R u65 Z441 65)⟩,⟨(R u58 Z1298 58),Z5189,(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2215,Z6032,Z2215,Z2215⟩,⟨(R u58 Z3194 58),(R Z6604 u104 104),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z692,(R (R Z4734 u72 72) u76 76),(R Z7340 u116 116),Z692⟩,⟨Z1495,(R (R Z5362 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2401,(R Z6142 u104 104),Z2401,Z2401⟩,⟨Z3325,(R Z6757 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R Z6953 u88 88),(R u65 Z29 65)⟩,⟨(R Z889 u22 22),(R Z4893 u72 72),(R (R Z7564 u88 88) u116 116),(R Z889 u22 22)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z5576 u90 90),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R u113 Z2727 113),Z6311,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R Z7087 u88 88),(R u65 Z238 65)⟩,⟨Z1075,(R (R Z5045 u60 60) u76 76),(R Z7752 u104 104),Z1075⟩,⟨Z2090,(R Z5860 u60 60),Z2090,Z2090⟩,⟨(R Z2961 u122 122),Z6494,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z483,(R (R Z4286 u22 22) u86 86),Z7215,Z483⟩,⟨Z1369,Z5239,Z1369,Z1369⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨(R Z3229 u122 122),(R (R Z6642 u104 104) u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z713,(R Z4762 u72 72),(R Z7377 u104 104),Z713⟩,⟨Z1529,(R (R Z5400 u22 22) u86 86),Z1529,Z1529⟩,⟨(R (R Z2505 u104 104) u108 108),Z6174,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3399,(R Z6796 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,Z6982,(R u65 Z64 65)⟩,⟨Z951,(R (R Z4923 u76 76) u90 90),(R Z7614 u104 104),Z951⟩,⟨(R u38 Z1925 38),Z5726,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2800 u102 102),(R Z6366 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3885,Z7110,(R u15 Z305 15)⟩,⟨Z1187,(R (R Z5084 u22 22) u86 86),(R Z7819 u104 104),Z1187⟩,⟨Z2131,Z5964,Z2131,Z2131⟩,⟨(R u127 Z3050 127),Z6540,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4426,Z7242,(R u79 Z551 79)⟩,⟨Z1396,(R Z5310 u60 60),Z1396,Z1396⟩,⟨Z2351,Z6080,Z2351,Z2351⟩,⟨(R u127 Z3253 127),(R Z6692 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4792 u22 22) u72 72) u86 86),(R Z7461 u104 104),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5417 u22 22) u60 60) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z6200,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,Z6831,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,(R Z7013 u116 116),(R u65 Z117 65)⟩,⟨Z978,(R (R (R Z4951 u22 22) u76 76) u86 86),Z7665,Z978⟩,⟨(R u38 Z1941 38),Z5822,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2846 127),(R Z6396 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z372,(R (R (R Z4057 u22 22) u76 76) u86 86),Z7133,Z372⟩,⟨Z1259,Z5144,Z1259,Z1259⟩,⟨(R u58 (R u44 Z2152 44) 58),Z6000,(R u58 (R u44 Z2152 44) 58),(R u58 (R u44 Z2152 44) 58)⟩,⟨(R u63 Z3128 63),(R Z6574 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4636,Z7288,(R u79 Z645 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5333 u22 22) u86 86) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2371,(R Z6114 u88 88),Z2371,Z2371⟩,⟨(R u63 Z3274 63),Z6727,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4811 u60 60) u72 72),(R Z7503 u88 88),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5463,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6227,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,Z6889,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R Z6932 u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4877 u72 72),(R (R Z7532 u88 88) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1797 100),(R Z5531 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3797,(R Z7054 u88 88),Z194⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5008 u76 76),(R Z7716 u104 104),(R (R Z1022 u88 88) u116 116)⟩,⟨(R u38 Z2034 38),Z5847,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6444,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4198 u90 90),(R Z7195 u104 104),(R u65 Z450 65)⟩,⟨(R u58 Z1304 58),(R (R Z5202 u22 22) u86 86),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨(R Z2237 u108 108),Z6038,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,Z6615,Z3211,Z3211⟩⟩,⟨⟨Z696,(R (R Z4738 u72 72) u76 76),(R Z7346 u104 104),Z696⟩,⟨Z1500,(R (R Z5368 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6147,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3341,Z6766,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z6960,(R u1 Z36 1)⟩,⟨(R Z914 u90 90),(R (R Z4899 u60 60) u72 72),Z7578,(R Z914 u90 90)⟩,⟨Z1885,(R Z5606 u60 60),Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6318,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3849,(R (R Z7092 u88 88) u116 116),(R u38 Z251 38)⟩,⟨Z1142,(R (R Z5054 u60 60) u76 76),(R Z7773 u116 116),Z1142⟩,⟨Z2104,(R Z5869 u60 60),Z2104,Z2104⟩,⟨(R (R u58 Z2986 58) u60 60),Z6500,(R (R u58 Z2986 58) u60 60),(R (R u58 Z2986 58) u60 60)⟩⟩,⟨⟨Z503,(R (R Z4302 u22 22) u86 86),(R Z7220 u104 104),Z503⟩,⟨Z1376,Z5265,Z1376,Z1376⟩,⟨Z2326,Z6062,Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6647 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z717,(R (R Z4770 u72 72) u90 90),(R Z7395 u116 116),Z717⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5405 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2512 49),(R Z6179 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3418,(R Z6804 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,Z6988,(R u65 Z68 65)⟩,⟨Z965,(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z7636 u104 104),Z965⟩,⟨(R u38 Z1929 38),(R Z5736 u60 60),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6372 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z3986 u22 22) u72 72) u86 86),(R Z7115 u116 116),(R u79 Z340 79)⟩,⟨Z1191,(R Z5088 u90 90),(R Z7828 u104 104),Z1191⟩,⟨Z2136,Z5972,Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z6548,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4462 u60 60),Z7249,(R Z562 u76 76)⟩,⟨Z1402,(R (R Z5315 u22 22) u86 86),Z1402,Z1402⟩,⟨(R u38 Z2356 38),(R Z6091 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3257 127),(R Z6702 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4796 u22 22) u72 72) u86 86),(R Z7472 u104 104),(R u15 Z741 15)⟩,⟨Z1617,(R Z5424 u90 90),Z1617,Z1617⟩,⟨(R u113 Z2533 113),(R Z6206 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R Z6836 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R (R Z7019 u104 104) u116 116),(R u65 Z128 65)⟩,⟨Z982,(R Z4962 u76 76),(R Z7671 u104 104),Z982⟩,⟨(R u38 Z1948 38),(R Z5826 u60 60),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2852 127),Z6410,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z377,(R Z4069 u76 76),(R Z7154 u104 104),Z377⟩,⟨(R Z1282 u90 90),Z5167,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2167,Z6008,Z2167,Z2167⟩,⟨(R u127 Z3153 127),Z6579,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4654,(R Z7308 u88 88),(R u79 Z656 79)⟩,⟨Z1447,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1447,Z1447⟩,⟨Z2380,Z6122,Z2380,Z2380⟩,⟨(R u127 Z3294 127),(R Z6734 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z758,(R (R Z4818 u72 72) u90 90),(R (R Z7509 u88 88) u116 116),Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5496,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6238 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3547,Z6899,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,Z6944,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4883 u72 72),(R Z7544 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,(R Z5541 u90 90),Z1808,Z1808⟩,⟨(R Z2670 u36 36),Z6288,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,Z7066,(R u1 Z213 1)⟩,⟨(R Z1048 u22 22),(R Z5031 u76 76),Z7728,(R Z1048 u22 22)⟩,⟨(R u38 Z2044 38),Z5851,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6458,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z465,Z4238,(R Z7204 u88 88),Z465⟩,⟨(R u58 Z1308 58),(R (R Z5207 u22 22) u86 86),(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨(R u44 Z2246 44),Z6044,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3218,(R Z6620 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z705,(R (R Z4747 u72 72) u76 76),Z7351,Z705⟩,⟨Z1506,(R (R Z5372 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6156,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3357,(R Z6776 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3668,Z6969,(R u1 Z40 1)⟩,⟨Z934,(R (R Z4903 u60 60) u72 72),(R Z7590 u104 104),Z934⟩,⟨Z1912,Z5647,Z1912,Z1912⟩,⟨Z2753,(R Z6352 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3868,Z7097,(R (R Z294 u72 72) u86 86)⟩,⟨Z1168,(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z7799 u104 104),Z1168⟩,⟨Z2110,Z5954,Z2110,Z2110⟩,⟨(R u58 Z2990 58),Z6520,(R u58 Z2990 58),(R u58 Z2990 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R (R Z4307 u22 22) u60 60) u86 86),Z7227,(R (R Z509 u76 76) u90 90)⟩,⟨Z1387,(R Z5296 u60 60),Z1387,Z1387⟩,⟨Z2339,Z6067,Z2339,Z2339⟩,⟨(R u63 Z3242 63),(R Z6662 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,(R Z4781 u72 72),Z7412,Z721⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5409 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2517 49),Z6186,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3451,Z6816,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z87,Z3719,(R Z6994 u104 104),Z87⟩,⟨Z970,(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z7645 u104 104),Z970⟩,⟨(R u38 Z1933 38),Z5747,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2811 63),(R (R Z6376 u88 88) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4006 u72 72),(R Z7121 u104 104),(R u79 Z346 79)⟩,⟨Z1201,(R Z5103 u90 90),Z1201,Z1201⟩,⟨(R u58 Z2142 58),Z5980,(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6559 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u44 Z581 44),Z4502,(R Z7265 u104 104),(R u44 Z581 44)⟩,⟨Z1411,(R (R Z5323 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2360,Z6096,Z2360,Z2360⟩,⟨(R u127 Z3261 127),Z6714,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4800 u72 72),(R Z7491 u88 88),(R u79 Z745 79)⟩,⟨Z1631,(R Z5441 u60 60),Z1631,Z1631⟩,⟨(R u113 Z2538 113),Z6211,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R Z6860 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R Z7031 u116 116),Z141⟩,⟨Z986,(R (R Z4968 u76 76) u90 90),Z7693,Z986⟩,⟨Z2001,(R Z5830 u60 60),Z2001,Z2001⟩,⟨Z2866,Z6415,Z2866,Z2866⟩⟩,⟨⟨(R u1 Z408 1),(R Z4077 u76 76),(R Z7170 u116 116),(R u1 Z408 1)⟩,⟨Z1287,Z5175,Z1287,Z1287⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6018 u116 116),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3164 127),Z6588,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4670,(R (R Z7317 u88 88) u116 116),(R u79 Z660 79)⟩,⟨Z1465,(R (R Z5345 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2387,Z6131,Z2387,Z2387⟩,⟨(R u127 Z3298 127),(R Z6741 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4822 u72 72) u90 90),(R Z7514 u88 88),(R u15 Z762 15)⟩,⟨Z1712,Z5502,Z1712,Z1712⟩,⟨(R (R Z2593 u116 116) u122 122),Z6246,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3557,Z6906,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z6949 u88 88),(R u65 Z24 65)⟩,⟨(R Z885 u22 22),(R Z4888 u72 72),(R (R Z7550 u88 88) u104 104),(R Z885 u22 22)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5567 u90 90),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2700,Z6302,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7083 u88 88),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R Z5039 u76 76),(R Z7745 u116 116),(R Z1070 u86 86)⟩,⟨(R Z2055 u36 36),Z5856,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2953 113),Z6470,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z476,(R (R Z4262 u22 22) u86 86),(R (R Z7208 u88 88) u104 104),Z476⟩,⟨Z1356,(R Z5222 u90 90),Z1356,Z1356⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6050,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R Z3225 u122 122),(R Z6631 u104 104),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z709,(R Z4753 u72 72),Z7360,Z709⟩,⟨Z1513,(R (R (R Z5395 u22 22) u60 60) u86 86),Z1513,Z1513⟩,⟨(R (R Z2501 u104 104) u108 108),Z6163,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3393,Z6791,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,(R Z6975 u104 104),(R u1 Z44 1)⟩,⟨Z941,(R Z4917 u76 76),(R Z7605 u104 104),Z941⟩,⟨(R Z1919 u102 102),Z5694,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2767 38),(R Z6360 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3878,Z7105,(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1177 u88 88),(R (R Z5080 u22 22) u86 86),Z7806,(R Z1177 u88 88)⟩,⟨Z2116,Z5959,Z2116,Z2116⟩,⟨(R u63 Z3036 63),Z6535,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4370 u90 90),Z7236,(R u15 Z518 15)⟩,⟨Z1392,Z5306,Z1392,Z1392⟩,⟨Z2345,Z6072,Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z6667,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4786 u22 22) u72 72) u86 86),Z7445,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5413 u22 22) u60 60) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6194,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z6822 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3727,(R Z7002 u104 104),(R u1 Z101 1)⟩,⟨Z974,(R (R (R Z4947 u22 22) u76 76) u86 86),Z7650,Z974⟩,⟨(R u38 Z1937 38),Z5818,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2834 127),(R Z6388 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z360,(R Z4034 u72 72),Z7126,Z360⟩,⟨Z1235,Z5127,Z1235,Z1235⟩,⟨(R u44 Z2147 44),Z5992,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6564,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4542,(R Z7274 u104 104),(R u15 Z621 15)⟩,⟨Z1429,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1429,Z1429⟩,⟨(R u38 Z2365 38),Z6106,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3267 63),Z6719,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4807 u72 72),(R (R Z7498 u88 88) u116 116),(R u79 Z749 79)⟩,⟨(R Z1654 u88 88),Z5458,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6220,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3519,(R Z6881 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3765,Z7040,(R Z163 u36 36)⟩,⟨Z990,(R Z4988 u76 76),Z7701,Z990⟩,⟨Z2019,(R Z5835 u60 60),Z2019,Z2019⟩,⟨Z2875,(R Z6423 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z426 1),(R Z4110 u76 76),Z7177,(R u1 Z426 1)⟩,⟨Z1293,Z5183,Z1293,Z1293⟩,⟨(R Z2187 u122 122),Z6023,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u58 Z3183 58),Z6595,(R u58 Z3183 58),(R u58 Z3183 58)⟩⟩,⟨⟨Z688,(R Z4686 u60 60),Z7322,Z688⟩,⟨Z1480,(R (R Z5352 u22 22) u86 86),Z1480,Z1480⟩,⟨(R Z2396 u102 102),Z6136,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3317,(R Z6750 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4836 u60 60) u72 72),(R (R Z7519 u88 88) u116 116),(R u15 Z766 15)⟩,⟨(R u100 Z1754 100),(R Z5506 u60 60),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2597 49),Z6254,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,(R Z6914 u116 116),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R Z6925 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),(R (R Z4857 u60 60) u72 72),(R Z7527 u88 88),(R u79 Z794 79)⟩,⟨(R Z1788 u36 36),(R Z5520 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6268 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3793,(R Z7046 u104 104),(R u100 Z177 100)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z5004 u76 76),(R Z7712 u104 104),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2029,(R Z5841 u60 60),Z2029,Z2029⟩,⟨(R (R Z2907 u88 88) u116 116),Z6436,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4178,Z7190,(R u65 Z446 65)⟩,⟨(R u58 Z1301 58),(R (R Z5193 u22 22) u86 86),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2229,Z6034,Z2229,Z2229⟩,⟨(R u58 Z3195 58),Z6606,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z693,(R (R (R (R Z4735 u22 22) u72 72) u76 76) u86 86),Z7343,Z693⟩,⟨Z1496,(R (R Z5365 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6143 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3326,(R Z6761 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z6955 u88 88),(R u65 Z31 65)⟩,⟨Z906,(R Z4894 u72 72),Z7567,Z906⟩,⟨Z1871,(R Z5577 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2731 113),Z6312,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3843,(R (R Z7088 u88 88) u104 104),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5049 u60 60) u76 76),Z7755,Z1129⟩,⟨Z2093,Z5863,Z2093,Z2093⟩,⟨(R u58 Z2972 58),Z6495,(R u58 Z2972 58),(R u58 Z2972 58)⟩⟩,⟨⟨Z484,(R (R Z4290 u22 22) u86 86),Z7216,Z484⟩,⟨Z1370,Z5244,Z1370,Z1370⟩,⟨Z2300,Z6058,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R (R Z6643 u104 104) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z714,(R Z4764 u72 72),(R Z7379 u104 104),Z714⟩,⟨Z1530,(R (R (R Z5401 u22 22) u60 60) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2509 49),Z6176,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R (R Z6799 u88 88) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,Z6983,(R u65 Z65 65)⟩,⟨Z952,(R Z4929 u76 76),(R (R Z7615 u104 104) u116 116),Z952⟩,⟨(R u38 Z1926 38),Z5727,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2801 u86 86),(R Z6368 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R Z7111 u104 104),(R u15 Z308 15)⟩,⟨Z1188,(R (R Z5085 u22 22) u86 86),(R (R Z7820 u104 104) u116 116),Z1188⟩,⟨Z2133,Z5966,Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R Z6543 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4438,Z7244,(R u79 Z555 79)⟩,⟨Z1397,(R Z5312 u60 60),Z1397,Z1397⟩,⟨Z2352,Z6087,Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z6694,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4793 u22 22) u72 72) u86 86),Z7466,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z6202,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z6832 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,Z7014,(R u65 Z118 65)⟩,⟨Z979,(R Z4955 u76 76),(R Z7667 u104 104),Z979⟩,⟨(R u38 Z1942 38),Z5823,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2847 127),Z6402,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z374,(R (R (R Z4058 u22 22) u76 76) u86 86),Z7135,Z374⟩,⟨Z1260,Z5147,Z1260,Z1260⟩,⟨(R u58 Z2153 58),(R Z6003 u104 104),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u63 Z3140 63),(R Z6575 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4638,(R Z7290 u116 116),(R u79 Z646 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5334 u22 22) u86 86) u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2375,(R Z6116 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3291 127),(R Z6728 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4812 u72 72),(R Z7504 u88 88),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5483,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6228,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3540,Z6890,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z6936,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4878 u72 72),(R Z7537 u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1798 100),(R Z5535 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z2645 u116 116),(R Z6282 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,Z7057,(R u1 Z200 1)⟩,⟨Z1037,(R Z5009 u76 76),Z7719,Z1037⟩,⟨Z2038,(R Z5848 u60 60),Z2038,Z2038⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6452,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4202,Z7200,(R u65 Z452 65)⟩,⟨Z1305,(R (R Z5204 u22 22) u86 86),Z1305,Z1305⟩,⟨(R Z2238 u108 108),Z6040,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3212,Z6616,Z3212,Z3212⟩⟩,⟨⟨Z697,(R (R Z4740 u72 72) u76 76),Z7347,Z697⟩,⟨Z1501,(R (R Z5369 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6148,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3351,Z6768,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z6961,(R u1 Z37 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4900 u72 72),(R Z7581 u104 104),(R (R Z915 u86 86) u90 90)⟩,⟨Z1886,(R Z5630 u60 60),Z1886,Z1886⟩,⟨(R u113 Z2743 113),(R Z6323 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3854,(R Z7093 u88 88),(R u38 Z256 38)⟩,⟨Z1153,(R (R Z5056 u60 60) u76 76),(R (R Z7779 u104 104) u116 116),Z1153⟩,⟨Z2105,Z5870,Z2105,Z2105⟩,⟨(R (R u58 Z2987 58) u60 60),Z6504,(R (R u58 Z2987 58) u60 60),(R (R u58 Z2987 58) u60 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4303 u22 22) u86 86),Z7223,(R (R Z506 u76 76) u90 90)⟩,⟨Z1377,(R Z5266 u60 60),Z1377,Z1377⟩,⟨Z2327,Z6063,Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R Z6648 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,(R Z4771 u72 72),(R Z7400 u88 88),Z718⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5406 u22 22) u60 60) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6180 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3420,Z6807,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R Z6989 u116 116),(R u65 Z69 65)⟩,⟨Z966,(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R Z7640 u116 116),Z966⟩,⟨(R u38 Z1930 38),Z5738,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6373 u88 88) u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z3994 u72 72) u90 90),Z7116,(R u79 Z341 79)⟩,⟨Z1192,Z5098,(R (R Z7830 u104 104) u116 116),Z1192⟩,⟨(R u44 Z2138 44),(R Z5975 u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3062 127),Z6555,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4470,(R Z7250 u104 104),(R u44 Z574 44)⟩,⟨Z1405,(R (R Z5316 u22 22) u86 86),Z1405,Z1405⟩,⟨(R u38 Z2357 38),(R Z6092 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3258 127),(R Z6703 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z4797 u22 22) u60 60) u72 72) u86 86),(R Z7486 u116 116),(R u79 Z742 79)⟩,⟨Z1627,(R Z5428 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2534 113),(R Z6207 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z6837,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R Z7020 u104 104),(R u65 Z129 65)⟩,⟨Z983,(R Z4963 u76 76),Z7683,Z983⟩,⟨(R u38 Z1950 38),Z5827,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2855,Z6411,Z2855,Z2855⟩⟩,⟨⟨Z378,(R Z4070 u76 76),(R (R Z7155 u104 104) u116 116),Z378⟩,⟨(R Z1283 u90 90),(R Z5170 u60 60),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2169,Z6014,Z2169,Z2169⟩,⟨(R u127 Z3154 127),Z6580,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4658,(R Z7309 u88 88),(R u79 Z657 79)⟩,⟨Z1452,(R (R (R (R Z5338 u22 22) u60 60) u86 86) u90 90),Z1452,Z1452⟩,⟨Z2381,Z6124,Z2381,Z2381⟩,⟨(R u127 Z3295 127),Z6735,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4819 u72 72) u90 90),(R Z7510 u88 88),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5497 u60 60),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6240 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3551,Z6901,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z6946 u88 88),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4885 u72 72),(R (R Z7546 u88 88) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R Z5561 u90 90),Z1817,Z1817⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6294 u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7068 u88 88),(R u65 Z221 65)⟩,⟨Z1063,(R Z5032 u76 76),(R Z7730 u116 116),Z1063⟩,⟨(R u38 Z2045 38),Z5853,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u58 (R u49 Z2921 49) 58),Z6460,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z471,(R Z4246 u60 60),(R Z7205 u88 88),Z471⟩,⟨Z1341,Z5218,Z1341,Z1341⟩,⟨(R u44 Z2249 44),(R Z6046 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3219,Z6622,Z3219,Z3219⟩⟩,⟨⟨Z706,(R (R Z4748 u72 72) u76 76),Z7354,Z706⟩,⟨Z1507,(R (R Z5390 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2454,(R Z6158 u116 116),Z2454,Z2454⟩,⟨Z3359,Z6777,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,Z6972,(R u1 Z41 1)⟩,⟨Z935,(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7594 u116 116),Z935⟩,⟨Z1913,(R Z5648 u60 60),Z1913,Z1913⟩,⟨Z2755,(R Z6354 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3873,Z7098,(R (R Z295 u72 72) u102 102)⟩,⟨Z1171,(R (R Z5075 u22 22) u86 86),(R (R Z7800 u104 104) u116 116),Z1171⟩,⟨Z2112,Z5955,Z2112,Z2112⟩,⟨(R (R u58 Z2991 58) u60 60),(R Z6523 u116 116),(R (R u58 Z2991 58) u60 60),(R (R u58 Z2991 58) u60 60)⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4308 u22 22) u60 60) u86 86),(R Z7231 u104 104),(R Z510 u90 90)⟩,⟨Z1388,(R Z5301 u60 60),Z1388,Z1388⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨(R u63 Z3244 63),(R Z6663 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z722,(R (R Z4782 u60 60) u72 72),(R Z7416 u104 104),Z722⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5410 u22 22) u60 60) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z6188,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z6818,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z6997,Z88⟩,⟨Z971,(R (R (R Z4944 u22 22) u76 76) u86 86),Z7646,Z971⟩,⟨(R u38 Z1934 38),(R Z5748 u60 60),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2814 63),(R Z6379 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4018 u72 72),Z7122,(R Z349 u72 72)⟩,⟨Z1202,(R Z5104 u90 90),Z1202,Z1202⟩,⟨(R u58 Z2144 58),Z5982,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6560 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4506 u60 60),(R Z7269 u116 116),(R u44 Z585 44)⟩,⟨(R Z1420 u60 60),(R (R Z5324 u22 22) u86 86),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u38 Z2362 38),Z6102,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3262 127),Z6715,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4801 u72 72),(R Z7493 u88 88),(R u79 Z746 79)⟩,⟨Z1644,Z5443,Z1644,Z1644⟩,⟨(R u113 Z2540 113),Z6212,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R Z6865 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z146,Z3762,Z7032,Z146⟩,⟨Z987,(R (R Z4976 u76 76) u90 90),(R Z7694 u116 116),Z987⟩,⟨Z2002,Z5831,Z2002,Z2002⟩,⟨Z2870,Z6416,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z411 1),(R Z4078 u76 76),(R Z7174 u88 88),(R u1 Z411 1)⟩,⟨Z1290,Z5177,Z1290,Z1290⟩,⟨(R Z2184 u108 108),(R Z6019 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6590 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,Z4678,(R Z7318 u88 88),Z671⟩,⟨Z1469,(R (R Z5346 u22 22) u86 86),Z1469,Z1469⟩,⟨Z2390,Z6132,Z2390,Z2390⟩,⟨(R u127 Z3299 127),(R Z6745 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4823 u72 72) u90 90),(R (R Z7515 u88 88) u104 104),(R u15 Z763 15)⟩,⟨(R Z1736 u36 36),Z5503,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,Z6248,Z2594,Z2594⟩,⟨Z3560,Z6907,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R Z6950 u88 88),(R u65 Z25 65)⟩,⟨(R Z886 u22 22),(R Z4889 u72 72),(R Z7553 u88 88),(R Z886 u22 22)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5568 u90 90),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u49 Z2706 49),Z6304,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7084 u88 88),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R (R Z5040 u60 60) u76 76),Z7746,(R Z1071 u86 86)⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6472,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z478,(R (R Z4266 u22 22) u86 86),(R Z7211 u88 88),Z478⟩,⟨Z1362,(R Z5224 u90 90),Z1362,Z1362⟩,⟨(R (R u44 (R Z2266 u36 36) 44) u60 60),Z6051,(R (R u44 (R Z2266 u36 36) 44) u60 60),(R (R u44 (R Z2266 u36 36) 44) u60 60)⟩,⟨(R Z3226 u122 122),(R Z6638 u104 104),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z710,(R (R Z4754 u72 72) u90 90),(R Z7363 u104 104),Z710⟩,⟨Z1516,(R (R Z5397 u22 22) u86 86),Z1516,Z1516⟩,⟨(R (R Z2502 u104 104) u108 108),Z6164,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3394,(R Z6793 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,Z6978,(R u1 Z45 1)⟩,⟨Z948,(R Z4918 u76 76),(R Z7609 u116 116),Z948⟩,⟨(R Z1920 u102 102),Z5704,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2775 u22 22),(R Z6362 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3879,Z7107,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1179 u88 88),(R (R Z5081 u22 22) u86 86),(R Z7812 u116 116),(R Z1179 u88 88)⟩,⟨Z2121,Z5960,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6536,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4378 u90 90),Z7238,(R u15 Z519 15)⟩,⟨Z1393,Z5307,Z1393,Z1393⟩,⟨Z2347,(R Z6075 u104 104),Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z6668,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4787 u22 22) u72 72) u86 86),(R Z7446 u104 104),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5414 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6195,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z6826 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R Z7006 u116 116),(R u1 Z104 1)⟩,⟨Z975,(R (R (R Z4948 u22 22) u76 76) u86 86),(R Z7653 u104 104),Z975⟩,⟨(R u38 Z1938 38),Z5819,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2837 127),(R (R Z6391 u88 88) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z365,(R Z4037 u72 72),Z7129,Z365⟩,⟨Z1236,Z5137,Z1236,Z1236⟩,⟨(R u58 (R u44 Z2148 44) 58),Z5994,(R u58 (R u44 Z2148 44) 58),(R u58 (R u44 Z2148 44) 58)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),Z6570,(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z622 15),Z4622,(R (R Z7275 u104 104) u116 116),(R u15 Z622 15)⟩,⟨Z1438,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1438,Z1438⟩,⟨(R u38 Z2366 38),Z6108,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3268 63),Z6720,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4808 u72 72),(R Z7499 u88 88),(R u79 Z750 79)⟩,⟨Z1655,Z5460,Z1655,Z1655⟩,⟨(R u49 Z2544 49),(R Z6222 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,Z6884,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3767,Z7041,(R Z164 u36 36)⟩,⟨Z998,(R (R Z4989 u60 60) u76 76),(R Z7702 u116 116),Z998⟩,⟨(R Z2024 u104 104),(R Z5837 u60 60),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2878,(R Z6424 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4114 u60 60) u76 76),Z7178,(R u65 Z434 65)⟩,⟨(R u58 Z1295 58),Z5186,(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6024,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u58 Z3184 58),Z6596,(R u58 Z3184 58),(R u58 Z3184 58)⟩⟩,⟨⟨Z689,Z4710,(R Z7325 u104 104),Z689⟩,⟨Z1481,(R (R Z5356 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2397,Z6138,Z2397,Z2397⟩,⟨Z3318,Z6751,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z767 15),(R Z4848 u72 72),(R Z7520 u88 88),(R u15 Z767 15)⟩,⟨(R Z1763 u102 102),Z5507,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2598 49),Z6255,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,Z6915,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3602,(R Z6929 u116 116),(R u1 Z6 1)⟩,⟨(R (R Z810 u72 72) u76 76),(R Z4858 u72 72),(R (R Z7528 u88 88) u116 116),(R (R Z810 u72 72) u76 76)⟩,⟨(R Z1789 u36 36),(R Z5521 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z6270,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3794,(R Z7050 u116 116),(R u100 Z183 100)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z5005 u76 76),(R Z7714 u104 104),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u38 Z2032 38),Z5843,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6438 u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4190 u22 22) u86 86),Z7191,(R u65 Z447 65)⟩,⟨Z1302,(R (R (R Z5194 u22 22) u86 86) u90 90),Z1302,Z1302⟩,⟨Z2230,Z6035,Z2230,Z2230⟩,⟨(R u58 Z3196 58),Z6607,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z694,(R (R Z4736 u72 72) u76 76),Z7344,Z694⟩,⟨Z1497,(R (R Z5366 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,Z6762,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R (R Z6956 u88 88) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4895 u72 72),(R Z7571 u104 104),(R (R Z911 u86 86) u90 90)⟩,⟨(R u38 Z1873 38),(R Z5581 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2732 113),Z6314,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z244,Z3847,(R Z7089 u88 88),Z244⟩,⟨Z1130,(R Z5051 u76 76),Z7764,Z1130⟩,⟨Z2096,(R Z5864 u60 60),Z2096,Z2096⟩,⟨(R u58 Z2983 58),Z6496,(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨Z485,(R (R Z4294 u22 22) u86 86),Z7217,Z485⟩,⟨Z1371,(R Z5245 u60 60),Z1371,Z1371⟩,⟨Z2318,Z6059,Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R (R Z6644 u104 104) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z715,(R Z4767 u72 72),(R (R Z7380 u104 104) u116 116),Z715⟩,⟨Z1536,(R (R Z5402 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u49 Z2510 49),(R Z6177 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3413,(R Z6802 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R Z6985 u104 104),(R u65 Z66 65)⟩,⟨Z960,(R Z4934 u76 76),(R Z7616 u104 104),Z960⟩,⟨(R u38 Z1927 38),(R Z5730 u60 60),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6370 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3911 u22 22) u86 86),Z7112,(R u15 Z309 15)⟩,⟨Z1189,(R (R (R Z5086 u22 22) u60 60) u86 86),(R Z7821 u104 104),Z1189⟩,⟨Z2134,Z5968,Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z6546,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4454,(R Z7245 u116 116),(R u79 Z556 79)⟩,⟨Z1399,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1399,Z1399⟩,⟨(R u38 Z2353 38),Z6088,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3255 127),Z6695,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4794 u22 22) u72 72) u86 86),(R Z7470 u104 104),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5419 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z6203,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z6833,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R Z7016 u104 104),(R u65 Z126 65)⟩,⟨Z980,(R Z4960 u76 76),(R Z7669 u104 104),Z980⟩,⟨(R u38 Z1943 38),Z5824,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2849 127),Z6404,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z375,(R Z4061 u76 76),(R Z7149 u116 116),Z375⟩,⟨Z1273,Z5165,Z1273,Z1273⟩,⟨(R u58 Z2155 58),Z6006,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u127 Z3151 127),(R Z6576 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4642 u60 60),(R Z7300 u104 104),(R u79 Z647 79)⟩,⟨(R Z1445 u76 76),(R (R (R Z5335 u22 22) u86 86) u90 90),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2377,Z6118,Z2377,Z2377⟩,⟨(R u127 Z3292 127),Z6729,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4813 u72 72) u90 90),(R (R Z7505 u88 88) u104 104),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5491,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6234,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3542,(R Z6894 u104 104),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R Z6939 u104 104),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4880 u72 72),(R (R Z7539 u88 88) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1799 100),(R Z5539 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6284 u116 116),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R Z7061 u104 104),(R u1 Z201 1)⟩,⟨(R Z1045 u22 22),(R (R Z5010 u60 60) u76 76),(R Z7720 u116 116),(R Z1045 u22 22)⟩,⟨Z2039,Z5849,Z2039,Z2039⟩,⟨Z2912,Z6455,Z2912,Z2912⟩⟩,⟨⟨Z455,Z4206,(R Z7202 u88 88),Z455⟩,⟨(R u58 Z1306 58),(R (R Z5205 u22 22) u86 86),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨(R Z2240 u108 108),Z6042,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3213,(R Z6618 u116 116),Z3213,Z3213⟩⟩,⟨⟨Z702,(R (R Z4744 u72 72) u76 76),Z7349,Z702⟩,⟨Z1503,(R (R Z5370 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6154,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z6769,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z6964 u104 104),(R u1 Z38 1)⟩,⟨Z917,(R (R Z4901 u60 60) u72 72),Z7584,Z917⟩,⟨Z1897,(R Z5636 u60 60),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6336,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3861,Z7095,(R u38 Z262 38)⟩,⟨Z1154,(R (R Z5057 u22 22) u86 86),(R Z7780 u104 104),Z1154⟩,⟨Z2107,(R Z5872 u60 60),Z2107,Z2107⟩,⟨(R (R u58 Z2988 58) u60 60),(R Z6507 u104 104),(R (R u58 Z2988 58) u60 60),(R (R u58 Z2988 58) u60 60)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4305 u22 22) u60 60) u86 86),(R Z7224 u116 116),(R Z507 u76 76)⟩,⟨Z1381,Z5288,Z1381,Z1381⟩,⟨Z2328,Z6064,Z2328,Z2328⟩,⟨(R u63 Z3239 63),Z6659,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,(R Z4776 u72 72),(R (R Z7404 u88 88) u104 104),Z719⟩,⟨(R Z1549 u90 90),(R (R Z5407 u22 22) u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2515 49),Z6182,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3432,(R Z6811 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,Z6990,(R u65 Z70 65)⟩,⟨Z967,(R (R (R Z4939 u22 22) u76 76) u86 86),Z7641,Z967⟩,⟨(R u38 Z1931 38),Z5740,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2806,(R (R Z6374 u88 88) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),(R Z3998 u72 72),Z7118,(R u79 Z343 79)⟩,⟨Z1199,(R Z5100 u60 60),(R Z7840 u116 116),Z1199⟩,⟨(R u58 (R u44 Z2139 44) 58),(R Z5976 u88 88),(R u58 (R u44 Z2139 44) 58),(R u58 (R u44 Z2139 44) 58)⟩,⟨(R u127 Z3063 127),Z6556,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,Z4482,(R Z7254 u116 116),Z579⟩,⟨Z1406,(R (R Z5320 u22 22) u86 86),Z1406,Z1406⟩,⟨Z2358,Z6094,Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z6704 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4798 u22 22) u72 72) u86 86),(R Z7489 u88 88),(R u79 Z743 79)⟩,⟨Z1629,(R Z5430 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2536 113),(R Z6208 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R Z6841 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R Z7024 u116 116),(R u65 Z130 65)⟩,⟨Z984,(R (R Z4964 u60 60) u76 76),(R Z7685 u116 116),Z984⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨Z2859,Z6412,Z2859,Z2859⟩⟩,⟨⟨Z379,(R Z4071 u76 76),(R Z7156 u104 104),Z379⟩,⟨(R Z1285 u90 90),Z5173,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2171,Z6015,Z2171,Z2171⟩,⟨(R u127 Z3162 127),Z6586,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4662,(R Z7310 u88 88),(R u79 Z658 79)⟩,⟨Z1455,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1455,Z1455⟩,⟨Z2384,Z6128,Z2384,Z2384⟩,⟨(R u127 Z3296 127),Z6736,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4820 u72 72) u90 90),(R Z7512 u88 88),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2574 113),Z6242,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3553,(R Z6903 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z6947 u88 88),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4886 u72 72),(R (R Z7548 u88 88) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1848 100),(R Z5563 u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2672 u36 36) u60 60),Z6298,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3826,Z7071,(R u65 Z225 65)⟩,⟨Z1064,(R Z5033 u76 76),(R Z7741 u104 104),Z1064⟩,⟨(R u38 Z2046 38),Z5854,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2932 49),Z6464,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z472,(R (R Z4254 u22 22) u86 86),(R Z7206 u88 88),Z472⟩,⟨Z1343,Z5219,Z1343,Z1343⟩,⟨(R u44 Z2255 44),(R Z6047 u88 88),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3223,Z6623,Z3223,Z3223⟩⟩,⟨⟨Z707,(R (R (R Z4749 u60 60) u72 72) u76 76),(R Z7355 u104 104),Z707⟩,⟨Z1510,(R (R Z5393 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u44 Z2465 44),(R Z6159 u116 116),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3378,(R Z6786 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,Z6973,(R u1 Z42 1)⟩,⟨Z939,(R Z4906 u76 76),Z7595,Z939⟩,⟨Z1917,(R Z5650 u60 60),Z1917,Z1917⟩,⟨(R u38 Z2761 38),(R Z6358 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3874,(R Z7100 u104 104),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1174,(R (R Z5076 u22 22) u86 86),(R Z7801 u104 104),Z1174⟩,⟨Z2113,Z5956,Z2113,Z2113⟩,⟨Z3018,Z6528,Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4310 u22 22) u86 86),Z7234,(R (R Z511 u76 76) u90 90)⟩,⟨Z1389,Z5303,Z1389,Z1389⟩,⟨Z2343,Z6070,Z2343,Z2343⟩,⟨(R u63 Z3247 63),(R Z6664 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,(R (R (R Z4784 u22 22) u72 72) u86 86),(R Z7427 u104 104),Z723⟩,⟨Z1553,(R (R Z5411 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2521 49),Z6190,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3454,Z6819,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R Z6998 u116 116),(R u1 Z91 1)⟩,⟨Z972,(R (R (R Z4945 u22 22) u76 76) u86 86),Z7648,Z972⟩,⟨(R u38 Z1935 38),(R Z5750 u60 60),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2815 63),(R Z6386 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z356,(R Z4022 u72 72),Z7124,Z356⟩,⟨(R Z1203 u22 22),(R Z5112 u90 90),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2145,Z5988,Z2145,Z2145⟩,⟨(R (R Z3120 u108 108) u122 122),Z6562,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z586,Z4522,Z7270,Z586⟩,⟨Z1425,(R (R (R Z5325 u22 22) u60 60) u86 86),Z1425,Z1425⟩,⟨(R u38 Z2363 38),Z6103,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3263 127),(R Z6717 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4802 u72 72),(R (R Z7494 u88 88) u104 104),(R u79 Z747 79)⟩,⟨Z1645,Z5453,Z1645,Z1645⟩,⟨Z2541,Z6218,Z2541,Z2541⟩,⟨Z3500,(R (R Z6866 u104 104) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3763,(R Z7034 u116 116),Z152⟩,⟨Z988,(R (R (R Z4977 u60 60) u76 76) u90 90),Z7695,Z988⟩,⟨Z2015,Z5832,Z2015,Z2015⟩,⟨Z2871,Z6418,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R Z4090 u76 76),Z7175,(R u1 Z414 1)⟩,⟨Z1291,Z5178,Z1291,Z1291⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6020 u116 116),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3177,(R Z6592 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z676,Z4682,Z7320,Z676⟩,⟨Z1470,(R (R Z5349 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2393,Z6134,Z2393,Z2393⟩,⟨(R u127 Z3300 127),Z6746,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4825 u72 72) u90 90),(R Z7516 u88 88),(R u15 Z764 15)⟩,⟨(R u100 Z1752 100),(R Z5504 u60 60),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2595 49),Z6250,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3561,Z6909,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z6951 u88 88),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z4891 u72 72),(R Z7555 u88 88),(R Z887 u22 22)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5569 u90 90),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u49 Z2707 49),Z6308,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R Z7085 u88 88),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),(R Z5042 u76 76),(R Z7750 u104 104),(R Z1072 u86 86)⟩,⟨Z2084,(R Z5858 u60 60),Z2084,Z2084⟩,⟨(R u113 Z2956 113),(R Z6482 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z481,(R (R Z4270 u22 22) u86 86),(R (R Z7212 u88 88) u116 116),Z481⟩,⟨Z1364,(R Z5232 u90 90),Z1364,Z1364⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u60 60),Z6052,(R (R u44 (R Z2267 u36 36) 44) u60 60),(R (R u44 (R Z2267 u36 36) 44) u60 60)⟩,⟨Z3227,(R Z6639 u104 104),Z3227,Z3227⟩⟩,⟨⟨Z711,(R Z4757 u72 72),(R Z7370 u104 104),Z711⟩,⟨Z1519,(R (R Z5398 u22 22) u86 86),Z1519,Z1519⟩,⟨(R Z2503 u108 108),Z6170,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3395,(R Z6794 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R Z6979 u116 116),(R u65 Z62 65)⟩,⟨Z949,(R (R Z4919 u60 60) u76 76),Z7610,Z949⟩,⟨(R Z1922 u102 102),Z5706,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2781,(R Z6363 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z300,Z3880,Z7108,Z300⟩,⟨(R Z1180 u88 88),(R (R Z5082 u22 22) u86 86),Z7813,(R Z1180 u88 88)⟩,⟨Z2122,Z5962,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6538,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4390 u90 90),Z7239,(R u15 Z531 15)⟩,⟨Z1394,(R Z5308 u60 60),Z1394,Z1394⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R Z6690 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4788 u22 22) u72 72) u86 86),(R Z7450 u116 116),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5415 u22 22) u60 60) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6196,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z6827,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3730,(R Z7009 u104 104),(R u65 Z115 65)⟩,⟨Z976,(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z7660 u104 104),Z976⟩,⟨(R u38 Z1939 38),Z5820,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2840 127),(R Z6394 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,(R Z4038 u72 72),(R Z7130 u104 104),Z366⟩,⟨Z1247,Z5141,Z1247,Z1247⟩,⟨(R u58 (R u44 Z2150 44) 58),Z5996,(R u58 (R u44 Z2150 44) 58),(R u58 (R u44 Z2150 44) 58)⟩,⟨(R u63 Z3126 63),Z6571,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4630,(R Z7276 u104 104),(R u15 Z630 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R (R Z5329 u22 22) u86 86) u90 90),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2367,Z6110,Z2367,Z2367⟩,⟨(R u63 Z3272 63),Z6721,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4809 u72 72),(R Z7501 u88 88),(R u79 Z751 79)⟩,⟨(R Z1656 u88 88),Z5461,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2545 49),(R Z6223 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3522,(R Z6887 u88 88),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3771,Z7042,(R Z165 u36 36)⟩,⟨Z999,(R Z4991 u76 76),Z7708,Z999⟩,⟨(R Z2025 u104 104),Z5838,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2883,Z6426,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4126 u22 22) u86 86),(R Z7181 u104 104),(R u65 Z437 65)⟩,⟨Z1296,Z5187,Z1296,Z1296⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨(R u58 Z3189 58),(R Z6602 u104 104),(R u58 Z3189 58),(R u58 Z3189 58)⟩⟩,⟨⟨Z690,(R Z4714 u60 60),(R Z7329 u116 116),Z690⟩,⟨Z1490,(R (R Z5360 u22 22) u86 86),Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z6139,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3320,Z6752,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z768 15),(R Z4852 u72 72),(R Z7522 u88 88),(R u15 Z768 15)⟩,⟨Z1765,(R Z5514 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2608 49),Z6256,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3579,(R Z6918 u88 88),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34146 ok34146)
