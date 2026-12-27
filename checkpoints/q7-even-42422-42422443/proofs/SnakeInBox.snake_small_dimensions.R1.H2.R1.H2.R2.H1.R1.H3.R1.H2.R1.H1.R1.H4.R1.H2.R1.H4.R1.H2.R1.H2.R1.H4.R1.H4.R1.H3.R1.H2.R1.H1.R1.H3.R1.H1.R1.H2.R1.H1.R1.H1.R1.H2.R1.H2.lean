import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38299 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 8560280149878373056580) (lf 155653)) (node (lf 127005875364007) (lf 9298167905236374257692) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 105015708942384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194605) (lf 846767993437601828) (lf 7584194605) (lf 7584194605))) (node (node (lf 92368641532036) (lf 3219847) (lf 92368641532036) (lf 92368641532036)) (node (lf 59927477755949) (lf 7896134299634698403884) (lf 59927477755949) (lf 59927477755949)) (node (lf 134705007206611) (lf 108858899480639) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513980628) (lf 1098993765584617508) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 1335368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716799950965997588) (lf 123159664394326) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 68725987057693) (lf 1044909887320358920) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 882806686598234160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638229) (lf 927833887449874456) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 860288693830090772) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 891794094777827348) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 8560136028093227171896) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1044943972449714246) (lf 1335443)) (node (lf 57727112241161) (lf 113260972589096) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 882810542271004722) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 127550328537124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11611119755) (lf 878287698908119056) (lf 11611119755) (lf 11611119755)) (node (lf 1071961176664227982) (lf 117659421818926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650899) (lf 1564780) (lf 16577650899) (lf 16577650899)) (node (lf 16577650871) (lf 7305739406784581795878) (lf 16577650871) (lf 16577650871))) (node (node (lf 3691192343) (lf 16107724912) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418967) (lf 1080981565829988424) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008927827197329564) (lf 8117414143935113560072) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153060609204125884) (lf 990899676335603760) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 188431) (lf 927841584031383576) (lf 188431) (lf 188431)) (node (lf 516143) (lf 1099000914557960212) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 9002812830075578630164) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 909828287046959160) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3539297) (lf 134155183489116) (lf 1105927)) (node (lf 101166412513416) (lf 8043735271623384268840) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953392339) (lf 1004411580903374904) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 990893079265738788) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 117660831105048) (lf 11745239183) (lf 11745239183)) (node (lf 11216124826914660876304) (lf 1080963973643829302) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16644833492) (lf 6789068426640514777096) (lf 16644833492) (lf 16644833492)) (node (lf 141303956283577) (lf 8117513239619590307878) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345598984) (lf 774698305577123856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279021593) (lf 1004384089891045384) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695200) (lf 120955406614536) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 1099005860212703280) (lf 2056383) (lf 2056383))) (node (node (lf 2214830105) (lf 1117024657037197336) (lf 2214830105) (lf 2214830105)) (node (lf 116561454579844) (lf 111063492804644) (lf 116561454579844) (lf 116561454579844)) (node (lf 108807751488355205487820840) (lf 7453367392674450538516) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408175) (lf 882808888305942588) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852209159) (lf 3441009) (lf 40133852209159) (lf 40133852209159)) (node (lf 102816082649227) (lf 100067101294636) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 1004411581708681284) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727597867093) (lf 107759387836452) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731956873) (lf 954857689941966892) (lf 9731956873) (lf 9731956873)) (node (lf 4094058533) (lf 15033172040) (lf 4094058533) (lf 4094058533)) (node (lf 9224371956382669815962) (lf 891787497707962376) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 108863060230186) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 138548129792016) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 9127583752) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 9932406804) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 8117459203021131530290) (lf 17249050849) (lf 17249050849))) (node (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1004406082137194534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 115458653700116) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3506491) (lf 9003002003250161090620) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 9003056050843736145988) (lf 1106053)) (node (lf 8486322021408760414342) (lf 8855211866882985787432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315480645) (lf 1564720) (lf 7315480645) (lf 7315480645)) (node (lf 7584211023) (lf 93461709930532) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 9298113870836938735660) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 1099000917913403462) (lf 14832803989) (lf 14832803989)) (node (lf 8121147495) (lf 127550597431332) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677893637) (lf 13826023502) (lf 1677893637) (lf 1677893637)) (node (lf 65424633258007) (lf 123159932829786) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369885) (lf 8117369107938839773192) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245789) (lf 990893079265738800) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121508719763613) (lf 11543085080) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570745373) (lf 882810540257738772) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564517) (lf 990873288056373268) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 7453367412465659838520) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 127556905664586) (lf 1409359877)) (node (lf 31338833158153) (lf 123156577386536) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 11946156082) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186161) (lf 846774590507466788) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11611119749) (lf 1116999919636250640) (lf 11611119749) (lf 11611119749)) (node (lf 62125695688749) (lf 136351119769646) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650839) (lf 16375513183) (lf 16577650839) (lf 16577650839)) (node (lf 113643749955258445950943288) (lf 9002839861568947552294) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 16913031292) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1117024657037197384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232471708) (lf 107761266884616) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056863) (lf 990900775847247920) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 14227767320) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 12818186276) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 101165002326036) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 12348915768) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9003002015344788996178) (lf 9597689991)) (node (lf 1044936279962468488) (lf 9298113868637915480104) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120410819158163) (lf 945860937456959544) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 882808885621522468) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 13087506460) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 116560715481146) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 81372987424776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018089) (lf 11408900138) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107144219) (lf 9150359758868735950864) (lf 6107144219) (lf 6107144219)) (node (lf 16644513974) (lf 747672311309844488) (lf 16644513974) (lf 16644513974)) (node (lf 15101304993) (lf 8117513223126915891208) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 101167015591986) (lf 1958111) (lf 1958111))) (node (node (lf 6509830169) (lf 7822176177757792567324) (lf 6509830169) (lf 6509830169)) (node (lf 47834058006599) (lf 1826852) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205353373736) (lf 8560172037099036901396) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211569) (lf 8560181066288524214332) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 113261241024556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327135158293) (lf 14966882372) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 1044943972181000228) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1812111379) (lf 981891932693938220) (lf 1812111379) (lf 1812111379)) (node (lf 7852154917) (lf 116562057658446) (lf 7852154917) (lf 7852154917)) (node (lf 68725987057755) (lf 74774038741000) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 120957688315946) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164982626875818004) (lf 837755296490422296) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138001260109995) (lf 105012488142856) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 81371108507668) (lf 1990891) (lf 1990891)) (node (lf 1157563659344281824) (lf 11946262578) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 30239724216359) (lf 136349911810076) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 11140849702) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742763) (lf 134150351650836) (lf 7315742763) (lf 7315742763)) (node (lf 3195205) (lf 891820485607211076) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 120959567364166) (lf 1597573)) (node (lf 31338833174565) (lf 7822203205952626606120) (lf 31338833174565) (lf 31338833174565)) (node (lf 182526178721866) (lf 120959097602096) (lf 182526178721866) (lf 182526178721866)) (node (lf 16175194343) (lf 11408850980) (lf 16175194343) (lf 16175194343))) (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 91277957943849737030778894) (lf 9298167914032467279916) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206597) (lf 111063493083210) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130803) (lf 93469628776486) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407757334) (lf 136354475212896) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766869) (lf 7305739390291907379208) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224719037) (lf 882808885621522480) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14832607389) (lf 963864884028997656) (lf 14832607389) (lf 14832607389)) (node (lf 139100905906333) (lf 9932890132) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443547845) (lf 6789203541226405904404) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 8560172056890246201400) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3490139) (lf 990902975944425546) (lf 4630683653)) (node (lf 57728186064937) (lf 927833887450136616) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 105015306715186) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242032) (lf 990889780730806308) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 94568470151306) (lf 100066497314840) (lf 94568470151306) (lf 94568470151306)) (node (lf 26941055115281) (lf 12214403126) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711868629) (lf 1044956066809110620) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710125199416) (lf 107763280150566) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 963870385950048390) (lf 774698303697911824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655833) (lf 8265123246295321624660) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 9002893888271801679880) (lf 778319) (lf 778319)) (node (lf 909407) (lf 15570108464) (lf 909407) (lf 909407))) (node (node (lf 1269903) (lf 16107044888) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 105015708942372) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 9002839851673342902292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 9003002001051137835064) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267570048622626) (lf 8855446054063609479208) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 133605092909203) (lf 122607895412792) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443662515) (lf 103361341259812) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 1008913529384468508) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322978) (lf 136351925076026) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139083) (lf 9002677715489687502856) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 101166478721066) (lf 2056315) (lf 2056315))) (node (node (lf 10537361555) (lf 9664266256) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 801715506838388744) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 9003056017858387312648) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 7231970451485188653106) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813457) (lf 94568469331996) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 127556167467044) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 8117459186528457113620) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 115461338054716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869319544422404) (lf 3375481) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 123156845821996) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135043605) (lf 1099000917779185732) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 990902974870536228) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 11678277678) (lf 10403094675) (lf 10403094675)) (node (lf 7852236857) (lf 138552290541646) (lf 7852236857) (lf 7852236857)) (node (lf 8389369947) (lf 91268592222216) (lf 8389369947) (lf 8389369947)) (node (lf 68727732019293) (lf 1044928579286925354) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164998020239958036) (lf 981870486713761816) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 9224227824150620029082) (lf 105013292859412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 91269397528596) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 9003056040948131495986) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 1080949679992668188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237857281687560) (lf 105014769352746) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943787) (lf 990873289130475540) (lf 16040943787) (lf 16040943787)) (node (lf 3342661) (lf 9002920942854914785348) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 8117513257211776352326) (lf 1597575)) (node (lf 26940786663433) (lf 8855256902879259574312) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322920488879339946054) (lf 134155384815664) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943791) (lf 103358119936036) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 131403384938639) (lf 102266258800686) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 15570821224) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1044926379994775590) (lf 16577880279) (lf 16577880279))) (node (node (lf 116558232961156) (lf 15033983072) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 138555109113976) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890928797) (lf 9002839845076273135624) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975676) (lf 1098981670956531760) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 270351) (lf 1135001672419213336) (lf 270351) (lf 270351)) (node (lf 1135011022429847708) (lf 1044940126843371540) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274535) (lf 97866467393556) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 8560181064089500958776) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 14093746258) (lf 13221568645)) (node (lf 101716168335497) (lf 1080956277062434856) (lf 101716168335497) (lf 101716168335497)) (node (lf 102157552558725185994768402) (lf 1004406083345154104) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175186152) (lf 846777889042399268) (lf 16175186152) (lf 16175186152))) (node (node (lf 5301739535) (lf 13086818328) (lf 5301739535) (lf 5301739535)) (node (lf 11215841098488869093392) (lf 119858981978166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15034138836) (lf 134153237332076) (lf 15034138836) (lf 15034138836)) (node (lf 16712130793) (lf 120957419880486) (lf 16712130793) (lf 16712130793))) (node (node (lf 84626873552489231146975240) (lf 92368640737296) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 9150666044325327929434) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 111059801817096) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1098993765584617520) (lf 2105583) (lf 2105583))) (node (node (lf 1826967) (lf 131948912115736) (lf 1826967) (lf 1826967)) (node (lf 1613893) (lf 107764957872164) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 8560136008302017871892) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 107764756545596) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 96218878664843) (lf 9298275998224501112872) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929206032956583854226) (lf 12617244732) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 13153894436) (lf 16846315699) (lf 16846315699))) (node (node (lf 1225005488064806920) (lf 11543273516) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 4094107699) (lf 13825065032) (lf 4094107699) (lf 4094107699)) (node (lf 9224371956933029675210) (lf 801715503818375176) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 7453367404769078444074) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 119856431841296) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 882780300131205128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1925349) (lf 828743699055018004) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 846774593728774194) (lf 8658034785) (lf 8658034785))) (node (node (lf 352291) (lf 102265050841116) (lf 352291) (lf 352291)) (node (lf 127007486173319) (lf 134155384815652) (lf 127007486173319) (lf 127007486173319)) (node (lf 1117024664621465828) (lf 8117477200926966628372) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522871) (lf 134153036005436) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964965) (lf 981879282807144492) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916741) (lf 13288333382) (lf 14295916741) (lf 14295916741)) (node (lf 9298276040563618513108) (lf 15570108452) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 1080971125167358006) (lf 14161207443) (lf 14161207443)) (node (lf 4093943829) (lf 131955623329876) (lf 4093943829) (lf 4093943829)) (node (lf 68725987057749) (lf 828737101985349640) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 882803388063301680) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12684861595) (lf 774711497837576216) (lf 12684861595) (lf 12684861595)) (node (lf 4094124077) (lf 105013292957716) (lf 4094124077) (lf 4094124077)) (node (lf 7315726437) (lf 801722100888240148) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 7453331383668640809016) (lf 3227913) (lf 3227913))) (node (node (lf 100616656707719) (lf 9298113862040845713436) (lf 100616656707719) (lf 100616656707719)) (node (lf 99740291233317385788735498) (lf 909832139498405930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498567338) (lf 1098959680724369428) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3375433) (lf 13154222148) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90119) (lf 3375437) (lf 990899677409542212) (lf 90119)) (node (lf 6715398561535624495238) (lf 9150666010240467468316) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 122607894986800) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389500973) (lf 11140382756) (lf 8389500973) (lf 8389500973))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 9298086849239174463532) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330785941) (lf 108864469827654) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982748884) (lf 1044956066809085988) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1220629) (lf 589891) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 1098953083654111240) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672121417788) (lf 909828284765110320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 954855485616750616) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094009373) (lf 1004403881905946644) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 909808493555744788) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 846777892263657528) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3359063) (lf 9003056051943247773766) (lf 1597587)) (node (lf 31339370061861) (lf 116559507521576) (lf 31339370061861) (lf 31339370061861)) (node (lf 113813078204559) (lf 891817741525762098) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 7248150564) (lf 1974385) (lf 1974385))) (node (node (lf 10537279621) (lf 878301992559493136) (lf 10537279621) (lf 10537279621)) (node (lf 8781505959233624260750) (lf 119858445107246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134423) (lf 884831) (lf 14430134423) (lf 14430134423)) (node (lf 9150697582724241866934) (lf 101166210285606) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838675991) (lf 16644333688) (lf 5838675991) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 1008926169741606984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9298167940976811344028) (lf 8560136001704948105224) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056891) (lf 107759387836464) (lf 1056891) (lf 1056891))) (node (node (lf 778255) (lf 1080963973643681816) (lf 778255) (lf 778255)) (node (lf 1564859) (lf 122606686879780) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 6936804515414115024916) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 115461069619256) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 15570141288) (lf 2617319431)) (node (lf 127555698237606) (lf 8265096200508301541416) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605092925651) (lf 1004413779926663224) (lf 133605092925651) (lf 133605092925651)) (node (lf 8255348851) (lf 1044936275599491108) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892722831) (lf 119859854393368) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 9298167919530025418806) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 6936642379230459625480) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 828755793683021866) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428900450345582600) (lf 7822194185559232315408) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136901614297257) (lf 105012487553032) (lf 136901614297257) (lf 136901614297257)) (node (lf 12987084341976450695200) (lf 127552476479496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 134148204101680) (lf 2023663) (lf 2023663))) (node (node (lf 2214830097) (lf 6420223628153316507676) (lf 2214830097) (lf 2214830097)) (node (lf 125357547602052) (lf 122609103093796) (lf 125357547602052) (lf 125357547602052)) (node (lf 108807456308923179341512744) (lf 107762072190996) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457327) (lf 9002893916859104002108) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271621) (lf 3457393) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167055019) (lf 819749695013699628) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 13153894463) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389599349) (lf 1098986069003108388) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715081) (lf 954870334929666092) (lf 10805715081) (lf 10805715081)) (node (lf 4094058517) (lf 16107044936) (lf 4094058517) (lf 4094058517)) (node (lf 1810525) (lf 9127100424) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 8117459198623085019178) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 756690501989793816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 945860934235734024) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 945837291111481364) (lf 1990887) (lf 1990887)) (node (lf 17249018097) (lf 9002902918560800620594) (lf 17249018097) (lf 17249018097))) (node (node (lf 3020234789) (lf 119857237147676) (lf 3020234789) (lf 3020234789)) (node (lf 8486466157489704943750) (lf 1004410480183771174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621449384) (lf 120956211920916) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3350935) (lf 1098981670956924988) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1098986069003436100) (lf 1138821)) (node (lf 8486322024707295297670) (lf 9297933724652820332584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628107) (lf 778288) (lf 7315628107) (lf 7315628107)) (node (lf 7584210991) (lf 828755793682972708) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171595) (lf 3473789) (lf 1171595) (lf 1171595)) (node (lf 26941189349415) (lf 8043744281021662281772) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416773) (lf 13556768842) (lf 16443416773) (lf 16443416773)) (node (lf 8121147479) (lf 1099005860212703268) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704458261) (lf 14228414548) (lf 5704458261) (lf 5704458261)) (node (lf 93694038668630720082395158) (lf 131956025983066) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890978005) (lf 9002812823478508863496) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245757) (lf 1044936275599491120) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12684861589) (lf 94562832187416) (lf 12684861589) (lf 12684861589)) (node (lf 103916399599773) (lf 1004410478975811604) (lf 103916399599773) (lf 103916399599773)) (node (lf 6778560549) (lf 1044916484390125588) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 107764488110136) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 13556875338) (lf 2483101701)) (node (lf 57728185999397) (lf 131952670539816) (lf 57728185999397) (lf 57728185999397)) (node (lf 999912930287337614) (lf 990896933328093234) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 70926084153393) (lf 882803388063301668) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 774704907479498884) (lf 107212852920344) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 26941189333009) (lf 138550143057966) (lf 26941189333009) (lf 26941189333009)) (node (lf 118211661586583) (lf 115461539594322) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710259515448) (lf 103365233573926) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159239) (lf 131952334995528) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1135039055815114824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 7748515291257270468616) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 13556596784) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 14362001432) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 14965669924) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 7748461254658811691028) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 134152767569976) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 9003056064037875679324) (lf 10134560903)) (node (lf 127555698237576) (lf 8265123222106065813544) (lf 127555698237576) (lf 127555698237576)) (node (lf 133604958691475) (lf 990896933730746424) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577896691) (lf 12616957988) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 107212853280796) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 119859250413626) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 7748299118475156291592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018041) (lf 93465736511530) (lf 17249018041) (lf 17249018041))) (node (node (lf 3959644179) (lf 95667175669776) (lf 3959644179) (lf 3959644179)) (node (lf 136351858475176) (lf 1004393985495842824) (lf 136351858475176) (lf 136351858475176)) (node (lf 1153045214564941984) (lf 8560280116893024223240) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 8117396152626348228658) (lf 1958079) (lf 1958079))) (node (node (lf 6509830161) (lf 8043537106642709839900) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768226848834) (lf 115461539381284) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803303) (lf 882786898073387028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244337) (lf 111063291478076) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926082057) (lf 3277173) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 116559775957036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 1044942878508122180) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 108858899480612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 1008900885470511148) (lf 5570207763) (lf 5570207763)) (node (lf 7852154901) (lf 123159127523406) (lf 7852154901) (lf 7852154901)) (node (lf 53332555816989) (lf 1098953083654012936) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 127554758180906) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 10469212184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260109979) (lf 122604674187272) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 1098959680723779604) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 134152364916786) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 138548935098396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259970569) (lf 14966636582) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255266859) (lf 8117513229723985657876) (lf 8255266859) (lf 8255266859)) (node (lf 3227973) (lf 9002902928456405270596) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 127556637229126) (lf 1138823)) (node (lf 22542605918217) (lf 8264925063722461151272) (lf 22542605918217) (lf 22542605918217)) (node (lf 182526178721860) (lf 12818677808) (lf 182526178721860) (lf 182526178721860)) (node (lf 16175194319) (lf 990885382684229668) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 9150666019036560490540) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 14093639762) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 801731996492890150) (lf 16712130791) (lf 16712130791))) (node (node (lf 85771907383428) (lf 14631067738) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 138553498501216) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733455517) (lf 101164197019656) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224522429) (lf 12616958000) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8117414157133615939732) (lf 981879282806915096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916332482716) (lf 14966489108) (lf 103916332482716) (lf 103916332482716)) (node (lf 134155989721284) (lf 6936777493816350752788) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522841) (lf 882806689282687032) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 9003002010946742485066) (lf 4630814725)) (node (lf 57727649128457) (lf 954855485617012776) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 122607492759602) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323209264) (lf 1044932977064558628) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 94568470102148) (lf 1335320) (lf 94568470102148) (lf 94568470102148)) (node (lf 62125695672361) (lf 113261912113206) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950551) (lf 120959097733212) (lf 16711950551) (lf 16711950551)) (node (lf 136905775554793) (lf 8117450189224807006246) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759301653) (lf 9663873040) (lf 31337759301653) (lf 31337759301653)) (node (lf 8120639543) (lf 9298167936022699835476) (lf 8120639543) (lf 8120639543)) (node (lf 1843423) (lf 108860778528776) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 884784) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 16643981336) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 122607894986788) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 7231970434992514236436) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 1098979471933669432) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 9298167911833444024360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056162730178) (lf 1098983324787834936) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 1098981670956531748) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 11275624488) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177395601554) (lf 138550948364346) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733373595) (lf 747672307484622856) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615723) (lf 828755797172748330) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361547) (lf 113259361976336) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 860288693024784392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 765693303332306964) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 103366038880306) (lf 8658067569) (lf 8658067569))) (node (node (lf 123156108116112) (lf 7822194192156302082076) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217821735768159698950) (lf 12818677796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388457) (lf 8560181044298291658772) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408183) (lf 120958896275516) (lf 3408183) (lf 3408183)))) (node (node (node (lf 92918464454791) (lf 3408249) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538393350187) (lf 131952938975276) (lf 33538393350187) (lf 33538393350187)) (node (lf 12544308438262509879316) (lf 909835989198389318) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028053) (lf 111057922768932) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 3825508373) (lf 117661971955796) (lf 3825508373) (lf 3825508373)) (node (lf 6241869853) (lf 93467615510536) (lf 6241869853) (lf 6241869853)) (node (lf 68727732019261) (lf 1098971775352274986) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361557) (lf 1008892084880637976) (lf 10537361557) (lf 10537361557)) (node (lf 9224227824150619963546) (lf 122605478903828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1597603) (lf 747678909252026388) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 1098976173398786098) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 8043735265026314502172) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477237857281671176) (lf 860285396771553322) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16846250187) (lf 9003001981259928535060) (lf 16846250187) (lf 16846250187)) (node (lf 3162439) (lf 115461874925636) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3293523) (lf 8560280150977884684358) (lf 1204363)) (node (lf 57727649128487) (lf 102265856147496) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322848423038629232654) (lf 1004403883919212594) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040911055) (lf 107756703318052) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 11677532206) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 15570108511) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 6789203551122010554406) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848892909928580) (lf 16107044899) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 1080977167783411784) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 7231970428395444469768) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 909834881834975280) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778273) (lf 819750793317302296) (lf 778273) (lf 778273)) (node (lf 138551150084252) (lf 105013293449236) (lf 138551150084252) (lf 138551150084252)) (node (lf 6912794663) (lf 8117369114535909539860) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 9002902921859335503928) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1220741) (lf 3473761) (lf 134154512400466) (lf 1220741)) (node (lf 128105521160359) (lf 1134999473396187176) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438002440724053245970) (lf 882810542673657912) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181843694) (lf 882806686598234148) (lf 17181843694) (lf 17181843694))) (node (node (lf 5301985295) (lf 113262784528408) (lf 5301985295) (lf 5301985295)) (node (lf 11216124826914795126824) (lf 123157516910646) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 136354475983060) (lf 666607514057605128) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130745) (lf 127554489745446) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330320810210796666888) (lf 8855193839290336739344) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825541145) (lf 9298276025712291807322) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 8117477194329896861704) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 1044956066809086000) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 1008926169741606936) (lf 1564815) (lf 1564815)) (node (lf 5704851525) (lf 122608700391460) (lf 5704851525) (lf 5704851525)) (node (lf 66528037642281) (lf 846758101054357524) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 7748515319844572790844) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 129204361732267) (lf 95669054717996) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206034056095482002) (lf 122608163848252) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 945863679390810148) (lf 16309182643) (lf 16309182643))) (node (node (lf 1225005489071464462) (lf 13087637548) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 3825623077) (lf 14227767368) (lf 3825623077) (lf 3825623077)) (node (lf 8191345281055680184474) (lf 828737101985251336) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 107763548586026) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 123154966773776) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 891817738707189768) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 846758097832935444) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 9002857882564526833714) (lf 8657969249) (lf 8657969249))) (node (node (lf 417827) (lf 10469572636) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 122606686961702) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9150666052579048063144) (lf 8560199058696801173524) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359035) (lf 9002956967253887303740) (lf 3359035) (lf 3359035)))) (node (node (node (lf 756683911430455428) (lf 3506553) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723179) (lf 1080958476085690412) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416787) (lf 14966898758) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982863588) (lf 884772) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 12483584058) (lf 12013756563) (lf 12013756563)) (node (lf 7852236837) (lf 136353669906516) (lf 7852236837) (lf 7852236837)) (node (lf 53332555767837) (lf 846751500763267080) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 11945787440) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832345243) (lf 783718697226534936) (lf 14832345243) (lf 14832345243)) (node (lf 4094124061) (lf 81370236190740) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 828743699055116308) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 103366441533496) (lf 3293449) (lf 3293449))) (node (node (lf 127005875314855) (lf 8265123215508996046876) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 105014769844266) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742765) (lf 91262686642212) (lf 7315742765) (lf 7315742765)) (node (lf 3424585) (lf 134153572876356) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 9003002007648207601732) (lf 155655)) (node (lf 8486322024707362447522) (lf 94569274638376) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 122608834625584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630630956) (lf 1044926379994693668) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2885902347) (lf 3391869) (lf 2885902347) (lf 2885902347)) (node (lf 12684992683) (lf 7896161321232462676012) (lf 12684992683) (lf 12684992683)) (node (lf 14832804037) (lf 122608834936902) (lf 14832804037) (lf 14832804037)) (node (lf 2023543) (lf 120953527566372) (lf 2023543) (lf 2023543))) (node (node (lf 1946361877) (lf 1597512) (lf 1946361877) (lf 1946361877)) (node (lf 31339772796967) (lf 136353804124246) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241820701) (lf 6789203534629336137736) (lf 6241820701) (lf 6241820701)) (node (lf 114852565098911132447113276) (lf 12348489776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12684894365) (lf 1008898681950502936) (lf 12684894365) (lf 12684894365)) (node (lf 8389107757) (lf 860290892853379092) (lf 8389107757) (lf 8389107757)) (node (lf 7315693605) (lf 9932505108) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 9002857885863061717048) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 115462277578826) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 117659019165736) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532717199) (lf 1004411580500721714) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 134148203610148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11611021445) (lf 10939924496) (lf 11611021445) (lf 11611021445)) (node (lf 26941189365801) (lf 123156980039726) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650887) (lf 1826924) (lf 16577650887) (lf 16577650887)) (node (lf 2039929) (lf 8560118003799113007142) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 16644595832) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 1080983764853276744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 7305793433487435923464) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056887) (lf 1098986069003108400) (lf 1056887) (lf 1056887))) (node (node (lf 86441664369572614215221262) (lf 589848) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 105014769303588) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 7231952420594004721684) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 120958627840056) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3195235) (lf 134155988795496) (lf 4764803079)) (node (lf 127554691580040) (lf 8855392010868080934952) (lf 127554691580040) (lf 127554691580040)) (node (lf 118211795902611) (lf 12819300408) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679251) (lf 101162317971492) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 131954482479128) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 9150666024534118629430) (lf 3959873587) (lf 3959873587)) (node (lf 67626206978123) (lf 7231790284410349322248) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905641238713) (lf 846770192460939306) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 7895981161854204739600) (lf 1269787) (lf 1269787)) (node (lf 12416630952) (lf 74773166325768) (lf 12416630952) (lf 12416630952)) (node (lf 1585337444088922144) (lf 9127690248) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 6936804531906789441586) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 92369446043676) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276495052932) (lf 1564708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751456828358694338600) (lf 7748515297854340235284) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506479) (lf 108864268189756) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327135158341) (lf 13154902084) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131093) (lf 13288128548) (lf 8121131093) (lf 8121131093))) (node (node (lf 87970662170760) (lf 963877534184423468) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852236851) (lf 16643981384) (lf 7852236851) (lf 7852236851)) (node (lf 53332555817045) (lf 990866690986508296) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 891806191956049962) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 774704900767711256) (lf 1286173) (lf 1286173)) (node (lf 138001394393243) (lf 990896930509520904) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892547) (lf 990873288056274964) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 120958225186866) (lf 17249018081) (lf 17249018081))) (node (node (lf 88255274378863047984037892) (lf 123155772080156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 1004413778718703654) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 127553281785876) (lf 1925227) (lf 1925227)) (node (lf 3547567) (lf 108864805060676) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 111063962566726) (lf 1204357)) (node (lf 1384489) (lf 6715398561528040243240) (lf 1384489) (lf 1384489)) (node (lf 7315628101) (lf 115461539381296) (lf 7315628101) (lf 7315628101)) (node (lf 7449731119) (lf 846770192460890148) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269899) (lf 3506557) (lf 1269899) (lf 1269899)) (node (lf 91277957943850287122169870) (lf 9298122878036193493036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295802005) (lf 14966931530) (lf 14295802005) (lf 14295802005)) (node (lf 8121147447) (lf 134148204101668) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704491029) (lf 14228676692) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407855654) (lf 136354072559706) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218715) (lf 6936804508817045258248) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 101162317971504) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832345237) (lf 927836086473162776) (lf 14832345237) (lf 14832345237)) (node (lf 139100906021037) (lf 1004411578487455764) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443580645) (lf 81371108605972) (lf 16443580645) (lf 16443580645)) (node (lf 3408153) (lf 7748515317645549535288) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 134153975529546) (lf 4630585349)) (node (lf 57727112224777) (lf 136350717116456) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 990889780932476978) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 891810587452260388) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571773572) (lf 107213926793240) (lf 85771571773572) (lf 85771571773572)) (node (lf 62125695688745) (lf 8265069182209072152622) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798001593970114710) (lf 1098993770618060882) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164280) (lf 8560136018197622521894) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642887) (lf 1008926176385433690) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 1135043453861691464) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 8117450172732132589576) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 111057922768944) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 14630469656) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 105015306240036) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 8560117993903508357140) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 9002956965054864048184) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3424615) (lf 1098999263142969436) (lf 11208302727)) (node (lf 1400875) (lf 8855419032465845207080) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 1044940129259290680) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 990895278289027108) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 927848736091652124) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 123157785346106) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 8117233999950018412552) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712016057) (lf 6789203553321033809962) (lf 16712016057) (lf 16712016057))) (node (node (lf 6107389979) (lf 100065222246416) (lf 6107389979) (lf 6107389979)) (node (lf 16644513960) (lf 860280996443275272) (lf 16644513960) (lf 16644513960)) (node (lf 843877) (lf 9003001974662858768392) (lf 843877) (lf 843877)) (node (lf 9445859000902036996286) (lf 828760195219259442) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813393) (lf 8264898035527627112476) (lf 10805813393) (lf 10805813393)) (node (lf 98530627489893313900199942) (lf 122609640030244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 9002893894868871446548) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260721) (lf 8117477222917199183932) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79790579942186610048679940) (lf 3309941) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8633913991695749628042) (lf 117659287601196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 107764958199876) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 1098987168514752548) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570453523) (lf 1135001675037114412) (lf 5570453523) (lf 5570453523)) (node (lf 4094107685) (lf 131955220676686) (lf 4094107685) (lf 4094107685)) (node (lf 6241869909) (lf 6789149491433807593480) (lf 6241869909) (lf 6241869909)) (node (lf 9298289549712696230074) (lf 11409391658) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164998020239958042) (lf 85766739034136) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 7010609527555859234970) (lf 1098983321566609416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 747678905225494548) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 8560280139982768406578) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553314) (lf 954848888547246108) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1477237857281687620) (lf 122606687453222) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7181262891) (lf 9002956945263654748180) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 111063828348996) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 13288439878) (lf 1204359)) (node (lf 57727112241189) (lf 9297942731852075089960) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 14966161456) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 97859890708516) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971431) (lf 9298276000423524368428) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 14764728412) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 828753594659766310) (lf 16712130775) (lf 16712130775))) (node (node (lf 954848892909928580) (lf 14631329882) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 136355548954736) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 8560117987306438590472) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 1044938474622779440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270363) (lf 1008900880973791256) (lf 270363) (lf 270363)) (node (lf 138551150198956) (lf 1004418175557320724) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 7231925398996240449556) (lf 1892455) (lf 1892455)) (node (lf 3244315) (lf 9002893914660080746552) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122437) (lf 3375457) (lf 120960372670546) (lf 1122437)) (node (lf 57728185999369) (lf 981877083783888936) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 1098983324385181746) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132188991536) (lf 97863783039012) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 94568470151300) (lf 1597464) (lf 94568470151300) (lf 94568470151300)) (node (lf 62125695672337) (lf 116560447045686) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950549) (lf 1098999268176199772) (lf 16711950549) (lf 16711950549)) (node (lf 16712130805) (lf 108862791794726) (lf 16712130805) (lf 16712130805))) (node (node (lf 31337759301641) (lf 85771570872336) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772715033) (lf 9150666041026793046100) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 891787500258377736) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 16375513136) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 16912449560) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 105015977410596) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 7453331363877431509012) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211559) (lf 7305793462074738245692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 9150666016837537234984) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8043744303020015894674) (lf 1099000916973879352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 891820483057057828) (lf 16577880243) (lf 16577880243))) (node (node (lf 26940249612297) (lf 13087604776) (lf 26940249612297) (lf 26940249612297)) (node (lf 1089973376418857106) (lf 954865381221662778) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407855819) (lf 765686706262540296) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 9002839863767970807850) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 116557896908816) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 828737104602660872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 81367081975828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 8117414167024857743410) (lf 8658067553) (lf 8658067553))) (node (node (lf 303139) (lf 95667980976156) (lf 303139) (lf 303139)) (node (lf 127008023109831) (lf 14966161444) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 9002902902068126203924) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 127555966140476) (lf 3424567) (lf 3424567)))) (node (node (node (lf 92918464454789) (lf 3424633) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416811) (lf 136350985551916) (lf 59926672416811) (lf 59926672416811)) (node (lf 12544308438262509764628) (lf 1004413780866187334) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905641205973) (lf 14093533220) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161191059) (lf 12215148598) (lf 14161191059) (lf 14161191059)) (node (lf 7852204069) (lf 119860995244116) (lf 7852204069) (lf 7852204069)) (node (lf 68725718605853) (lf 8117333079141820743688) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 828760191729549360) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914386186389) (lf 1080949679992307736) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 747678908379611156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 93468420816916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 7231970454783723536440) (lf 3178761) (lf 3178761))) (node (node (lf 96218610196615) (lf 8265096193911231774748) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 860288695306485802) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 1044916484659019796) (lf 16846250155) (lf 16846250155)) (node (lf 3211591) (lf 120959433146436) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 990900776921169990) (lf 1335435)) (node (lf 31338833174537) (lf 8264979106917989695528) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339945998) (lf 860290894866645042) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 393252) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279627) (lf 89619861536784) (lf 10537279627) (lf 10537279627)) (node (lf 1071961176664260774) (lf 113261375242286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 15571083368) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 97867675353126) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747780) (lf 16107462768) (lf 116558702747780) (lf 116558702747780)) (node (lf 100617327796375) (lf 1080980466318344264) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053717661) (lf 7305757404690416893960) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606779068) (lf 13153894448) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 221207) (lf 11677319192) (lf 221207) (lf 221207)) (node (lf 516155) (lf 81371108990996) (lf 516155) (lf 516155)) (node (lf 108203214782563847118569510) (lf 8560090972305744085012) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3473693) (lf 111063023042616) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1613957) (lf 3490145) (lf 127558113624156) (lf 1613957)) (node (lf 128104447402121) (lf 7822347321140702724136) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020455122562727954) (lf 1004410481391730744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541480) (lf 891813885987192868) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731956875) (lf 116559171977240) (lf 9731956875) (lf 9731956875)) (node (lf 91882494582086001678942224) (lf 131953610063926) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16644751572) (lf 666607514862911496) (lf 16644751572) (lf 16644751572)) (node (lf 141303956283625) (lf 11140956198) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345598996) (lf 6715389541134645952528) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639529) (lf 9298276029010826690656) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088922204) (lf 8560199052099731406856) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 120953527566384) (lf 2056439) (lf 2056439))) (node (node (lf 8191210140627507527822) (lf 1135026961187029016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 97926681115941660810297348) (lf 108864469516324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129453998121) (lf 9002857866071852417044) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326251) (lf 8117450201319434911804) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 8264925065921484406828) (lf 102815948431499) (lf 102815948431499)) (node (lf 1744981) (lf 1098983325056270396) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 990899676335603748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035244966473436872712) (lf 927836092177694764) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 3825623061) (lf 14362001480) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029675162) (lf 846751500763168776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 8117450191423830261802) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 131951059927056) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 1004411577682149384) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 882786895388770324) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 107764085456946) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368227) (lf 113260167282716) (lf 1368227) (lf 1368227)) (node (lf 963883583311200390) (lf 1004400584578973734) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 909808495837659156) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3391803) (lf 8560280145480326545468) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92368171745412) (lf 3539321) (lf 92368171745412) (lf 92368171745412)) (node (lf 33538393350181) (lf 1116987273641525292) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916693) (lf 945864786217418822) (lf 14295916693) (lf 14295916693)) (node (lf 1135043461982863572) (lf 16375513124) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161240211) (lf 13087752250) (lf 14161240211) (lf 14161240211)) (node (lf 7852236821) (lf 138552693194836) (lf 7852236821) (lf 7852236821)) (node (lf 8389402717) (lf 9127198728) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419804) (lf 1098976173398310960) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719730843) (lf 11274616856) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107771) (lf 860285395295158292) (lf 8389107771) (lf 8389107771)) (node (lf 7047258181) (lf 846758097833033748) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 7748479288848530505784) (lf 3326217) (lf 3326217))) (node (node (lf 127004935774343) (lf 9298140883638609985564) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053962173398212802) (lf 1098983323848310826) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389533805) (lf 801731996492808228) (lf 8389533805) (lf 8389533805)) (node (lf 3457353) (lf 8117513256112264724548) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 1044942872938086468) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 774711499716657192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241738821) (lf 111063492804656) (lf 6241738821) (lf 6241738821)) (node (lf 1957999) (lf 1098969576328445988) (lf 1957999) (lf 1957999))) (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (node (lf 12617883818) (lf 9150539918246993887276) (lf 12617883818) (lf 12617883818)) (node (lf 16443482325) (lf 1098987173548294214) (lf 16443482325) (lf 16443482325)) (node (lf 8121147507) (lf 1098999263142838308) (lf 8121147507) (lf 8121147507))) (node (node (lf 46731190542357) (lf 13825761358) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 138552827412566) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 97865662087176) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792886373586534460) (lf 945857082320945200) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14832378013) (lf 1080956277062172696) (lf 14832378013) (lf 14832378013)) (node (lf 8389107741) (lf 1004406080929234964) (lf 8389107741) (lf 8389107741)) (node (lf 7852564549) (lf 945837291111579668) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 7305793459875714990136) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3473751) (lf 120959835799626) (lf 1089541)) (node (lf 57727649128485) (lf 119858042454056) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405532684431) (lf 12819251250) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722695729) (lf 828760191729549348) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11611119761) (lf 13087408144) (lf 11611119761) (lf 11611119761)) (node (lf 26941189365777) (lf 131953073193006) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430036119) (lf 16376127604) (lf 14430036119) (lf 14430036119)) (node (lf 66528440393785) (lf 828753598149492774) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1135030259721961544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 7453367386077380771848) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056879) (lf 13288128560) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 13825064984) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 122606955348004) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 7453313349478921994260) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 127555697705016) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3228003) (lf 16375513196) (lf 4765048839)) (node (lf 1044936279962468488) (lf 9150539916047970631720) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361361107) (lf 12348809272) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 1098979471933243428) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 878296495806578716) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 12482838586) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398212635) (lf 7305577260705321746440) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114361) (lf 882798990016774186) (lf 16712114361) (lf 16712114361))) (node (node (lf 3959660571) (lf 8264916043329066860560) (lf 3959660571) (lf 3959660571)) (node (lf 136351858475176) (lf 122604673597448) (lf 136351858475176) (lf 136351858475176)) (node (lf 17248821469) (lf 134149546344456) (lf 17248821469) (lf 17248821469)) (node (lf 2023615) (lf 7231952437086679138354) (lf 2023615) (lf 2023615))) (node (node (lf 2214797329) (lf 756690504137375772) (lf 2214797329) (lf 2214797329)) (node (lf 1630279) (lf 778276) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 8117450179329202356244) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178801) (lf 8117459208518689669180) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695816810658) (lf 11543314476) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 46734814781461) (lf 13154115652) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 990900775847247908) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 981879287706239020) (lf 1204243) (lf 1204243)) (node (lf 3422855189) (lf 16912449608) (lf 3422855189) (lf 3422855189)) (node (lf 6510321755) (lf 1044909887320260616) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 909820590465564714) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478020867438799962132) (lf 783712100156669976) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 102816351084699) (lf 1044909887320743944) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 1044916484390027284) (lf 1892515) (lf 1892515)) (node (lf 17248952545) (lf 127555295051826) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 12819152934) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 9932996628) (lf 7315742795) (lf 7315742795)) (node (lf 3178821) (lf 8117459212916736180292) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 8117477228414757322822) (lf 1335429)) (node (lf 26940786663461) (lf 95668786282536) (lf 26940786663461) (lf 26940786663461)) (node (lf 182525104832580) (lf 115455096930352) (lf 182525104832580) (lf 182525104832580)) (node (lf 16175194347) (lf 909820588183601188) (lf 16175194347) (lf 16175194347))) (node (node (lf 1400971) (lf 3539325) (lf 1400971) (lf 1400971)) (node (lf 91277957943850287122137102) (lf 9298140892434703007788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16443416725) (lf 990902981514461258) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 765703199339659302) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 14362632278) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 131956428636256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 7231952413996934955016) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 1098979471933243440) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121508719730837) (lf 954857684640038936) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 12819005460) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 1098959680723877908) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 8117450199120411656248) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3473755) (lf 8117513259410799607882) (lf 2483200005)) (node (lf 31339370061833) (lf 138549740404776) (lf 31339370061833) (lf 31339370061833)) (node (lf 1071978770998018190) (lf 1044940128856637490) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577312605488510992432) (lf 11945787428) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 94567664795780) (lf 95668450738200) (lf 94567664795780) (lf 94567664795780)) (node (lf 62125695688721) (lf 9150539919346505515054) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101255893) (lf 1099000918718709842) (lf 15101255893) (lf 15101255893)) (node (lf 13872528070710259417144) (lf 846767996659007526) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429905047) (lf 1117024662070427760) (lf 14429905047) (lf 14429905047)) (node (lf 3825655849) (lf 9150666037728258162766) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 882780301003620360) (lf 778327) (lf 778327)) (node (lf 974959) (lf 14764703792) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 15033171992) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 122607492284452) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 828743702544842772) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 990893080339775544) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 1099005860212736104) (lf 13355786375)) (node (lf 32438747504683) (lf 9298140890235679752232) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 105015709368376) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662547) (lf 1044938474622779428) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 981891931620196380) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 131953878499386) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439131) (lf 8559955857719852957704) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360888) (lf 97867943788586) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85232590957988797898440714) (lf 102264245534736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 860285394489851912) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1044909887589253128) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 9002839868166017318962) (lf 2105473) (lf 2105473))) (node (node (lf 15100813469) (lf 9297915703657241051164) (lf 15100813469) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 120959097602084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915945) (lf 108861583835156) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 909830486070214716) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 1098986074036666436) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 13556596772) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 1135014320024813612) (lf 10134659219) (lf 10134659219)) (node (lf 4094107669) (lf 136353267253326) (lf 4094107669) (lf 4094107669)) (node (lf 51133398294557) (lf 6936723444023752441864) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 990885383758381098) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020038606868) (lf 927827290380009496) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150620029098) (lf 1099000913752653832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 6789149498030877360148) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 9003001997752602951730) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 1008892084880998428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 1099000915765919782) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040943819) (lf 8560280123490093989908) (lf 16040943819) (lf 16040943819)) (node (lf 3293509) (lf 8117477227315245695044) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 134153707094086) (lf 1335431)) (node (lf 31339370061863) (lf 100066832859176) (lf 31339370061863) (lf 31339370061863)) (node (lf 61028197556295) (lf 134153237332016) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943823) (lf 101158828245028) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971407) (lf 100067235512366) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 14967079004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 11140464678) (lf 16712130743) (lf 16712130743))) (node (node (lf 116558702747794) (lf 15033720928) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669491) (lf 138554572243056) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218709) (lf 828737105475076104) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975708) (lf 103361341259824) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270359) (lf 1116987273641295896) (lf 270359) (lf 270359)) (node (lf 138551150198940) (lf 990896931314827284) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274567) (lf 7305712375291212873748) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 108863999754296) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 127557442535506) (lf 10000343173)) (node (lf 89464347826477860678565896) (lf 1008898681950765096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 102158438020456222141603906) (lf 1099000916571226162) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663541480) (lf 1098976173398310948) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154255887) (lf 10939334680) (lf 3154255887) (lf 3154255887)) (node (lf 62125695639569) (lf 117659958689846) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354475983060) (lf 1099005865245966440) (lf 136354475983060) (lf 136354475983060)) (node (lf 136905775554745) (lf 111061815083046) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31337759285257) (lf 6346436645261274316816) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 9298239993616737894484) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 9002902895471056437256) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 990907372917112880) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 116553870278680) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 122608163455012) (lf 1728707) (lf 1728707)) (node (lf 66527500738633) (lf 103364025614356) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227943) (lf 7453367414664683094076) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 13355901063) (lf 13355901063)) (node (lf 102816082665643) (lf 9298239969427482083368) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929188018558074372242) (lf 1004411581171810364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 909834881834975268) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 11544059948) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 1080966172667084858) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410684874907) (lf 74770012209160) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 846770195682263082) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 117657408552976) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 882810539452432392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 801722100888141844) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 8560136024794692288562) (lf 8658034801) (lf 8658034801))) (node (node (lf 319523) (lf 100066027552796) (lf 319523) (lf 319523)) (node (lf 118211393151111) (lf 134153237332004) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803241) (lf 111060607123476) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506487) (lf 12617351228) (lf 3506487) (lf 3506487)))) (node (node (node (lf 756683911430455428) (lf 3449251) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538124898341) (lf 138550008840236) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832804051) (lf 13289119814) (lf 14832804051) (lf 14832804051)) (node (lf 139104664461525) (lf 14764703780) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (node (lf 7852204053) (lf 123159530176596) (lf 7852204053) (lf 7852204053)) (node (lf 6510321749) (lf 765686710691774472) (lf 6510321749) (lf 6510321749)) (node (lf 68727329366077) (lf 846774590507466800) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230805) (lf 1134992876326060056) (lf 121506572230805) (lf 121506572230805)) (node (lf 1548349) (lf 860280997248581652) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 765693307761541140) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 7305757431078695960632) (lf 3211529) (lf 3211529))) (node (node (lf 127005338443943) (lf 8855392004271011168284) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107553867) (lf 860290894329774122) (lf 6107553867) (lf 6107553867)) (node (lf 15772246187) (lf 9003056024455457079316) (lf 15772246187) (lf 15772246187)) (node (lf 3342663) (lf 127556503011396) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 9003002008747719229510) (lf 1597579)) (node (lf 57728185999399) (lf 11274879016) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339913230) (lf 1004406082942500914) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 120952453464100) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611021451) (lf 107212047581200) (lf 11611021451) (lf 11611021451)) (node (lf 1071961176664260750) (lf 116559910174766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 884799) (lf 14430134471) (lf 14430134471)) (node (lf 16577781943) (lf 7231952430489609371686) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 1117009263874179144) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520916) (lf 103363220307976) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1139548161054572732) (lf 945863679390810160) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 221199) (lf 12214255640) (lf 221199) (lf 221199)) (node (lf 516151) (lf 1098983322371915796) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 801722104780570644) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 8117477220718175928376) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 14764834908) (lf 13221666949)) (node (lf 128105521160329) (lf 8265069178910537269288) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438020456222074355730) (lf 891817741928415288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17181843688) (lf 12348489764) (lf 17181843688) (lf 17181843688))) (node (node (lf 9731956871) (lf 116561319460888) (lf 9731956871) (lf 9731956871)) (node (lf 11216124826914795094032) (lf 136351656640566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16644833494) (lf 6567707497755597504520) (lf 16644833494) (lf 16644833494)) (node (lf 17249018101) (lf 134151559610406) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428896601853558792) (lf 94567664025616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 666607518017028104) (lf 8120639513) (lf 8120639513)) (node (lf 1585320401457348640) (lf 115457848393736) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056431) (lf 1098999263142838320) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 1135030259721961496) (lf 1318945) (lf 1318945)) (node (lf 125358554259650) (lf 122608834625572) (lf 125358554259650) (lf 125358554259650)) (node (lf 66527500509225) (lf 7305793440084505690132) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359023) (lf 8560172059089269456956) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3408241) (lf 13745036271623) (lf 13745036271623)) (node (lf 129205167038635) (lf 9297942734051098345516) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132995625029) (lf 1099000917242314812) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 1044942872669356068) (lf 2007157) (lf 2007157))) (node (node (lf 1225005489071464456) (lf 927848737165393964) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 7852204083) (lf 14630469704) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029609626) (lf 882780298319003656) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 882798992701292586) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 136349106503696) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 909832137216704520) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 891794094777729044) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 9002893911361545863218) (lf 17249050865) (lf 17249050865))) (node (node (lf 1400995) (lf 116558702215196) (lf 1400995) (lf 1400995)) (node (lf 1035941177349128326) (lf 1004403883113906214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 9002920916466635718676) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440955) (lf 990895279363031100) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92368641532038) (lf 3187075) (lf 92368641532038) (lf 92368641532038)) (node (lf 59926672416805) (lf 1135001672419442732) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785989) (lf 990900782491205702) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117027414004498644) (lf 990907372917112868) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161436819) (lf 589859) (lf 14161436819) (lf 14161436819)) (node (lf 7852040213) (lf 119861129461846) (lf 7852040213) (lf 7852040213)) (node (lf 6510321693) (lf 990866690986606600) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419772) (lf 846777889042399280) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805813397) (lf 92363808899096) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860077) (lf 1004400583371014164) (lf 68723570860077) (lf 68723570860077)) (node (lf 7047258149) (lf 882786895388868628) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 8117414170323392626744) (lf 3375377) (lf 3375377))) (node (node (lf 100617059360903) (lf 9150593952646429409308) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 105015306240048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727060930605) (lf 828753594659684388) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539273) (lf 9002956971651933814852) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p38299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xecc1f143df87660f7a1edc3b307b50f761d983dc88030ed42004403876a100a22cc3b708b1138629a84e089bb14d426e44db8a6a136a26fc53509bd41961da90648a9714cc2a55151876645da8a1c3b7228544a60ef91288ae715cc8a850cd83c24332854c3a52151464601e9084a11f07748474495807e12528c7c58d0cf546360728051040d462e09e918990721e3e43b878ea30f03d408d5185899e06f28c1c031077946062b1867a8f7321dc3dc47d590ee1f528bfc051037945f630a8636a2f7122408b45ad8b5a169436751798e9a0a640de517780b216bc1f15175819203140125173a1e645721dec3a9077941860ae9060a2e30ac4159895ca2df26945588335143d115e1db8456a2db0e9c0609096a2d711a47fe5169838a21040b587a18fca1e828b3c14d0db210d426451658dc20dba2a2c52b0a890f1601c83c4a2c716942ef51618c22183c2ba515f907221d643b8874a2bb14ac0e284fb0a810cde19b897d0672285a19bc341066e267a8adcaf9160610d458545db8b4a176a824cdf3200a119c82451598e6e1cf438b44578cb6115a8a7d14f1365455e3af8718a2ab2e84657846718e13f6e6de8fdb08ce3f0a79ccf251b1e119c79c445781fe115a8a9c3b50bee15d28a8c565003208221b8c3a306e11ef63f187bca29f28b419a8abea29b45048a2514b8a6e14cc25d514985ae0094130815d06e5451e39c871ca28b013410451438a6a14dc22951418b5a16a43a6513f84ae0dba89ec2af155144ee1db80f508ad44e63708370a1a31d7c8685137876e115a429c8530ef720cc3bd5135806e01f2899c329025601f2898c3b30b460f7a897c1dd0b4a0812896c0b7051d0dce1d18372a2570e8c3708372a25317dc04d826aa24f1d44331870085430e9c15051258afa1712891c29d2243187430c8574a23f0fac2be83bc84ab076404482548fdf20cc3f7511d8d8e0d3288dc7152233121c33e51179a9235342328d2ca22b15842b186eca0e316bc8385113821a05aa216c533018610b23c2c83b10ca1e1406d51118ea61b542fe84f10e0618c4887c885110e217a886c52b0eb6150a390c0a701421c840288024a21743bc3ae874ca213074487651078112094a882c2ad1295440e8818ff90b0e411a881c5810b063fea880c0ff08b50c3e1cf830e8eef1ddc3f450ff8766014c06683e2a1fb009483a82cb064d43ee04883fea1f3055c0a983fea1ef14dc83b802502a206f23dfc8930f7d35b66aa82131ad943d6295854302d243ce41b90f1910e1e62877c6dd0db615d2876c0c101c943ae70e8e97042633f205ac5ef0c4102c6058800b0169081e0ee8206a1d30244200507183ba41c2873cf3308123caa872c5f308020ff400e86e30ae9438e69490e19a8a34e62048d38a1bf1b7c28a871ca1bb052426550678a72033483350db8122100a86cc6e3088e137286bc51507221c7a41ec83f1079435601d90890049434e36c814d06a94346307874c878700fc1e150cf8ce61c6a866c65b01fe0b4a865c64b0aea1a4c33f50c98426431e0f290c580de430e3d5877791021dda860c6150c7542fe0c880b2a17b1d7c38b50bb84de02ca85cc82311261e2a85bc22d03c942d63b587e6a167089c13881e4a16302ac0b9817f037942be1b081bc8fd71fac42bc86f10ad42b60c280e3015542ae0c28179037942a6350812f064d429e0e281a50a821e8c4498834a14b1acc35e874ca147048c345814121431abc84fc791107e21ea84ec48f022d426e309863aa13306ac0d482a10e860ca284bc615054142561cf81210d1a0c4435787d1112621c208ec6df09b9045e08e800d022d020604780aa80ff0204004807ea1271764848c6b90d921d32846c3b52119423e2d2823b06320154104463fa112044a31cc6390e7218fa846c5f701361002845c5510b85422607880ef0379419e30f842c853f0e9c14f50538a72187c218427b84f6384a390c17302fe02840de80ef20a51c7e38f87350e41414e0ee80ad004a05cc0bf90529e3707848334ed988163c6a400c53908591fce43f88008ed71dac3f9479d8f3a201e4328806892b0ec424a4e0f8bd2179c70747bb90fe1eea40cc5e90bce3b623b9c773103121462cb83ce8edf1dbc42847f58ede1fd2843c3b1091a0f023dac8810f6912562c88494a10b0ec42c783c2892b12541e2429b874e0a6a841c48d21030ec41e247b390fe1eca83fc3b1078541f607a847d023541ee41d907990ca1e1283bc129025a009283ac12b024e0092839c6df02ae1372838c059041141be07982d28d0701cc03a80248cfb1a0c2ad867ca0db41b419f8333133d41b655f833113652b2e8368acb06f229bc2728a7095972b342728acaa0db29ac1bc8ac8a0d735146949069881a3502833c0f30ca20b4a832c15302ae100a831c1dd00321594105505d86260d220f2c1d503c93e160ee85630592082a7a7cf4f20ba3e1282bd05720c60b641768e2ea0c73d4c16d8e4aa0bb417472982db1eb5418639d873504ba0dca7a7cf4f05e20b641768e36a0b3416417882ed1c49417e39d873502aa0dc282ec2df05ea38a282dc921114e0abc4794f859f0a3d3e7a782e505f6389a7a7ce4705c23d3a82cce1705f63c3a7c2ce391e8a0ba47c250579e9238fc1708f7aa0ab0144829c0550379414601d811a9c1309ec14082831c11) (ReplayFast.packedGroup 6 0x854678524b905a20da924c0b901b5491e05c9106a48b3ccc1418e1ca42317f490851c38ec2470a921c767218149063af90c0a3a31cfc8e8523f858e00920a9c15102a61a0a91ec257225548ee05190f686af09340a38356a47305440a9802486af0e041ab52378242050291ac31d05a548ce416880aa4630554895522f82a2043c0c9522d8a8a46240a1522b8e6e1cf438e5229891e0462912c7612449489e07a847d02314896370871ca4471a643a6522187ee487e306841ca43b1b941b8921b8caa1d3290cc60d0519485e3b787aaa42b013c03c52138dbe143438e5211816e182c883520f84ae47440d8912aa2f345e406d520d8ff60fc2905c7552329482612b87350e720dcc0d891d0a40f0474866913886af1b5c1ab52058ece152a901c7fd10754806412849c81bb019c06e51ff907a14f28fec1cb00ce47ee2a29189028147e601e83c0a3ef0a6c150861904d547d63c78782a3e705b487888370a7d47c63d887f0a3df0eec8f6c3f71fd947ae36c91e987ee132a8f3c25b0bf1479683a8328a3c702ec20f51e18dd613828efc0a5013e00928eec4e109be110429451db8792476634791d7824a12728d7c609235d475601d80ac859b1b9416651d3817e0392166c159059a0dd28e8c257053d46e62fe87530a12052436a83f70e0646e426551cf8f361e3c09e51cd90561e5a447c7030f431e8444751cb818603928e4c14d0db20d5a8e3c04d040d44fe89f9194a38b169410351c3839e146c2a551c182ae137a8dfc4691fe546f62d783e0a377052427a86d5099546e63f1888ca33f467c318463582c21bac26f462f8c6a1c9c31751b7907a15128dac537088241ca8d9c0c1053d46c6060914ea35f02e420e51ad8b1a177a8d5c0352353024405951a782da46968799194a34718241e4841ea34343c43c6519fa32e15128cec3f7079240328cdd11f00f5466621a84c8a32f20f4433517990121dfa8b3c0c104ae453e30a829ea29b187c14f51498b46177a3f6c58f077d1dce3b987eca27f1c0c899c84d106d44b683d80dc8f7b1ef43d15123908620d288fc049009606f2423c1a5108d441e06d8631220b1e2443450fd8c2610ba03bc01300ed43d636a8864a1cb02e406e50dd8eaa14048ca50d188ca35fa867c6150539432607f865b05a942ce0048015023542c60f091488e4300ec39050ad874e45e2853c03b216142661d290fca12b14ac853489b874a44ca44cc3a72245225e0ee914c912b071487a4893805643222a0c7590a81224619c9094910f14b48b34885805a447a440c6dd21a121fe1d0912c90ef0e9c89f4337866e453a437c2b7220921ae2f6910690cb14b486e4863835a4262428c3ab10a120fe01a90ac90670ed487248318eba433a3f2c57f21650a361d0828c84a30764128425383b2094a1fcc3ad07f10f2e1d583ca87a30eac1e84311873e0c420f8c1d703e107b60eb81ec83df075c0f741eb83ae07aa147c3a1051d0c361cf830c86170e7c1854353873a0d4a148c3a1052110ee1d7843a879b0eac1e643cf87560f3a1e9c3ab07a510de1d78436887f0ebc21f4439875e10e2265c52d09951076298841c8f2b1f943ca47d98fca1f623c9c7e50f251e263f28788834b20fc0d24821907e20823cfc83f0f3d204641f88108fc720fc4184787907e1e1a3c8c83f0f211ec63f187b08efb1f8c3be481b9066206a42dc86510c5203e432880e8ffb21943fe47c390ca1f0a2cec8770b39207e43b881e8f9f21dc3e7482590ee20923fdc8770ff521364438884905b221c416481d910e2072402c88710091f7644387dc9087224c421477191261dc2415c8931055208e44988229013224c40447db91261f6a3e8c8930fa1212e42d886a829f21bc0a747cb90de1f2a3e4c8810f911e9643f87a4902b21fc40a4733912e1cca424c89b0e65211e44c8732908b2254399484391221cca2cec84d0b39155642385548f4f21142aa47a5908615523d1c84b0aa91e664248554834b1e940d247958f4e06923b8c7a30349053e3ca814e800f1dc4003476d8eda001a2a1c1c50a56150c41b88870f32051c0b588850dae1c0441a88930fb60bac1aa4359873a0d621aac39d06a90d5e1ce8356899314b4264449b8a5e126a24ec52f0939106e298841a883314c420c441f8a62107a21ec3af0879465629585408a7b14ac29e453f8a5614fa8b2c3a322c90f161d883c4823b14d408e51478e7e451a8a2c1dd2289454e0ef9152a2730e8c89c51938396443212ac5ed04a943e61da90f8a1f70ed487d51018cb6440286dc3b521b5434e1ce90d2a1d30ed487443c387620f0a86cc53521b1425e1d39096a2ef00f483f50838b1e420a839c51520e5421e01f9086853b0e9c14e42a3874e0a8a218c539086109960ef826484d3077c134426783be099a26cc53509b10f061d883c0877f0ec41df4405876a10121ffc3b507fd0ff61da83fca0df0784837442b8a7210aa214c539085110be29c842e864b0e941924329874a0ca2195c3a50655114e1db845286eb0e8c1ba436f87460dba1b6c3a306d908260ee8208840b0774102420b83ba082a135c1df04d50b3e0f082ce85a70784169445b876e116a22ac3b708a9080e0ee820287c30ecc1f044ad8a6e12b2191c3a506450c9e1d2832685af078416b42d183c20b4216ac1e105a909b60ef826c87c7)) (q (ReplayFast.packedGroup 6 0x2d0c5de8bd717a60f9498b804d0b2e08345d4820b0c4e158c2e1884f194210245e04ca18752076c9b78ba50bd232843d243d183b64d741d183a5074e0f44106822d040608145dc8bbd17ae2f4c02080130ac2158c2ca83a907d609b45d285e908122f04200841510a21fd465087a687a30f449ae8c7687a30f445e24ca18c922f2c1d283a7081a2f3c2408bf7899a024422c8403002a15841054625805a102431243d198ca00ac2cb83e9008a0eac1e888850fce1fc43f4876b0efa1ec43b7885100e201bc0f285c30b8a071c05c87570c02182415a910687a300ac1f48045074611741e88ca1081218940f282e705c209bc13c8b77267a2fda312c59707d201143d487af0f561dac3bd876f10a201c403785c3038e02e4313862522f10f462cb83ab03b60e8c1d283a726d64cfc047826f04da07942f285610ad21ea4105876b0f4a00541e88649093244dc655536f87460e9c9b6c5f7013609b29b5c409011e0e8c1d3826d04ca17dc137935f83ca1eac603876f195b189c2e14b6d97ce4d748bb85770b1e16441d383a50aae0814106820b009a0e8c2ac80130ab6005416b8b6d00120f049b58cad190612149af8c7f0806102c639536b97a232dc970c2e9185d32b61d183a704da32b45d28bfd05d22fca656ccad17ae2eb424682eb16e132b60ec8597075600ac9b58c35197211e42f48279195a079432492e0a6d70ba424682ff16f92db65b68b4305d22d3a9b4c00d21014d9e07586450875430e86181e48edb1fd43b6536584ca2fca9b1c26717e54d8640d87aea6bf1d040d98479090a13729aec3a5074e4d6e2d7805904154d6603c9357802602b21e5c59707954d5626690daa6a7013c1f053518b220efa248c59109214d3e3eb879102794d363278678892312441df534b87460e9407f865b05ad4d262c79318a10700fc841534790ae18129a2cb1526870ce455e534192be0a9c554533f87460e9c993533d83160e4a99dc1910e2d4ce632882d0a66f124c0c68116a66b006c08c5333874a4cc63668348a65f163433f532d874a4cae3638348a65306348285327811e0992992c6a506914c8e1f48597008a0f4289dc49f22754c8624f931f8b460f8298ec64901da10ea98dc0f502310f162c8848b07894c6601c907ea62f0e941d3804d04054a7e305929ea62b0e7436b8842a6270df456351f1a3e20792988c56307be1142987c1df03ba0a72228c45109594c363b185d70c6d486e32c921a861b1a34162833306194c2e36b8702a61336a47d582ff1c7d49be012917524dd4c1e2c89176a60b1d9c981c1d10a954c06337867722414bfe14f82a104b607dc2ba52fda2be1ac290fc0bb243d4bee39b87430c6d4be6345812309394bde41e87e3232a06542655295839602e494a8544a5eb058437584dca5171d5494552f38392019c91652f1817a02fc01252ef828e1b5c1aa52ed871a44aa975c69f06554ba63aa84e923294b9e27383f7204d49260e59248a5cb072c2a243118d1e049418852e38a0205b2970c7b10f454b7e1148e20a26744cc383488f8702223a420c84125be390c1128f0aa5bf08cc1168e16908333e468a822719b51f662a292d70fb2210296ec47b0959435604781df21a94b6e04780b2a5b307140a484eb234d03f619c80fca5af0ce4090868d062129662dc8a58a5ab04bc256497789d225da969c6d5227d4b460e48140a59f1a2c35540fd82424b1a07cc0fd01f206f2966c441097d27f627e84ff09ce27f2965c4fd09fe25da4fcc4fd09fe13dc4fc52c98016004c03e52c78eb247ee0e491faa58b002400980b2a587174c31c52c1874605540de52bf8a1e152a95ec15506e54aee39a863aa46f019c91b52359f0a48d292ac2690c2e495295cc61f019a10ba941c1252505472612791c8a56f4a347a752b5811e09a2918c38f24614ace0aa9138a563194433f5211829213bc88945e383861d4c90845e18bc2155c2f1523d82aa48f2957c0c903fe0a8209cc0350155034e0a3839d0386059c3cd87970f1e1dc40698138a53b4a740ad82cea55b010c0f852858c3e4a12955c29b255306dc19552a780ce050294ed0cd253a0b42952c5f504d54a8e08281c102d543760e290dca5431b54381529f855e18c28e7d1cf02e127fe27e850913fd4a7632c84dca53700dc03c4323824e0c8a130c29b04c241d294cd11f00f14a5e1639174a52b1074949c80f10754a4616290d2a51f13e40e4928a90930494424528d81e60b3a945d19522661c02424c52f073a1a3c162830f0fb2212222dc45b092d44fe3aa913ea51345d41505287876e0ed426d5285819a0a82941c68f061d4a0600a8112a34346840b35201a402203293fc795102549f684c8574a4f7056c0de527989be06c440052778f4205b2447c1470dae223c0b65275828647d68fa80d6a4e700ec05545438a02150a938c6271ecd49be12c829ea4d707cc14e829b0e8649aa936c1f3054249ae0db8328a4d307a41978e94a4cf095c8a6c0cd2299499619891fca4c701740f385b30491493e9278240a40b073c9025261a112046292fc6e904be0dca90ec3a32439497601b911f0049496e8999194a4b306c4072525780720f0292ac5f71001494e0798118a1cf439c78e52518ab215a433f524f81ca092c05f85cd041615d434d9098a47f097491f5179a2f21072926cd4319c6) (q (ReplayFast.packedGroup 6 0x2e6e35092d4972f004c2004b8983de0af43e587b6970b00ec08d8b7d803602ca5b8c20f03c91ed63da87aa90db2f143bb886d16e20b841738b8496e32df417c8c1c90db2f145c4877710d92d6e43886ae90db21b45cf8ba490db21b45b88b5b172e10345cd4b8997822e225e5c01b015d2f065e2877705ce30825dcc6c722352e965be82ff18692e7e17482e7173d2dc65cd82e7186110f6076843c96b70b9c2068c2a90db0e8c0c88715072d10f6324843c90b30abc0f747998d8e19f23bbc77716b64d2c5e58bb907460e941d382cf251a0b44073801b16e2158c32085690ab619441368bd7174a2ff442c8397072a06443cc8bcf0dea2f4a42ccbd717962ee45b8874107461cec377879910374cec1c9479988ce09bc5e985e910360ea40ed81d710b221b43cc86050cd2166431186a50bb22f4240dc467103610f4261840921b62f025fecbd716e20bf45da4b998f6607ba5adcb5b0b0e16046364b5b87460e946438583267232e23bbc2c30eee162c2c48b5a8eef2ff46418c2f182e1ddc17f83a3074a0be41678ca116ee31740c88c6f19712e0600980ae96f300d49ac4b77801a006c056477787460e945cc82d10eee2e043668b790ad231cc5bb855b0ac600cc0ed820f04e207943d687cb0bb2188c63e477787460e9499c832d0eed305e6418c17065a30fc65087778eee2e7a624c3a3072a029c1cb4c3f85e6305e6178c8317fa3264068934b245245e460b82ff19420e949988cb6982f076c0f38c4d18922d4c23382ff008630ec62983e70b1a30fc36185a3182d45e691483a3074a45e417f933918a545e6650917905fe32da914cb9926662e028bcc23f074a32ae366834a99430e8c1d293389933076c107820d074a0d146004c8785862d6a641c3a3074a4a3263fc28b14b531f614582ba98e70e8c1d387a298df103465a4c178482177a5fec3a3074a4a345c78c2f0066076c2cc83a3074a0e9c17f82cf05a2006c32085690ca209b45fe8c6f0fca305a637c3a903b6075c3d487a50bd232e2617c2c307460e949468b5b05fe2e22611c06f10a6170a5f3c2a7154d2ef62cb85c296db013494d4b65855e26725a1c64f226d1de62c6848b21011dde17a82ff1701076e5f383a5074e2db40ed912f047a308c3bb8b65185e1de4019802d16851de61d283a70b4a082c009800918de2f5c3bc80d118e602b23bcc3a5074e44bc11e85a504162d0c9ae8bbd07ce0104106806f0ef21f2c1d283a7225e16345d485a50416004c004820d18e602cc13782c10c462da2639c18d179e10345e94c6f874a0e9c2d2820b002a002417682db17ea307461a818b091e046a635c18b0165313e558833915c930be5b28777074a0e9c2d2820b002a00249148c6e96cb1ddc5b28c2296d31b0c2ec4b65874a2da41798b65173d2da61d28bd716cb1b0c836477798460e941d3912f041a08f49ae8b6516d2161c17a8bbd16862dc41f3802d026e11c43d3877707792d966118b6516d30bd45dc4b65874a0e9c2d2820b002a004c0208009225e083411d823d26ba313c617858716ca2da461d80d10cbe0e8c1d280ad03164ada5b4c3e718fe10346414b6596ca10345b44c4f874a0e9c2d2820b002a00240c68489023530ee01683bd0eee01ba617c45d0231308e1d283a7225e08ec62247bd88f644da2f6c5ed0f7a0952606c67f0d4a44925ffc33914c1076e5b681db17fe15fc2be8bb897ff31ac2c58bd083b72db40ed8be697ef048c9678bf3a13e04f25d6c2af153d2d3e2668452969b0e941a24851874a0d223d3c04500e118962b4867a8407002400a811883b7076c5fa87a704064b845e84203978a2fd49ae83a5074e0ba40198c2318620f943128203041a2d3c0f2827f17fd1e9e5dc82e91841076e0ed87a7169a4d741d183a5074e21445ad8bf5175a30c40198bf70ac21894101820d169e0794137827926c52d3e10685970f561dbc2e1862717fd18965fb856100660e8c1d38013009a09b45a78bf3045a189413c81e497ef00cc1d183a5074e0814105820d002601345a7862503ca09bc13c936497eb0e8c1d283a716c70b44167856316bf0054105485187460e944284b5b87460e945ad4b4d87460e945a68b5b98de4ce46104b5784da0a1a5a6d35d07460e941f2885198464ce464347a787460e9465b9339185d076e0ed8c988f47023c13643d183220a1a0edc3d11942076c5ab931704720b6c61d41db83b62da498b823905b6313a0edc4090f4e4dbc0ed85e9169a4c5c11c82db17e9076e20487a703b6190432487a28f4f00cc99e935d16be31cc8bc931707ca08349af47a3874a0e9c3d1820d0406081498b80130ac22d8c20184cd081a2d923d1d36f00664d741d283a70f462d6c5a68b6307ca09e40f287af0fde0ef4206845d17ee2d923d1c033267a4d741d283a7009a082c2ab8561195607943d687ab10ae1dbc3d18627181a10349aa8c108f47170c2e0860507ca1a943778c8718fa11ec33c41db881200cc1d4933d03b60e8c3d387a30fea1ec4428820d03ca0b6c137827922f244a45fa8239169921469ae83a5074e080c10293170082004c2b08b5b16be10041f2841510a14cf69ae83a5074e16542cb820b009a2d6a8bcc74107461d2c1d283a704de32ac2b085f90416004c1324cab87460e9c137827f04f2099c5f84ca187a24d741d283a71772) (ReplayFast.packedGroup 6 0x4f9646982a511ad4f8e0f081df27c30e549efc39b02aa0dd29eec00f002245829edc03d23514f6642082230462339a9ebc5e904a54f562668402a7a747dc132411ba112046a9e8c03702314f3e2c686c322c54f362cf85a10e994f1e28993c6861f1a3418753cb811e022c14f53c9a32a4a4c20f53c788824f12899c75b0bfa44cc86e53c582ae13729e1c03900f14f0617982f719d54efe035833525a14ef63a1873f0cba45829ddc5650aba17629dcc05707b94c4600a812926214ede2d383dea76b014c0de53b383f20ca296fc22f046a4b7a20dc0b908354eb60e680bf03794e7e15a8a669a4b34949cf92d507d23fda9cfd27f1a5134969cf927f1a494e7e96a8fe4a7330f947325385a02e0f948224f638b3207ba6eace2f1cfa0bac6b04bd197a20b9c17f8f6a97a32f446f44d979b2e0ba41738dd49b2f365c17f8f62a7074e0c7b882ff1b394e0e17482e71bed4b561f583e7202549fe6a183e51a6549ee90d82d4a4e714e406181bc9f9b07741d985af21dd3ef623d92d49f6f3edc20684091f993ede7de840b1f6d460e8c1810d020a26a28c1c96b0216277a63dc5f7013614542014c699bc639dc17f904098c3185c2ba4785855e02dc3c2919298b717fc3a98630988302e4304841e986702642698402982b023c1354c058e721cfc38b4c03828e0dec3ac81c509d6465441c8835106e21d43ed90f10d62434c175816a97df14d493d4bed82922f825f2c1c502d52f860e2816c97bf1d649674bab85fe0bac5d74b6b87ca460a5a5c6510cf50d1e1a38b4b18d117161778bb6898f14cc29b8c4117250f3e967882310e10d1e5d58347172612dc2478bd518a20b6c1768c33275a316a1a3cbab068e2f7c5ea4347898e0f942ca857d00624e141de87e90ede17142e187570d4a1fc43d88beb17aa079417982e7079e3144619834716d52f7e1138c14975726ec5d54bdd8eb24b625d5cbdd17be08ac1188baa97bf300c1138bb297bb131c1f2857d0b2a4e149cf8b9300620ef43f4876f0b86189c5d582f318050d1e11c83469747095c97644c7898e21525a5c48b2705215629b85391745131e9c18bdd17de2f945a5885507d6131c2468bdb85fe2e4a42acbdb17ca2d2c2ca8bdf005615fc641827f10aa1ec485b4bdf8a6e14e45f64bdd97c22f745c94bdb8a6e14e4602915117b52f7624784b717ba2f7a5f0c2f313762f7a263c5370a72131a5eec03b05da0b6c5f08bdd0316315e079811a984b0f740049080868f0c4c1a34be18a6e14e45f04be5a6ee31ea423c18b24e516562ca884717ca4e625eec5370a722f722cac5970b3216545ae8c6117be4ecc5f7848b184a0bcc93f4c258b2e2e4c93f82db05da30949d68c56a7670bd493f4c6198c216545ae85970b324ecc5f7848b0d8e164433f8651184a0b9c93f53b385fe49fa630cc6117254e4601c939093771b1c4dd4be198ae45445f04bdd984a45445ee4b5d8a6e14e41ed4b4b8a6e14e45ae91511695310624784b897cb14d429c840921f62f925efc5370a7231048a88bdea76308e48a247758f661dd293fc5370a7249fa9d7c18b02254eb6079818b20a112de36384b6a7574eac16d82ed183d4eae61c82e118351fde3be87f6896f14cc29b848f096d4ea618982d0a74f06349d2c5330a6a4e8e2448520a743063c08b539f891e4e0a9cec2d306e92cee2738b3aa28711ec8a144818902450a59bc665166d4e6e00d811aa73314dc29c85990b2e2fb2449c04311254e5e0798112a72b063c29053658b32010c11081eea16f15fc85b4c858afe07925f6cc8522a22fb2970c18f0a6614d424993648907120c970527f8b32165c5d1cba322a22efa63ac4850a411e9e29b85390f4d3186246938297cb14dc29c85990b2e2f948a88c7497c749fc20e48478a6e14e42cc8597098f2f8c8a88c60898b131c2628846a72700dc9c8c239271f013403e4bef8a6e14e45f791511911465e8cb8630a71b19449c5c0f305a94e2643a8844a70f121425c538588ba4e0e299853709714e060e48759232a4dfe8af86aea6fb048c0e48755231646529bdc1910e314da62ad9368a6f31b1c8a553778a6e14e49145375890a0efa9b9c375072d4dc629a853926d7026c2fb8404a6cb1c5429153638ca20b529afc72723294d7629b8535220126fe1ad8392937b0cac1a4403f807e123408c49bb8a6614dc25f497792ee26fc4dd8501137926fe27584f5137d486605d9218a6b31ac499ed15f0a794cee1c8871ca667465c31947a787ba0f6c004855720fd0f3e3f8877d079e1e9a998c28b03dd4b8629b853525c1450e3279142a5c303d422a5101876e440242cc5c310b201ba923c5330a6e1a9425f43cf8fd21dbc3f8877d0fce1dac2cb83cf008a170c0378609056a071c9235229809e0f728dec7550e0d45e6375816106e532de27e86ab22be4652656c1dd0485328602c91bc993314ac27c86610a82321e8af86aa92ef25c44bb89728f7b03e43de4c83846632b2639c3131f0a0b4a637c04703dd31b697a84dd02ae0e5a629cc5305d20bac65d4c53997e0bfc66c4c3f8dbe136261ac563041130be2fb84029843485c0f24c17846638925fec15709c12f5e260869509712f4e2cc804303dd2f461748d98879f165c1f48045079d2f3e18982089783165c1f485c48f6b1ed40f24ba5893212e25cfc31305a5)))) (q (q (ReplayFast.packedGroup 6 0xaa41598a0ea9872b8c1598a1e99a718a46698559288e0912a60c16106e952fe01e94869657180c59554bd9cae39cc73084071d09334e9fe8cd30c5152ee02c820699a752445158ae3136201ac669821b19cd52462ac9446a15f0154a484d318c5234c49fc40818c3e020485750a18d1a428491b5497815e5196062946499ab09d466a547598a633aaa23cd37052a4ad269bd4471cf534c669b8be712762b8ca3a858f0476187c69854758c3e09140fa8295276e51c6a38944784ea384269bd3fd0b1e0acc15482b51272252c11d861f12a234c67329497010344c40048080990f1cfc39c9446966f198c6438544829f198c59b4109961e2bb458a81cb01721d6420f92930a8903a60d894750535021e411945c80bf34dc6a883e51a61001e3318751017214c40e386ab10f621c43c88811034a4c54421813d0282107407480870daa0414084805f029e001aa5cc057094e0f82a5bc35d05a94a5e1e4901c84c34a5c0db8260a52f1d2c3a48743037a4a5c1955495839252525f3cbe712b952d60909264a92b1a340908759292942be85790fea85328ac1528aa6927750a48b8893aa92b151441c878f0faa21d4a5a477580521dd287fc61f0e961d241f190ff00265252a5ac30f027a0bac35554b38c4e3fe2857c61f0e961d2425393b70026032485754b19bce189c6f254af8216199418054ad8b7e390aa55c7510cc61aaaa54c04d00960caaa53c35b065552963ac947d83921512314c62914e5250e072842b039a4f6a314c9430c52529271ece7d05be38ba314d3fd294e2624a2c861f00ba163c2c6947d294239147238e3b285618a471e947b096212cc5388a6b08e248b2a52c94327fa5294a53c5d5286e38faa34d46914e952964a18a671312528466d94a380d62812a50c33b1409527e502833b131152761ad8c14815705e4055544580765112a4dc23f2825526609091faa92f1d2c3a4861f2262004c064949580ae42be8fb90af0535524e0049486a90b01f43a587490026447ca429418a9230c64104548f8d8e164a63fc5fd14fd250e9fe93f91286504c11f85d5047615643a18e0328924ad463f8e10a91b1f2c15c548b890a47e2a44c05907bd521e0468179016552161b091f69287250ca13823f27fb4ff473d4943a84e52142c6858f0baa08ec53a94871312520c53a943f0c3e155c6718e651cfa019c1ed8665095e250aa43d483287e187c3a5873f0e921ce47328e7d2262199433180130192015c5358a7723ee0a6c38b851d06c2074c0de5485a87e509c12281f50c3e4edca4193fd28e33a24a388ce8a9074e7c4a053fd8c4e39e2906c00b27f92036906880c9ccb338c72c83e71cc952060228c3aa8ff0f24534547d94ea51ac72286270bc2390aa3dca6914ce0f245365203a4061512a3cc335140951360e885590aae4424a2654778052337aa3ac361012e47daa39ca0500d6299aa38c3e91cd551be3ac9438a8db04144e8546b86822812a34c33314c1519e07b81bca8cb023c14d408183560614040829aa8c70414a30d18b0a89517e0c88c05284551761e4849ca8b724fc033939ea8b328141568a5aa8af04f4a2ac19d02cd514e204841ca8a3062c08b5415a82a21e2a27c51d0161513607280c30c41512e1f483eb1fd15126060941901ca30541ad81a91379214e429806ea88f145c38b54418e7e1ce4a1f81f3052a510438b819101560e4c00d808d2739510614a873f0e921ce43a18395073605540c2944121592a265448663150d51160c58113003602aaa21c105239f07048e75441a7f60dd2a1fca5b055e24faa1ec191016150ee5348a6f285b13c4818c3f720614fe69fc942d1cf550e69bf8544a86f29d4a1ac33f1311274e08589d2a85b50b42c68e78a867121c26054318d8e1302a16c73f0e721c64a168e4aa85f1a343574e57a85e39742058e56a85f10242068e70a85b0a045398281284550ae0279130a8530ac45155427927e0adc5025425a2be1512505c5fd1415508e2fe8a76a8430d044c4541f8eae1a34a0ec62d0d5e506e43a8860a833030414d54179076505642d862ca8271b342f05411962a0cfc4d8540f962e198c58a540d870a2aaaa05cb1528130aa4554540394ca0df453b53f99cf64fe4a015407818250160e680e4a807189c5395401811e02ba9f5c55b0ab2155c39f93eb06260b4c00a815904160a541b953ff831a2e129fec01300f14fee07b82d2a287450c9f553f98502392a9fbc02d07d61dd602193650eea01ba9faca0927e7180c52b53f1870a28ba9f7c12323f5216602783de8efb010c3f387f10fd21ecc3be876f10b14fb615785c2a7d71cfc1b78371052a4c5e04b8268a2870c4c44b47bd8ab6155c1898bcf002a0b5a390c1dd0e4117b68a187bc875b0eb42f6526fa61e49ba97fd12125fd48b60e4922ca5771cfc95d50998ade426264cc7511931320e2bc8c82a5a713a4969523580aa48d2971c1c525c54a3e3aa928ea46f071c91b454386fa150a44bd317112d49fe96a927ea7d3072c3c24bed89d62fb25b5c57d16d5488605d9220a3d705348f545418a5615029e7c23d279d4ece09593b29f7b1a847de50b7805642da228c69908a14bbe1c092eea27711f489d523d871a48f295fc1cf257d22161d4888490d7076443550fd818643f2839c53520e54f9e775828b1d753ad62cb85991d69) (q (ReplayFast.packedGroup 6 0x7b63ab873f0e72181c38c8a770cc63f6465490470d521bcc9c440e98ab2520c8568a75048a16348b8858f287e0a24106855d0aee155c3a5874913120d241818eab252e511404080e917a20c540de829721624fac1a78261004e07943d487bb0f6609442a881eca7d70e4c1ca93598322301294bc73f0e721c6453b86631a8e47fe033893ea2e316e43ab832d287e1d2c3a481a903560a6c60a808f214e47fc5309171131147fe39f87390e860cac1ad871914ee198c6f482f91fb145c634686af10f61e4491b893ea28742b4a1f913383e60d22755cebf05f60bfc75594451ae143fe7c58d1307ce3e5a858cedb1dc20f9c67950ada87e187ca41855b0e7e1ce42ea8245131207d49db8d250b2200f4a20871927d6500ca2d8d1e9d4f03eca5b4ddb869a3e425f0c0f908b129361e485b92041065e366948e832b18a45f081e328222f84314827d04fe09c45268fd72852187c2ac90e9032a442401a80b3011e3bb20cac61f14420744060855d0aae1d2c39f8749013a028c0cb819502f2064451781bd09be532483b8a2721fe289450f84f1252d29365f0862903c618a45f09429149a376c515861f04fe09f42ac873f0c0e0acc51489c50eb6071487484ff232a20dc41d90f1100a216c5f6816d082618b45138145077216cc26f85930cbe1c548998a2e9bb709fc13e8fd6949b50445f094290182187c314827104fe09f42ae85590aae1d2c39f8749039a0274051819721d2376ca4e819502f206440de84df299242b45268223041e3a9a856c2b3145225f45179171144d376e05181cd018215742ad85590e7e1d2476b8c15258205541b880f72162012ca034c5398a633441738d0a97c329cc6ed8be10c52281411194110ab2516430f8a69215a43a48a1850d14de0fdc7ce50ad8c5228141118be128463ea26edcbe10c522814a088a73044e088ca2c8a710eb6376c1bb91ff032a27440e284ff232a3e9441b90f117da05bca758a6e832b03042ae85570e961d240e6809d014605e41c781bd032e06526edc22704464d648ff4be194e62f843148a05041e50442ac94590c3e29a46ed949d13a242b487491430a1a145c5378a6b27fe0fdc0868dd6a287074439c854aa15b27441bb94590c3e29a40e8855714ee0e642fe91b914de05848568ebc9bb72814a2c861f14d22f8431482270ab21cfc39c914314ee1c6438e90e90b1a19dc286851b14d64ffc53789d1021a0fdc6ed5143a82218a4502822717c20744107822328762744a74838114ca1564a2691431d7a3aec37b94e6a9d3504c7ea543b8ea6516430f80c10aba15643a587490c0e0274051819721d229842fe862d10c21f541888a6d20ee06f40bd815728752f863148a05044e088ca0894e914e6156439f945914e2187c3ad935906ee52744e881c521d213fc8ca883721e205bc5f08bed028a29bc26f94eb8a22043453553598eb61cfc39c87190e3a197c33884e326b229d2a74c629140a29cc1138a7123ff47fc53b54e78b1a3afa8a1c73f0e921ce48a151ff8eb6181c2fe84fd0c5a47fc43354e5905647aa0cad4c923ed05be0b7819502e1509e33187530f361e7c43a888d224e1c1c3959426a9c700bc0f2549d818215740e6809d01460d140cbc74b0e9241d496081bd23ee05440ff802482871ac443d8791027f050c0cb813ea5fb4bf42a250af833a05aa856c73f0e921ce43a190af21593bcea7182ff05ce3bcca4e8f72a9c737e46bb82e9182a0d6c6cf54478a0243748798170a84f189c35441ef9fca3ac469480450b3607baa08c93b284e29ca2a1c7550a854fe61ef80c9053542fea5d80590c3e4eda702c499097d334e26084bf08ee12b24d1c9a3056a2704a6f46299c0a5044669862927f200d4a7180e3288e175411e8e3f281203a485f906ca88f38143148cd30ab2511c12154e3a7f24a64a0854e1856a2552a6fc2b512bd537613a8e0aa9b70564341549b83220e6a85fc55d0ab242fc935549192fa52161988a169c0b504431493f9006a24eca1480e101c65244a424ac58462085c70249c1867e24ca4d1c9c1067e0ccc4d149c1958a0cc44e0541199a618a4a4d949104812f9e5f382b50552252aa04d41105525024a6cc33f1339535e7d486271f4d535658789e717ba2c2aa67ca2b29970d044d854c980aa0822a4dc629293617842c794c32852187c49d8557280e399489883db00120054258811523063582a4dd3f90c52334c71f942929360cdc49d942901820394a488862a937187c2ac87390e861b3c2c886710736064487494bc9c5b28b41598b1499a7334ca4d8e2ca17f098460a47b79ec61edc3e582be9cdb12141e04e2da7f2334ca6780e101c6532c03a8073047218a42ac94c90aba15643a5874901d250640de8c15011e435483b835b0e7238b485f854a9c5b12fc3638dd49abf39b46af82eb1c59534e57182b512a102ae04680aaa99f334ca6593f9299e18a2a68c091015d533e11c94cea533483401a80ab2531533e9fe8be701d24a66906874b0e9200d441f9298a99b012c25653f39f7a12fa526c98714ae4fcc5288a4d22e30724969493b927645c415a8938a997532c9fc8cd30c5250a406080e3006a4e3ca4254cb80fe334e3148cd30ab2532695a8d36a98f2b8c698c2a91535334e9fc8d3119a6504c11d85d50ab21d0ca2454c5a26200240595429a852) (ReplayFast.packedGroup 6 0x48c8db8141a17205022f5c1c90bd550fe5f3943ea8770d24121542382420f24347849d104e20a44078793234606640a04ee1a386519405947b59dc20f9476d41958f6a06529c2d3851ff54e669cc8e58a36f048c8db541d833a22529a3d3470466089c67153479cf208946a152cd8242041485651b787921a2c24e4873909a21ca3ecc1c90fb146863ad85449b2f4e0c6b34d5f9b2e357a856c1c1234204f2853c757283941ae5588abf156a16e433283bb20113bce1dd8505020e371a748c50d09bd395612281f30692092a69cca71131207244c48a7114c229d43ad87d8993f16e49a34c6397ce50fc5394c03a85251645394a5d87d60fa472a494399c639641f58e788f6b0aa432187b515491fce082816e8c5316e42f5426193620656154899c8103508c5de40419286157c31481950082020413e827f04e229743f98239283201d403980c10abe15742ac874b0e7e1d24071808f182a43543418159037a098407b837106921b1c77947f38fe642b2429c04510a62ef23f9c23b0ab217543f940e981d2351252ec55f008218a4040827104fe06544a18a5d214e090a52eca5d047a50642c680730182157c2ae85590e961cfc3a480e328ca305486a868302b206f407b8ef306e1297685382409287157c314808104e209fc2ac885c90d74224098485da56a3bb23f9c7430fe520663a587490e860cac3ffc36703791fcea248fd68f932c142dc8adc8f6b072430385ea8d4f1a3419c86ae8c870aa4a6385b9155117ae3ad94170a89105628187068103020453943a981f606f2128c0c3075102060408a6683df427c0a040818102157c0ca8251047208fc196804100e60174106862903de0d0c4c48a610242167453881d1082a03442ae857705120304a0c82b90f921eac0f2802f0e961d2486a94b0882b156452d84150c4e3af495a828b1dd916763ad91fa83df0204128855f032a08e411f832d00820174068820d0c5215dc4c48a750b72105414482b90f921eac0f28033005e0fcc0f7813e882b156452d92b527cd0946533855f032a09442ea94d704a2157c0ca85d50e861ce436786710cea197c3148243008215642ab874b0e922624179833114c207cc31080c3082a07442a594b121124ca220ac98914e229ac53b875b0392151417984f91072207c1fcc3bb08e90946128943729ad0ea6046809124e652e421542558bfa2a32128d4370abe0654040823d00820344106855704aa0a2430f82b910b21f1c3d9825084ab156452d8ea3256a0a2c76841d583ca1eb43e582c0810302045394089a59a1302040c55f0082065431485590aee155c3a1944d0102092c2c785d514ce1ed431092b5018603940d480891a8a34a43ff84211a71022612585d514ea1d5c12081e70b1e16342d9820d03aa15dc303802b03ca1ea40448ca3193e3fe47d490471dda18b41d483e70d4e218442e859d108617ac32187a4811315dc106802b03ca1ea43f987bb0496175453a8757082a163c2c685b30c0e1d0c43583c70842250c6338f8b18c63fec7f68edb10321a9c044825507da0fe43fc86d91085250e53a943511b310247ce486b931223641f38f8b026e12fc260886b1b8523667cb8137097e13046e7886b88fa12b23dac24101a21d0c144861f018207d407293b703521ed43ffccd320d51ed6106802b03ca52343d643d38b360f4a343c28b10d507be3c987fe8103020411d85d50b660cb410685590aee155c303944d14ce07bc31092b5018603940df8a750eae1ed453888d9131250e42a286870d121a3441c8875128648b417f86b09287075401581e50f521ecc03087a503e217a474847b59dda3af4316828b10ce46dc52e41efa89a163c2bb87430512187c0609465280e03940d48943298a07bc6998d2919e200cc3da81ec83df00ac0f287a90f6607bc1f38cd3081a40424a1cd451ff20f9ca629014810315642ab80810512188495a944d0186091419680d1041a15dc2ab873f01ca069c0e68a6714e22744a1d86271dd6350c01581e50f521eec4a180591942127c210820b09c240a41a18a6f04aa300c53a49438186250c692543b848a0834821943b0b72016453a8343041502060688a5b048a08342ac85770c3e07d414a93b7010250ee8218d45202a431601590b707d201148625423909e1ecc0f653ff85163af29f5c12f06510aee0f287ad0f960aea9c4c48927414d1e3ab889097332e643d45299802a01e294bcff920860f9480a51718cc21ac28a1cd4520860fa480a50b194d229b41e48c40a15b0914853c2951dd941ee6a7900707ce4082755c38f0e3904e69a387ac8103189c6a18eeb005607943d487bb10d643a4814404180822f9ca69862904e209fc13e819501024a647eb40818aae35147eb8eed052a09142c7808101d33fe41f39014808329cc07481950c5250fc020813898df3e2c12880330f691bce0e585450aa341ec06b42519d463e5c0f6c59b18dd04e601a855b0e7e1d0c94c8079241a005402481f5276604e48fb815505a60dc2020c239047e520ca1f8289006a08342ad85770e961cfc3a4929900f2483402080150092012c09c91f7214e05541b894b1005e07943d487b305a60c0c1a181eb14ea16e475d40e994e650fc0ca855b01d2092c12085b30b1a17540f98a7514c20e7c3469469261207b401d944081d30654314914301d1))) (q (ReplayFast.packedGroup 6 0x2ffe46d857497a72ffc53a4775824203f43ec8775285d0ae63ad82b914c234e43e380fd285e1ecc5e9546b83c20edc32d8574a4c70b3c32e48e38fb203f4931942e91bf237446f857491c323844718574a8a705ec05950138d161d6ca1c86af033221ec40891a29b2f365c629449b8c2a126c53943ef87760fba413c03500f9126e30a80410c3a299c2ee861f093628142de882709660f6ca3d9012904f299c30f8a0514d2010430a898900d616f424d861d0bba181c53a946b104e29b42578a6b069a0efc1dd8f9089372624533861f0c0e28142de806b14e229a40e4875b234217ac41c88350ff620241f9833b23f60684a2941258d1e049439f8743104a1f5424d518b8392041c8c5915c9cd339a41f38e5e96b71a2c4118b5aaa5f2e6c1db8443224154b622184c0a507042c941551583be0774a0c52838cca050a358c9d3131e04344b2449b89364a0c21982c30cb91ab635887250d59542e38a867ca7b34f641178840955f2abc5554d37aa5e34daa7cc95b054e2a92a73c3c920412a563aa8a94a8e7033c0de525b8eb2072c55584fd24b653e254ac4fd0a792a263328a88854b1d64331853d107220dc43a884d0d561cac893404180822a5415286152a592a564c482a580824b0c152485d871e1c62264c09304d10a9602084c90c2a156454a94732a2a0a9442e95090c7254dc511485d8082184c54a9473054a288430a9515099221740e482a50e7e1ce4a738a230cee1c5c27185110a7e546451354e783920a9427b83bb0a7e20d441b880921e22014910921f144e0fd48e089c5020e104c140816ea8e7010426494e70c2615645339473260a5424286863907fa163c5348a6b23de29baa39ca950082542c2e884c90e7e1ce42c6871709c629d4a35861328e6144453a953d94e229a453781c929e654669499220a8e729c45359473039214fc41c878f021604fa54ac041099218542ac8a952a2a5464a848639153e54de2c79536aa33010430a84c9152a1cfc39c885d2a1616342e887190e2e54641bb84c10a2214745518bdd13a92a5630a8a5a89931324020861525862a52a9dc3bb1d620a2c76d4a8d94fe2a342604a9594ee2aac1528a2e952347ac547d23324412a3639f86070e862a545488a830eb207242a28839106a209440491b72442478c90f8a8d151e0f1c1fa84412a7313840d784ac9393042c4e4552f84fe54ba9dfc121277d54de1dd9536a40302ec0929200aa6f396413892b51db554d61e48fe497c714c405d8be2aa6712bc28583db07fa54c654e8a9b154246745514aaf8cc6199c557552f9dda09c473d552da586548aa95c0090026073405955298242285a42ecaa5054a28a2264c85d0991549e0f3824290bb010430a85590c0639ec138885c86a71b5c1a948218a060eec08586672a4a11d4410888caa4b140c3338706a5ef0fdc36a92a1a5424bdc446552392fa0a944ce520187921a3c900552188ee1382a8cca2d054a2aa2a8bc6632a39545650f82a515354b1e25f951909812f8e09183f7029207045f144c98992010453a85d10c7145c63aa91faa1733e9c7cb83e51f15132602092c3099115de23c84ac8993539c06880410c26185431185770aae181c31c858d0b1e13240e8918d14ce2624534947328d6209c85c84af14d942e6535866103a93afea8a9516899301043098751140a26245388a6906820724a398a67217216fc536854501fa4b1ca1c8839106a29840ce872b0ff621d441583f122e20f1c5358b9b0866110453784e9099107567fd8e7d1d7e00cc10781d4aa3f16fc1f9551d8ea213f40e4951ba5161cac65b551988822e6aa8bce79041e3aeaa3ac75128e946368e3918ca8eb13f40e49474aa2b089c10d8e02aa2709c467b55119a4a522412244158ea2198420a54fd8712041ca7e550f9536019c06b87830f02209440291b71542543c28183bb0825543e2578a9eaa1b013403c550b8c720102a84c677190d49d6033833f0172071c08592748f1b042c28183bb027e11d440e878caa0f072464c86610e564a3aa73c0412586539a8e0c515238154165338a6d2a07019c85c550197e61aaaa7fc10529f953d627f94e8a15b53d41c18105033e068485654fd8c061424a7dc16f0f421c1aa46c105291953e63ac83850c06198c27e8706a9ef0cfc409c759102553d60e3810524e953ce3ac8544a9e320e440f8472a9df465441c88350faa1f6c185828b06a553b68c5853ea9d704140e3948ca9d3041419f8759283a5182a73c0410c2a5316a6294e7127e0a944a554e792725316a6282b10556296aa62ca05054e283aa5bceeb07d63b6aa4ec12f06554376082838721ba140441c88370f1e43c409d819d17c9523e27084770a5152361c39446a8eb496c8de54679baa357c1f48c5293ef041408589f693a704144e947758eea5182409c3831025515602e8244902707242a2883721e20414a2a94608f2b204c0a48794a2d345a48ca538383e6090a6cbc233044a365a6ead3831b2f365ca338e8a8fef2f446ea406f808a4c8c3fb806e98a7314ca3a541f8b72507aa0dc62d28361ac2a33c2eb05fe38caa2dc79110f650ba2cec1210b394806900841ea8b313b41fb8feea89b10d424d544982b2519c1b851f592ba02e40e38abd23ea48da413c3c9236e42e44138199101e107a9ccd3991cf151060e69272a173) (q (ReplayFast.packedGroup 6 0x300c3ad85451072231c39c86070e86235c46d83f90c36185c2ba866d0bfa17ac2d986cf068612c4530812514d90fe612a8a6714b604d453881c90eb6151441a880907df231c53480bb234612c4536413b8ad6188209ac25514d629c40e486231806263c3ad8545106a20e440f878f0a56231c0208607021642548de832d0662296c46b88db14c213dc09a813b00ba092c2d9859f0bd6299c1f7838f14ca0fe430b85750cd6517a1fcca5b07421cfc53480b5017647043b8814d14dd0fbe39f87390e32197c1fc4135865a1d0c53881c9131e1d6c2a288350f7e20e43fd86070342047c0918135064e0ca453681e70522299c126923121922e6c1e383eea37b425412a8a6b021629c40e486231806263c3ad85451072207c3c788c700821cfc39c813d024229841a18a67077e13dc1dd84751b4a3e3c32f818f0e31425612a8a6b14e207244c7875b0a8a20dc426873f14ee199c84a837728063b8495e509589f217f48de498f94e2263c4e881c90eb6231c08290950ce626441bb8545106e43c460284e30a2254d45f2509593a204140e4875b14ee14041c39195106e43c40b7498f93a229c43ad8a6b020e13ec8ae883721e2551408b816f04aa072427d875b22ba20dc878810723160cb48898a650662298446d88d714b620d44048839103e231c020873f05b20bc42398433131e4254534861b0c2e15d433582c91b4142561d0875b0176487c84a83f5028a0524a3d498f84aa188c6018743276601043a5873f0e921ce408f8123064e0ca453682c922822e6c4c78574a227051c1bd9112aa8b29c44e88a6b020e231c53b875b22ba20dc42684fb070e199c1cd8117237a36f431386c31b71462e3ad915d106e43c427d81070392462c543c19d02d12a168c4919491c306bc1ba48c7918e188c12a874b0e7223842b185690ade15c431080c318062a140e8854b01ca01cc03a82510166146487b84bc950b29d453881c9150a238430384c12a8629dc2fe8a86aa871cfc39c851d0cde1c5a542ca8514e954d60a48a6eaa07516c09e548388fa37c297ec5fd283d47b6280898c98c300ec08948e1918e1ce447091ed039a31846fbc5190a95318653881c914ea47b4470943518c214740e48df71809318653a8a770cc631828f6c04111c247b44e881c114ea1d5ca1a810525fa321c32f943f895e2fdc53652fd93a229d41cd867b14ee198c1c385fd1fc547b653a8a8514e142be0ee81e106493b862f892b4950b27440e09435150a37de32f8c618eae299c2dc92fc9517457c3564a878c52299a542c75713a20704a1a894514ee04144c88377150313fc4c649918e7e1ce438c4945870e25124c7c617276d26360e09195107220dc3c790f1215e04f24a2c5010cc6546a474c14509c1239697881bc91c329ac53a80410cfe19944708a750c4601048438a670b720eec46f900891c329d4332810b0c46010453385b91bee237e2cf85d8918f188c12a943e8bdb186c630449b838e540a12ac2550c2a29ca1acd18902750ae609783591735095615c8255096a095415c80410936187430f84b3131a262c4c783db13220f241df83bb1fc9126e24d82b9128a0744a8a80c104aa186430e861f00821d2c39f873909660f6c5338a87077e2394463851b0e2e19ac2f688df11c215d4839810b0792004401188e9023213b46e848c7877e187430f84b307b60744a8a80c10e961cfc3a48739118e19ac38c910900e601d4a4380b31dc206f400d81f30261231e30c861d0c3e237c4708575079200444638999020e0eec6df48e58c3212cc30f8a8511ca2a0489083bb0cd6301428683fd23da2a2a543c041057209542598a67077e29b430f861d07b629dc30f8a6914d60f241dd85fd1fd126663a587490235251615c825514d6187c534861d0082520c1df83bb09660f6ca9a8a6c915b0e1c4e842558c2a187402082b9128a1764a8a861f150e29d412a898b0b7222b44c690a7133212bc2fe83db29ce2642a97c4472789095630a861d0bb2074453394350c3e181c25782550e722a0e28b854a84ab16e43ab8a8304aa410a543d52f14fa2a1c020861d0c2a17641df9541877652cc941552f80820efc30a861d0bb2299c2dc8a6b25070eec7fb51ff8c3e1d0c89090b1a6221a0a853d301190d2a0e3458b5b214e17f45414945931229d43ab94830b72187c53482b9286a42c45358b5b095e47fc4a24b5b96b646da8ffc1c72a0942c6a1a87570b7247fc9414bff82161994a8043598cb60caa15cca7113121d0c020861f0c3a186453390b10182545415c81c9234220e4412849b06b22ffc2b78a6923b629b4988952f13a2501404e8682aa5f1d6ca31c12103920cc4a31435983924684a8a861f0e86236c890883510121f6c41c882514d229840f983432a7e5064194832514da093408f82c30592468ca2e8a65033e1cac1ac4bd3a96a12fa15cc989008242c453a861f14d2185430e8a670bb20344144849b041a18643a181c929e620e44128875236e29b4a5a8bd3057152d60f99537025e2164195946b173542c630f875b14ce126c3a1893f25ca20d440490b12a5e2624a9f94b514c154fe0f9834327d554be30f8a6914ce24fc3ad92e5106a202462083c72162262453a80410c3a186469c857114ce019c26080fd2a5e298226cc44709b154de0f98244a8f713845374d3991ae) (ReplayFast.packedGroup 6 0x30430a8e0d13d62bf408388df026a52c2750c1072961383604385ff0736460c08b83851b752afe58889e516262afc57b4bd3810e0ad403094df12b6258449a8757157e538449a81c112c20cfc0828663160b2fdc2578956957f1d5c49dc66129f924be043827f288a37e2477c0672159227e285844725e91f660e088ee8eeb041433181428c5316e494141098cc653fa030c0611366018430a89b100c2010430a88df010e0acc4be88b511664484084899f20da1a344d285b90eb214ec303941f287217fc0e284c1136a550c4b54109934a16e430f89a70c3218743a19383296a0cb480989aa80c318540308b150c2a187c03081c90082237c29d80870eb60424491892529be2b9457791210a8a20e44128629157e476c5828775065a1f648ff808f1a6d1f6630f8743018209240fa93b70f6e06a407247b7aa5a12b23bac1c90eb618a455f8121018247eca30805d280a04144f446298c2a187c46f86190c3a1d0c9c19537296a0cb402e93ef1609042604386151c59018608486290f6e08343ec861526860a24068806115820ce43ba47d98f6e010430a88df0a76186430e861f0e862f4a3dbc629113d018655e81c929e620e443a875901fa1f64a1780610f6d1dd63ba8ac0913f185404394c3299e010446f834d1456078ca564629867e010404381090c520acc068861511be186430e861f05121d0c497889f0b720d247d3492f8a762f4a44fc92f156118a60e482b30c0e287c300862882130724020861511be187c04386070e86534c44f8e0d127614ec19f9495157a257457681f30936042458183c70571383604386070c5209fc9fe4775839253cc41c88750eb21dd26bbc2751c1934e613f82711aed225627f8894925f0724a79883910ea1d6c3ba48f98a2654ba462c33911c522a645a833911ed228ea79868b26fd227e30a8087008234e46b79121115224bc44f82b511f20ce4462489f91460ce444f492f810e185475048a9925e0ad44544ea19d4223e4a4a88c49d430ad44519495113d35be48e82b5114934e630a874311da4484676c921056a229a544c92105662352476c1df03ba0784955412583c20caa043c8ed024a021c3c5c5d70c711c963a193b3215204bc9db8255a8d612b2043c989010e49d409286110c2623b412a87430e4a299c53881d10966463453683db0f1628146768a5b14d229841e481e91d411e2e0e88329036e04ac41380e48e4b049493a88ed04aa021c53886cd0c2207448c68ebf1409021e5448989024a184430988ed010e299c2588a6d07b65284a3f8f96810f23b40928613065a299c2588a6d0246281403591fb25a21c943c5808714d12a264c4853b024a1844307825500821d0c8c49095151233b6a3c8a60951309540928611040a299c020860f1a72184c53586070e86296c502806b14c22a240f4810b262235bc9e88ceca12b4c5ca3584b9212a4faa8c4ca6b14ce0cb40e48a0500d6042c27b813f231214fa93ac255298947b667882251c05449e1e491270a8947a62cf85dc95132a245335127a526478a6d3c01707bd2a2652d8a6914da4804530494583ba0902476c98914ea25144768a89095e1464a1a81250c264c1449f81c72a0a29a2544d435128a23b40929127260a146c31c85b304aa143c3098a890d5a21ec4088a5b14d2377c90f49d38ac615a431048ed928a23b4a1a812513a201044e988d711b6458452fc66f190d274e53b875103820414331943e91db27444e98117286a23b44a281250c26183c52f8349224e4c1428683fd1b4e377e53483f714dd297e08b88ed128a049412a804114be449a6dac1a90a95297e4e993050a1a29ac307861307fa1cfc46b88db14d229bc8b0866507ee297c6ef950b1b69449e0928a6b0c2629a449f927514cd23b609286110c1e0954020873f11d92a0609784bc91db50d41cd811713a619f45448dbd1b62500c1a491ed115a23b2092c12514e51e863a88b5a82d705ac3d09126933304843469500928b262453a8a7113322514a1a812504aa010452d8a7311ae236c309916114d247a45358a8120e654f28f4c759039219940858bf714da2a3453784e5232a20e441a878f10ea20ac09e86ab033a1cac8f44a8d889a41ca540c613088e54f24ccd435133250d43ac812504aa010439f8a7311ae236c4e8860f22c204145408a5f86ee0dec8f68a64928b29c4a1a8945133352545304945824a09545398613128a2a3452f4945824a2514539825500822664a019516933326641bb9516a62f0c9c192812b040d251653b81c9128947b6164836f262e0dc24a2c759128a27428dec755020a47b28afc1b701c94256a5d8b9a91df04145f948e18e7e1d0c16488e1065523b647688ef0ae9238e0e494f322be238a4ccc60f0e7e055495e837103be09a4164899891c71d644714999803e45821fcc75107f104960928988931f082c12048c78eae198c2fe94150d510fe60e28944824b231c09284b5024a0fe48e18a6714d601041df89d1022e17ae08383bb1b850fe65358a67008229dc1df85fd07df0eec7fc413583a200ec4cc4125931e231c39f8739026a049428e86730e2d04964638135024a0cb453b8a7103921d6c2a288351012010439c86070e86235c46d83ef0c36185c2ba866d0bfa1b3c2d985ea87df095452d83ef14cd0496020862304aa29dc09a8a710392))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c41588650e461cac19f83830cca0c020cac06115520184555860f032a184c20a8061010e1ce42238a9d154a27549828603257e4ad41fe8aa307ee3b9c13981911f9d111e0ca8061010e111c0e48613010e010439f88f111e62a744ea916109fa180c47c94f3154620dc1fb8411900a1042223caaf0c065034a3a41958c1e1844309841500c2021c0ca8aa515564c14a998a9f0ea224ea0cac06115561d640e0808700821cfc1c48501232a20dc4028bdd154623c447991610c0610442fd819507ea111c474441580c2021c20a8933054e267220ac06109ca021c0208be7268216d4153841512b62294453916112c2184c307873f0c0625442a089350b6e22244aa45b792a623e428c895907fa50b220ac041010e0a9c4528be7114e4584309873f039225844a9860329e620d441b8809109a48844ac8541126a23e41c2841512a916d64a5808717ce184c9a085b50b6e2a922fdcaab155e2a7c083850729f516de54e80b91556071c301950e8b6b021c92d934089cb01840438be7268213942da85b729f21d643038613153a4a541fa873f29ee27548e083f7154516de2db91c313a916de19f88ef153516d6272806112951396043806126820a9c272895b0a82470c49a454182ca02c2272c041010e0a9c4528be7114e4584309895301765314106861312a6181ca7b893509ca550c4aa44e5867e07243ac866502161e744ab8a8d12b213942a08839106a1e3c40f8875101204fc23a86ad005a0fac037841e8aab13eca7643ef889a498a0b5c6d509ea05240b54301820a0704355950110f606743cf8166857f198c3ac951a857313fc8d342679aa609d46b441958a024694971413580c2021c3119409010e01841338195026a0aa43008aa90eae188c3038c870c86197ca0d4135810e0aa403086010269065603080870c4618040ca4267810e0aa40308aab0bfe010431188df0c86410a09ac62300822a7c69888df077e190c1dd9006821317c413340618c2a04244d8810900c2185430e861f010e010445a88b3136626bc46f89a50b720ae485381348573269c4d285b9136a17fc09a84af212a26aa09ac9a513520efc94141098c2a04241f782b92a2a0c0409a8921214d04d6020861505720fbc18095150212186430f83bf057e249459a8b2922420eec09a851b180a193c8398b2f16720ff4a2c41358c2a2ca459a80c1140604d42f542bf8c2a042402088df05720fbc1808087077e545406080d10c2a186430f8289123e246c4908af915c6448432092830b7e16d42db82bf0f8e1e942fd8555026a17ac4f342b98212185458a8615010e534c3a19411008235bc6769121067e187430f8aed12ba019c24d91f5160607cc09782b906560f7c1648013019247da2aacaed0a363014327907316160ff443043ef8082021c0848301113e545406886150c3a187c1448607162a247c576891b12422c5c29891210ea2190446f8ae307de12bc58183db0c061a2c8db83c9104a408464088450b7e16d42db86d3057e1f2c2aa43ef8c2a2b8c57c83bf0c060fba44fc0870c2a042458a833f0602187c576895d113e534c257849b1605227e30a8109162e01040438af90c06534c444c3bf07dd1e76091868b0c530cfc5ff43018212018430a8b0e8213187c08483012a2a1e7431490a7124a242448287570b7212bc19f8b5b122118a60208615010e186430e861f0e86237c1df86291c5a2bec57283bb0c0212f4a5a906d06923e4a314c0410c2a0424180879d11be470c0438041077e030409a88891d4218a44ed488995b616e430091831be91e7618095150212021c030861f00822464575912109824c04aa18991180a27941bb84e30a220704584814907ee18040b6879d08210c060848087056a018430a8ced1ade256c8538087056a537c30a80411ade33b4890806112b6187c4a981090c32255418089350a363014327907312b20ff4300886189da40c2180c087056a255402086151ade33b4890875728221cfc39c87430382041c1808719287a3012180c33f0cbe19444cc8bf7129a255c0f9949c85671a2c0918bf30d5d0426043806100821ce40848301039a22246fb80410c2a0acc58c8afd11be0efc3148ae68567010404385ff077e0acc57d83ef15c90ace02081090602021c03088890c3e18542ff83bf11be0acc4308ad90c522ba2430c6152a2a237c1df886122422414314890c90c3185446f83bf0ea6186430e861f0e7e181c3a1889f0b7218b425e8861296a21d433e906b20da50ba44fcadb0cc2140c44f850f278a193c826489f87fa223c56f42b38566288c31494c2911f0fdc8154889aa2a186430f873f12322bac58991210bfe130447c8b0907ee0ff481543018082185404382b500c2187430f94df12a6256c4b085ff060212bc46f94d312ae0f6c5264301810e0ad44b08385010e0ad44b085ff29be25547eb841511121f3c330867d067e042c49783008213021c03086150c3e01045e99515157e383446f8109124a2bbc58c89e9224217fc3a981c1071214248dc888f161a227c5684109810e187430f810915e22b9c2dc8601095e2c1c84ac3db29cd0426043861d0c3e17fc25783db021227844ed8a4d13b9404e56c91b915bd04261c48757021138364f28b13071217fc4f28b1316220e6c08286631b7642747f14abf8082021c0308bd3157e) (q (ReplayFast.packedGroup 6 0x2cf40d7906b137a1d0c19385fb048526f60ea8061013e04ec59e906b035e1d0c11c89bca0d7078407d8682967b01840ea809f01c6038409d8b3d050a406c05380750e961cfc3a48739037a4254835854b069204bc18a84bd06ea145c1cb506b83aa01d4030809f0276406c3a580e10e92038c0de906b212918862b3856d0c414256656824320ea2ffa835c74b03aa03843a480e3037a408625f812f06912cf61438b3d03be1a0a80dc1d5027603840718061013e01d43a5873f0e921ce43a193cd11be08fc11e93491276406c2ac855f0a961a0c810832917de413686d9031a0da246a810d077297212f4215850b21b504ee1d9813aa037075407080e300c2027c3a587490e86237c11f823d27762d6c2af86832112406c194906d2611406e09484be967b1d2c39f8749050e51245e949ff93fe2cf259dc9ff1675404e7b582e11cf93de67258f5305d23f62778c75728350c2e090830a87c7169c1f14ee59fae189c7ea4ea18bfa4b4a71ac5fd227d38b67468d699ad20bac71a4e0d89fe2ca2597d23f165e2f4a6fbcd430c4e35126fac65105a504ee1da813b1adf030c2154d538eb22c3a698c2e91b3d33de39f828506e22f4a676c59719053206022802b218d2ffe02a85fa97ef07140e4896a97e708ec4de4bed962e0e1c4f34bd38be209b25adc58d11bd2ce62c788de965f006c16a4b298eb62632586c5a707b52c2605f812b00b524be2ab892e8883005c009800903f241d402d41d583aa01843a5873908820744052884b052203942a580a724e602fc49d93b71cda34948bd89db15c652c444fc10513491b4e58b89e707022b3a220c0610e8612fc260809f0da6185c061889f109610ac2568441080526ae0e081c913c9227e36980c30c2e186c030809f014a029c26084bf03aa1cfc1d9842129720f5c24f829101ca13840df889f11be46442c6855f004a26ac39f8739050e1c64136852516120dc24d5c8df0b1a464439f84e1098212fc1bb89aa961303cc24b49ab8e862c2412085fb135642a2526cb11067e26ba4f1c53f106a20dc3ed90f113c62fb45264b0984760d2419589ab858603cc163849709c626ac4d789e5020a1f324d5c53f106a20dc3ed90f113561d6c4f192d9149b293458649e393b2434c4f149ab962a26c4a7489e6913f1cfc3a18245049607742fd80250626040484e848d0cba164c2f646d380c2027c05384c103aa1cfc3a1893b135623a412285610ab217c4425829122ee0a1ca888377155e1b4c6698c0509be227a557c059276d1e869d99098860341b42db93b324f9075603086130c1e43a404f80a50c7246442e981d510962abc0e8830104820774927891b0b6f249419f88b48603018431c85d303aa212c55781d101ca02fc0d885b304760cb40e886130c1e027c05286110e860d2419581e10b6e12f41808b07120a22d44848911124a1e844944b0783c215d416591de95df24943318928955f1d0c54681dd03c226f41204a8d8f6e12fa425c1a922bd1ede3a184ad0f6e0edc8b041d580c218e42e991910c26183c874809f014a029c308862301a208341d983c7276e52e41ed805900a6005c00a849f01ca15d40df81a703a21304120845d0e7e1384320806104de181c3a1834902260cac32882c9092e09b42718525050e1bbc1bb910303aa2aba3e6cdd71b8619a62048de683ab14fc16081d5106a20dc3e6880921e2212c5468a4d0cd12b467bc8f8308123dd255fc9af03822792557caeb154a2b3458491e3246647aa546c9d523c62772526c75902de4b6408289ac9357188449d89aa913f227c57148ef81e623ba501c59f135716a41224999838a511a3e4c6ad259e1f24581493b8e961cfc3a48739279a237c497c5590c4123be47792f0923f19dc602491b9f5223647c548ef8ade0b4a09dc565027517ee3a5873f0e921ce42fd48e98bde1002472d00520960f9480f489f95ce404c4ed48898b72352c80d83e7200116de3a185b690f7023404581bc80a7014c1ef4861811a514a422d51319d1204e2f88268900b51c4138827f1de23b941f48cf68f9f025c0de45fba282082a20ac27f1dad04d60b980b280c3021c03081350bf60982148c1a724b106562f790e8826b17ec0308c03100a018439f8739026a065428e871d010e0e3c0848d36832b04d426091c3100904d62fd8087026a01840ca8b152812279c4098b0e832b065440284150e7207445414195826a17ec4fb8087032a01843038b152812279c57c83830cca14143f991cf0f361e5c0d0878f0f9e21d43df813f295e1ab402e82710b6609140f38290900b17ec0438135082a018439c8b17162a5024a078385100a2114430951d161d21860e68df6908b2c5c1c28b150ea22be43018821298d201658b8385162a1d44a0794ff13cd1b4e96e84be8c870d2411c8b9b025e51ac19545fb80c2183c95a8d37010d16de25683b70c261d2c3a4874322c241dc98888e48b6b121c23b93bc8a83077c0f08913298223ea272d0af11e9111e3a884fd232906560ca813500c22a9a139c519260906560308aa9032a1054030827313aa111c552851b2609111e02088f311e245842239543153d111e0e494f3107221d440f878f09ee0cfc0858665027e1ab423a83eb15350c0628b930484e707043098087153a53dc552930509c6145c2868a9f1546041c0a483f702d2) (ReplayFast.packedGroup 6 0x1d2454688af04821bc485484af12aa19940858db1022e03cc39046f192960e844ae88b7115e206430388bb097a14bc3458123190e1abc3ec896110e2146433188431f661bc47d84ab381fe11624f1c50d0e2d270668c83e71f2922fe0a787b7117e1c9425f498f9382257a45fc13b116e22a445f8643115e0cfc37948bf8276053c45f87b691c7399417a88c39ff6405c1f38d46917f22a45ad88b70b66018439f8739115e0cfc0e484bf098242a4161895d234220e443a86ad0cc6258438b871909c614742888377071a278a251c4a315791ede2cf814f117e1edc309860f027601843a48743131e230c05480a1039e481428c819102f612f414381df0f4633dc83b90cd095a014c96047b7917e053c09d87b6917f41b40a7859f0b6604ec0308607115e238c45f9099118522fe45b88bf15662542471d06d11c52e264f38b65855e2752557cb17055e2aaa4c7c01920c62a3412048c386022de44c748c1855e230245fcaaf0c8622fc15788c2956725744a692fd12c12abe19c84a326890f4e02383d2951b00d403c47258b3e174c30786130e49238e09d88a9115e22dc4718a5f8de6190a3dbc4bf0b3e174c3098a5f0482483401a885900f2006400b87b694bf184c0ee8aaf17fe2a32471c14f027622dc45788a911c62532251c2af152d0fce3aa93c8829f0fcc0a784a3097e12f449dc5192409128e1a483f3029e184c30785d30b3e01843a587490e8624ec251812f00a642ac14343f3829e04ec5b283f28947167c3a184a3076624ea1f9cb89029e174c11d813b00c212f4559828707e64f742729161003e02b21f9ca5f07e52ace04788e115652ef60d3854a9713053c09d84bf16cb184c30785d30b3e1d0c49d830107bd2ace2e984a292770d240978b9b28d62fca45cc5270a9520663ab895c829f24ec9dd859f0bb2157c0a788b9039e1ce403080a1015208ec3a1834920ea2fcc40c82870322152a40cc6170f4648fc06588189173053c49d93bb0b3e17642af855b16b62ce411f823b00c2028405487430692130425f907511722fcc0128b2f021e03fc1438191092d22e606590770a0f0f5c02d414f8b6608fc11d8b5b0b3e17642ad8ab30a0e190c09d88b7065a018439f87390e8622bc1a48067029e542438c84bd16ee0e3409782d517e5053e0e3877516ca22e42579183022e053c6684b65a1461d4458b4775855e1d5c4ea87751555230e58b88c3157922f60e0810528ad141e196813b00c21cfc39c8743116e22bc45e84af069204bc19585070e322ddc1c682d48a0f25740b8c93512aa460c4b081c10a0e0e1ca138170956704ec559832d116e22a432188af0de71d6403391fd03421bca559c13b116e22a44cdc8af17ee53d449a48bf917e2a9a470c0110159230e91b875128b5190e3218ae2918317f455548bf8eae2a6c8508a96917b04ec45b832d12ae1a2c091895d0fb31d5c49a87d90d5d22ee45c8956915322a44ad48b995420abc58148a991522c3a45bc95f227a2c52038d0c300e122be4d88b65126522a61578aa48c870abc54d44e5801e007405644a386921ce43a587490e7e4f343a181df0be2023c5e98575059233dc0d78bf287e70e5c4708348860300249ab427396ee0b5209dc061014e04ea0eac273097904ee0ea80730276184c9db860f0c2201841f9930525860c042518643097a142c243848907fa22a427281e10fed139696181d1260a01cc27248a9917622e4460919d1185128e180813b07e601840ea80730bf6434c98280751cda12bc25181df115e22dca9d88bc894712bc98280751cda4b0c0e880730c264edc307809f21d2128c5de88bb1172230c8f788be89cb46dc2da43018e86139403081d502760fcc454832d215e183c30892c300ea027c18048a98c26183c982861100e64edc961864313351396030813b258607543a191a515662e2419683391152139404f8bbc89471d2c3a480e121d22f8c251918497c71cfc3a19538977b184c3a190b122c12ae67c58ea31c7e162c637828b1da2423448d4ab79f5636a417e8f7a956704ec309860f07e64c140ea84bd0a160ff48d28073276e181c5de83392a622acc55b8ab913ae0e845f151b781c20ea48ef499b897a142c1fe80751cda266a8d2d0d300c204ec961861303aa01cc3a18923124a458498891de97130fcc0ea80730bf60754030813b260a01d473680730c264edc31180d1041a09bc31c823f1f523e5c7c58ea3008e166c5c4828b1da2423446c50d3a0da2ef609d83f3260a075425e850b00ea39b4309860f07fa266e31c823f12350fce0ea813b07e601cc30993b70c1e18444cd49a187ca2ef24cdd2c3097e190e3a186430e490fce83690d3134a434c4d781d50276434c4d9875917ee151441c87fb10ea20d440491a50c2601742d9823f285e0fcc7d4899b1342102490f515f87ca357a869c06103aa04ec8af90d2a34b01cc2fd943aa3131d44589515f80ba457c47b80fd1231457e31c85d30c26027c03993b700ea017425f87b711ea03f448b50d383aa04ec03080730c264edc03a809f0c72174c49284bf12461ede83b87b6a15b03fc5cd50a786f62b1a1d4c74b0e9203dc1d450998e7e1ce428d933aa12b0574a6d501b864e08e41954b3d812e2f4a59dd4330e3927fe09784be87e3480c1f849bd967627fa09dc1d50276018404f80732036))) (q (ReplayFast.packedGroup 6 0x16e45224f379e423cdc2338d88a6af147438f53458e7e1cd431b53438e7e1cd4980863697c31d5c5f053418ba2172c877533ba432487c988c8110f894c062e685d321dd0d1e1a38c9ca5fb1d8c31e52e38476504a611c0450c4e15e4119859707d2308a96ec59f16d14b666e183e51b9d4b3e4e28a2f0702286a95fc75b0eaa2c5a8f7d1ef145148d607b92348bc70abc2f152378b1648da541c761150546263ac918890e3071c4384d538eae354a748c6df1d214ace34b953ea3c718348f146998d324c4247cc6e311f1470636f91c0a5571a849f552958b5e52ea228c12908a14a0e1c792b2898b14b426250c3809e533285fc03525053a6686191a09c433a641088e209d2b16a485f4215842a3a52941d1c301650d660e48358a4fb003400a807ca4eb00e4736524f8bde0ff275fcebf249d498e007801700f9496e02793b6a157287c57182ad15353ce62d3842110b13ab60269232966313cc27f8b309ac7358c7568d6a9ac711942388d629c0338048558f38a4b349646c7846b1afd4966237846d1e49493e70e8f31042a3a5a926c5a904093bc63ad8ef0a0471d6ca0b91948aab071408385549b630fac1f39022966b16fc2de8b349b57077c1434da59b4a36c42328daaa46f160c2be8e88a00f15fc2c2858b200d48ce2d48206a40739ec2048e6e9f5b08849fb4f8d9f1a11c42338fac9f1b3e542348f8c9d5b119c7404d019a0208ac66b4e019e7211a42388f1e96fb00345be4cef9c02348c66e821519dd38067568e4f04423802756c213045a3ab28ffce5b1aba11a47314ec59e3a3b1467e4ec99e6609e476451f3838a47ca8fac2ad133947be58782ad1549476e5cd84bea39f33f479883eb1e3946de425829101ca49cc029519da34a46dc8ce8ce2a36f08741148e02a34b3a8c71f82131a25467e30b90db1add3aee75d924ca33b084467851979f16344c1f58fa69d773aec110822d1c053aee73c82131d7533cea5b8cf2a30b347c7ea83eb1f7145fe14a8812a27b108405a506383c2418a559c65b1565434e0178cc49d8b0f9c7934bf7838a2fda704ce091d893b2e76382791c35388e78e8f2707ca3cc2704ce091d9609dc7114ec59d8a3c5c13c8e18a1871d6c9994577898215dc25f4bf78eb6430a55fcbf7157d4346007801d0165430e300919e97c346842dc93328c6716e431947498e961d245f04deb9bd611946e349f793ee26c2858c4ad097d42ae8688d86a1331d6c8cf4ef1a32e14fa6d1c4c1088a12fa668c25702aa0e2c1b94cc384ae0e341434cb787520b5a5f6c39121bd2cde34683330eb22cda5efc759284a2f7a59ec74b0e9217c41368b3d012606f2187c30f033a0d525c4c5110e2d0ae60e582b8955b198427c928a94074a4c29f493b80f20912003c33f0d16048c00341f1a1922e6a023c04703e107be09181ef259d230624484c086af1f6c1ab485b926a0e044a747c98bfa4c2a251c4a312991e6e1bd837d13d51e363d182868f0702e405b8aac8bd700d4056416b870e05aa0a7c509162504ee0a786390275111e12583190489059e09194428277111c09d806102ce22a484c813b115e17ac22388a90f3622dc5578aa7016e198c3a8833f038e190c033878d01ae2be43c184af10ea1f223cdc13b115e22dc2f5833f0c0e230455786631de216e432145eb8276263c4ae88b712c22064303893b0bd51ab617c8de88bd7198c356887910b617f43164171848a280c5ff4167827622bc03088b702e22fb419f81c70f362e2408285eb06ee0e340b38ace8bd704ec223817117da22bc5c4879b16ee3184454873f0e721c7438c8517092217ac57c479b8276053c5bb8c61115e2fb45d68b8882cf051c0b3879b0f1e04fc03386428bd717ac3214bed8276053c5bb8c61115e257449a8bad820a52c2597c08f050d2c165d68af890e3070449a477590e252aa0b8c13b115e22dc0b8833f16ee31843ba8b8914bf04146d4477596ee3184457833f0c862de4033877517da2abc3318b89020a14246688cc3177233323bac0670b721dd20b8c13b088e22dc454898f12c2198c457881912ba24d40b881c1020a2c124cdc1cb29e522fe6d18f4505ce38e2223c8bf088d24ee2dc8950888f24ec09d88af088e0cfc52f4447829e32dc656813b20b622bc49d80610e86266c05480a1131e111c1c890ab27661e8483a8327165e0a1a855c14f0496090c02685fa996f04ec457893b065a297c03090ab065a04ec45781c91276111c1c8895d29e620e443a873f0e721c6438e865f0a3a063435689550c4e042c6f3444783921d644ae89610cc6111c2fe84fd196e20dc395884d0df942ae196893b027622bc52f899b8276266c49d5063875200925ffc74b0e922ffc8bf820a98df092c12180352a1924ee09d88b7117f053c31c45518aa24652451c0f318c11f663ac88a28f6f2ddc6304725830a074a378cae5067e26920a7c6f10c1e1d0c030814f0f6e174c85788bf0e4a31bc2db9161097a24ec3ec86510592321c3d18db5872e0a1a378c6f1029e1d0c3db93b3027601843a5874920b622dc5ad8643151a22bc120833f00ce346466d82ff05d2330468280f30e423182378c14f02761bc42e9898f18df184c307917717e743a448d47d98e8642bc39c83270b6a36d2378c13b131e04ec5ad88b720b622fc0a787430f6e4ecc2d980610e96) (q (ReplayFast.packedGroup 6 0x3eac73e82ed1fb155e6650928524513f8e6dd8e5105fe3f8a71bce3705f6368271bce371ad60b946ab4e3785c60bf471b5577a50a4edc150480d901a478a81dcde908ce40eaabac5bf07e127ce27384ff09ee27caab9c3bb1fe947768ee8524aae31d74367867309713a96a4e83449c8716ac34a9352958b3a945628e42aadf13f427b8a48aadb013c4134f5f8c26496a670cce11ebd55ae0e48a40aad355a460152d182420ce49684a41817618349e44a3d947a4b9c520547390f651ca8f8c58b23e155a6a08806129a5559e4be82b712651ffe18e87fea3af48e40e681bd013a41d2347d28511d2559a312c5590c49050634781230282475aab3d08d0539559655e8331136111663278458a46f401c91b8e610af2397aab1c66b0ce215d28f8c03323e152cea598ff6a3e347c41de55619c7e09fc7d4555f945a2c5415b895eaabb4a14846555b856e288aaacc38715a53d8e39f829c84eb09a413282538bea0dc2001c275051617a47b1800304a531ae63588ae905b20b43e95557953e0ab457c4d679ace0b8c71955478ad2551a437c86f154e0aac4ae5555818602f42004e439d4a37fc10d8e42aaa71d7c31e4ea5844e3a92aa8d3cb0165553e30a813aaa9b184c1f154d381820a82503c0c329a525e694992e4926f281c4bc893700d624c24bcc06900ce25e2503ca07128201944c5549d8d42527277ecefd05ce363a7afcf5f1cc5552e12f95498dd20dd2aa3c25b113155162f984d10805550e617914d07fd54fe2b1855b0bb154f6104912f00a20a7a7adc58f26e9364e17482fb05fe364a6d0cda105ce0be47ad4da19b7a0b846d0553b83e60a821abc50902da1e5c1ab828682db051c1c0816ca447184c1eb842e83e307c485450c58ab215a43404f45845a43124ecca2f056e2582417c79b13b1203e24a8c648db30b147a244cb8a6e488a0ccc5630ab6177a0a6c3f70db205348f584cb105e0664407841c889304bc35090a9065607cc1a6415b82b6112426d553986ba0b5aa3ac1d1012210b43a5861b04a1492e0e6819281bf00dca3a40d981b2066406f481da32a11d440e88368997465492584caaa6b0bac71247c98ea61f22a99c57d07d630eaa98d24d225e18f2999c5570ac61a02187c37d061d1f3e13280930f9d3e36157860b0eb64ccc9724da59f1a3692a97cab3173554b61a68328aa37173c2ea857490d721ac0de504f8ace157c2ec4f5f99c23d7c1738dcc8b0f160c2be8587209d545e2b085590bb1544e34b8326a293163c8a455118036002c089550f8ec618ea8d6c6c3235948063069200aa1b125c25c4c6b8662128a5e0c5370a7253f25ccc03b18d51f462bf822d216e485c5e0433397320792187c333058a1a3436b87750fa21f6c187550ba52a0334673521182ae073c2878192a39b00ec929488789de48448e68886aa13042c0e4813caa0b19d43368574aa030e9c30e874ca9ff458431e51a7838a469aa7ec5a307b55386286811c82bf057ca70547f806a51fa93bd2770e0153ee2c685d8a9f31d943b0867ca9ef10a4a6f8800a3c347842174aff8a5a14bc57f54f5872e14a497a54f382c21bac1b854ed8b464d4aa73c58d0cf153860ad8024a9bf06c421184e0a1430ce485054db885210ac3a191e1836e12b2748c6df09c12ef60b091e08dcf1d842868bbd1d211b8e37186e70ae9534e3098800a99f030c21754cd8132100aa5dc00f004204529cdc00b27354f5624f8477099a4f542b48452a96f013c546521580724852a5ac03d012202b2a57c03b275d52b62118052a957062c45154a181c649caa4ac18d22f551fe0488024a8f7022c0488800879714c429783ca8ee71dcca3cc52d0a5e03ac21c547581ea0092a38c0450799517e00a81f9059d2dc62c58b70a18f00ac05980ad04de034486345818dee1604302428f81760a3aa2dc66b0ce217b2a2cc3a50d2e1d32617c09b185d339e02c8ce6a8af17442e58574a0ab1d9c309854b035610ba5e5c00d179539a6007801d015d38ae82a820a99c338ac17f82e91b2929766708a5d1cd1339e2d783de99c3339c66f83e519c1514e1b192a49c5735741758e2aa887510c14e54498ac215642ef5447a4360b426eecdf11b96101c6ee54458026031410490968caf0a1405846538cae194c3a64e5b88c2396a73fc4651cfd510e062826aa87f44c42d1805300b2425aa1ec5a50411192e326864b0e9950ee33d84b50d0150e611d9162a86b1b841ba5433821e04448ba542f8ec6430243fc60d03d221fa319c6330e5e1abaa0ac6930d2215d2953c1c7254d4b963ad92e49c431d7438b4dfb8c262cb63af863a895712ac02b83e0960b50545154a458cca199c596421f960a255210ac2151c4208ac10f8dfa94672914519542587b62c34a0fc5ab0e99506e9e685d8a82f4f742f04f9ba6262b9a321c64312a127064e08f9aa82b283c1578938a81f3284150861f16195036987802522ea01341504ea5841e088c7525311801e005c03d46338eae18ca147c60d243e4c44147487390e61bfa96cd2d91bc94fde3a18328a7d7193c22953dd848216942ec53c58b4617629cfd4d312824e7c53d537f94d6538457c525994ea537c58a4da78ace369a79fca67070a2b9a78fc56300a5362692c8f211e7e11c46c44f0b88da3c7a523c07b0092013c21742159e16085470b4a45948e) (ReplayFast.packedGroup 6 0xc34490876706fe242405693050c7218ec1da814d0aba159433c8543122a149c1fb84b51e5604ec2ef467987620ecc1da900d1fca102480a454387660ed41db8be314050dfe1d983b511550c360a688f307660ed42f188a7061a35bc484430d829a23cc30587530a120ed41db8531017646e448a8bbd11fa1f24446888310224c543938925120a468c2598910829b0c340a688c9076e0ed41bf8bbd122a0524494854312321d541c381c509ea45a408288b48a87490c186814d076e0ed41bf8bbd122a2324494838711a224248dc892086ff0c340a688c912520e1c1cb837f029a24a492189210bfa3f5a1bfc30d029a23f449488c90a8624620a6c8d1121205341bf87610ad624541fb93030a2e2434207c3b1076a103c482456b8a1a126a1bfc01f00220c340598919061a232427f81c5198623f446889090a7e20dc8788835105647ac48a849b0a22444c486430d829a029c468814d1212007c2b583b5076e236c3ef8929061a46c4921826b12322ef430187e309fa1d5448a837725ed0c360a687df12520c3446d88d11212030400f83b5076e24842ff837f03e647dc5de89150faa06443f1437f91b61f7c49489210bfe234448483b5076e2a241bf8bbd122a0fdc796437f91b62a2449489210ea6182447e837f18b6444442f8915109a561427186788fbf053406083b52382245418688db11a224240e683a7003e15ac1fb87df0c2a45b48d8953b04d6235494187ff03c62f0a3efc8d1029a24241da91c1122a0fdc18688db0182007c49086010fc23cb41c78a8903e647da186c8db11a2242418687df1252180c3f147df829a1f7c00f856b236209ac2b7802305a64a0a3efc30d11b6234448489210fbe18043f0c3b52382245446d83f71e5a3f3c1da827d1ce51f7e490830d1252234448488db0bfe0ed41db87df06fe23f45de888f12291f7e0a688d11212007c2b583b5076e3f3c3f0826b23661cfc5fe87de8fc3234448483b5076e1f823f1c8db003e15ac1da83b7119630fc7288fcf04e21f8c76b4c3f876a0edc13e837f1ce61f8447e48cb91b6007c2b583b5076e382479687e384d61f865de87df87ee2452186c37711b62344484801f0ad60ed41db830d04d62ef41c7891512521b543ef92431232180c27883f70eaa4a823efc92911b6234448489210bfe06443eac3b528590c360a6856f004646cc39f8191061a05549ce430d829a23f41da83b723661cfc5fe891501820a6c0f3873906ee23dc4688909072a4a443ef87e10faa1f8c18689250e2e19cc48684ed23d5200e6c98da08cf317fc98546618812409a24dc3b5076e30fa1f9c609213105361f986150299105e00f8011015a126c20b89288937229c20d88c9120a007c00880af07221c7c4658673095e24942db88b50936244220dc01f00220594056441787620ecc1da8d2b122a24141fb84f11fde403c1dd83c9121a12bc48843f387e62464921814c881f0eec7f643f3914e2344484856f0aba0ec41d983b5076e072c66584e31d0a24545de88fd081e106c49487550dae465441b90f1109a0fcc20b8803124a05b44648513121a19e433086fd08123faa401c40f11a224241f98417114e053400c80110766200c2eb890511aa01ec0348d3290074bf40a643f39996138c45388d11212072c20d89290eaa465441a83b7076a3a1448a8bbd11fa02e429883f3262a200c501c91107922412401c727124a332c27188a70396106c4948755232a20e43c7814d07660edc5cd88f7116a24149df930d11a91c9e1d983b70d1a1a2c47b8b9b1221106e920814c881f332c27188a70396234448480b9081e1c9c501841c881f229c46889091996138c05c81cb1006103c8ca8551106a2024759841a9007200c403880910764d7c20e4e85914e072c0a6801f002202bc0568e852181332e4688ccb12113a1627388d112121d3c39a919519a220d4a7288fc9997007c00883b525ce2454ac280ac91c3561448a414d9242229c66582b511b62344484860901720ec4742891903961d6c470814d125217f427e83f31ff23acc2a8414d91a224241db9073247a245447e84e70299238600f88e09d670f9c4824e85924200641d880110766241474289290bfa01e40744e85803e00448e180ac9a57143cac24ccb87620ed4873492d87024c2a468c61f11a1239647e86d5177a2452468c3b3076a033421848cf835e06a40c948a191962434450821d843a12e2466c3b10766234210ec8cd07660edc5cd84c10d2a12b40d781a90326087436186388ae70ecc1da86130861087600c83b107660edc10e892d203e23941f385d7226a445a10ec3b1076e233c88b8fe70bae1b342b98f8f1d66087446a492d876e119481a48d1a03e0f9c80248cf876e0ec47fe8023200a11a49e88dc684f7233c13d8e84919f09dc1418eee919b561427b84ed125922ae30984289143232c48688d109ee0ecc0118011022a228487e88cd07620ed41db83bb1fde2f5c25c84ad035e0fdc94388ce914322ac00c83b10022228403c8cca9197243401180190762004498292051142232c03c88ab022a332e0338ccb1a5634b42338ccc9a57118c22f8cc499970ec41db8ccb1a9211b4695558582ae4a1a7f3c3b10766400469683e91fcd414e0669052ab074d8c86480fb023956062ab85630b9653faabfd071250955f61a089b4aaf7)))) (q (q (ReplayFast.packedGroup 6 0x852470c917039222ca46dc40b1a5923566d588d6914f23c445395151149229e478930f0e8623b447a88f1114e077c0ee90cf123a1d6c459812124ca2402453c8a7122d23460ee81df219d2336a1a83928573051c15c48cb9c5e38fc16e8d60913b01a4035889c919312d41a648b58ae2157ca1d48ab8abe07742b385dd0d9a0902453c1df03ba23c414d930f03565454272873903be152c1e88e68882b077c70488a704e21052453c1df1aee3942450cfe11c9a0ba47aa4723894a0f8237ec1610df91c1e00883a5025e1a8480d9273011a41aa382c7070e461c12447c3c91012208c20f872f28b92226007801700f1220eaae941890df0b1c1ba485f8c3e23a2421c5a5047a4512405c49f19411f8e1b8836d0fc317d495a47df8d6a1afc3a647d5831a1f2604891d48ee32c9c4f784f516451a4e34985b08e4f3cac79784071e391c0600886e50dd2515a37ec1e103be1bac1ba467990de2c122f1c12f0d42334a2dbcaf92ab625522b9d567136115be2b78d1b07d23efa2b7c3e707ca348a2b5c45d174915961f48f868abb33848af8dd48aa31d8c8be4543850a514a29ecd1107ca345228fc3e707d63e62262c4fb2225126e34b832888371b841c69156882f3edc7e78fc1080e3f7a1bfc75706fd10466f484651b85103e0e49460876f147424b43b59d86385c13c8f0c87670304a9d43b18c1a449a1c0c77f01ad0dfe2dc90a0861b1d9c31d43079e023c0c2048f0c843b2ef429241b5836a1d3210ac697064905b6297852d087d05962c581e4808f166c023414d8d9e008e39e8718803f2b1410a401989ce2a42008c90502ca2464008816d12520ec41d983b51ade242400c88c9238224541fb92e71fda14741dd890c8033059448c8905076600441da8d6f1212053447980bb0c1a14ac0b68929074215bc0118019076215941db81c509fe14fc41a8809083e48841e4891512222ef424d8511003e2e6c16b890d028a082c47b83bb0ee23ac41838f5c82cb05b4494856b122a00440e883b3076a35bc5418909081e2432008c905043a24341868165029a004482d83b107763c8210ec30d043a24640b28011124200641d883b3096a2a3449293bb11122412186c16d1252087448c8165093624540a688f30022248430588a7016e0e8400c83b509da243425a84af124a4eec48288b5151a244439387570b72019c0e38123098a34f210ec16d1252059424d8915029a004449088f3114e139c9f4416580222484453814d11e6138c0b293e9123105960b689290ad624540a6801120b623cc45380b709c6146c28b88c9121a070c0a480db0f0243c40868168803f0ed41db8e90802305b449488a7003e004405680af07220594486851d0e3e197c339830d043a2462186c41708350876492872702da24a41da91c1122a072c2738759232a20e443a85b70d550596482814d11e602dc1da816d1252470448a81650722087428d8919039613b429f883b20f2178c06b421d88ba2284482416d82da2324186821d0a3e0dfc289866712190dfe1bf83b30702104448490fd0a85104648a814d0aa223ca1c0c915061a0e0448c8755029a23cc45381cb232a20d4404841124422422208c30d070224643aa88a70396465441d9079029a23cc05b821d0dde4fa406d89210556184c20888d48a3f0c3410e838112321d540b688c90dde05344799585122a14f445380b703964fa48ca8921106a20ec404907901b60aac46a92211212184c208d30d15dd0c361c0891902da232427184e911c108761c089190eaa05b4464830d029a23cc208890d0a3e14f445381cb27d246544908837109a1c041bb821d1209147e208838112321d5418686ef076a0edc29e88a70396465441b884d0e02157428f45438bfa2482208c37f02da23240a688f3076a150c28989150bfa248420888a7140e24242a8d5190cf110461c08919029a23cc3aa81cb120a02dc2084543870224643aa816d11920c340a688f32b0a245429e88a7016e072c9f48551232a248441a8837101221343808377244224242b98905036206ac466848f032514f61bf816d1192029c30188da8823178c2a8437f8702246427e854312420534479853d06fe242491083f70822202a33cc381152a24622f1c067116914f648a8381123213f43aa830d0a7a20dc4268703076e0ed42aecbbd06fa23f22a1c3811232150c271814d11e6182c3aa852b061a0e8445a81c9221a44fc41a88371086213439386fd124a199c17e82f1121a4df425889108a870e0448c816d119205344799585122a13a42a180a711b60aa479e4543829a23cc3058623114e416c0e58ef0870305b44648d2b122a0e0428c890d0a860dfc484840f87ee103a2a1c16d11920e0428c890d1a5624541d983b5076e24842fe888f1212536c48884352071106e1bf8908870305b44648d2b122a13c490289210bfa40fa186c3b5076e1b5c472416d87660c3420d816d070243f4490416d923207143aa8509029a23cc1da83b71212465441a8837101243c49108915177a05b447e4381861a24640e287550a120594377814d11e60ec41d983b5076e182c2fe910d204620dc4268905125a23f45de8525203a0f94801430d829a23cc1d983b5076e0c341c088fd177a150c484837f1242178c6b788a68a872454284814d11e60fdc54790f4861b0594377801f0022) (q (ReplayFast.packedGroup 6 0x2e045ec82f716e52e0617982f517412dfe19687450372079c194889d192e14cc29a8b8109122dfc17a82ed272a317a5bfcb8116fe227464b8baf01e64ca25c0c32d113a325c78d92e127562ebc16c8bb68b8b17145c08b8305da2e1a5c0c2f305f230e22e2cbb30b8a2dca5bfc2df05b62f62598ca1f06762692489c91318be0b8461b49278b4a1772489c2e905f6307a476c5350a6e229488088ed1729243e29985370d9a12fa483c6450c8e241c5e6490b8bce17a45e19371174d241e9ae8bae91fb1b0c8a548fb8d9a0d32207c123081d23b665782ff179922964528ba116e60ba45bf48a5975630dc1738bd8913b227445248e180122e0245ac57b0afe2f62452cca50816323244ec5350a7243ea1c0c1c7070122269618ccb0c7521fe2869302907b346c7df47d99ad20bfc6984077801601da3e0c035233513968c6952b040d0a9e121807e834b00d4546802501c621ea00ec0eb08ce10ea00bc58d0d8a2d2a007c0172622069420a81e1003a003c056818b18a6234c44e8900802f0a9c0ee80170bae2222127c8a703c2077412787c1051637fc75482e91d35005e3ec8349002e003c27247d983ba0784a4e883d002e003c03c82450b66240415381a5114a1f6403388b28fb310540f08021001e314c089818f240a248c48788e10fb2245a41ec017001e0cb42724733867e0cc439947c585fe36423e0c1e103be3b3470582e91da91506a4e834887633bec79a82e91c390a9e47e81a5082a0784010800f054e389470a82eb275e3552153c2a7275e3bf2153c2e905fe4ebc6bc424f83c2091e7878e1705d23bd20d2c2a711fa229415381a5048e242a0d2c1a50c26093a153c1a50762184c1538247049d0a9e0f081dd11a62cc426286c5042a0a9c47a43b18762234c1d8855f0ace177459844e580f225121d8c2470abe159c2ec87c486a3072c06d4247802e077400786c70d86091a153c8a703ba49a2127c5710abe2cb433d41a5834a093c4528979114a069448391af049e229c3ad82a710ce4a7c20593e8854f20f4972424f916a245a0f4cd8f1af20ba46aa41a589ca0a9c48e88b5114a069420a8377114e241c493838f072223ec46b824f267648641fa87c123821f748e48912834b229c0f081dd034a245c0e58755120e23d4a4e890f076224020d2c9170396241c0d288fb0dfa244c974883b20f249220d2c8a70c1a15043aa81cb0a5602dc1d081e103ba077c187892311da234c0f4887f1d1e3a4c1a881a491db1d540e586ef0bae39a447691949cd3077441d907928aa4392153c91d116a10541bb88a703ba0a9c452890b120e235c48b85310c1a0e2c1c881cb11f6249c36b87551cd223d418782c51246175c121832d1166048447694ee9cd3229c1d081e103ba5274472890f12461a2c891899a916b22d4272490b914e0aac46948899112091245ace69082a0e4445a8907082a078400b855f0ace062c8bb83df120233846af83bb0792242c257890ea197163434050a180ae4ed284ac161240d41de04d85f704d141d620185f30e3941ae16a8f4ea0c7394c1758e28a0b7032c0124aad83962ab2811c0a901422e9280dd29520ce339a580c5670b4a168c02d802495d71b7c38c49e195d62a9455d92011601275e4ea89d713ba48044f04135811a04d2801d0e917793ff60f88ce725553fbe3a187390d9d17262ba88810bb10e0605c812300ce223c1c045c78b4a07742c686bd214a192c2fa85748a9b17242a685c69fcf169ca0f444b8896194408040118022475a7f0c0112ac53f3e00895809f7f00449444f998022551a06fc01101bd3e1e008951a9eab0044a824f3d802251fa371c0110dc53cb600894fe82bf00440af4f0380225032778c01126853bbe00894329daf004491d4ec9802248e2761c01126013ace00893409d230044a0a4e8580224792739c01128b538de00894569b5700448314da1802248fa6c9c0112129054e0088152888300442204d77802241aa583c011160d17b600885ec8b6b00442da4d6f80224ef269ec01124dd34ce00892f09a5b004497f4d2b8022435268dc01122413446008925c99ef00448ef4ccb8022458244cc01111311c86008872098b700448854c3f802243da5ffc01121952ff600890ee97c7004483a4ba5802241da341c0110d05009600880248aeb00442ba4b89802242942fa950496e354d470a4b3183ba3aec1069262964f04741cb48b1865e0cec45841b5836606d2262c55f0ace177a0e2c1c509892c161c6920e95df0ddc71b4a958dbe2e22547c03316e121fe155887e9513163496e4911811e24423d0c5710f41280e9f1841490df05644374165806605924f7c0cb244524ee07d9538925b4f944534543811e150a494c0110512229c8ba4925838a4372490c331259924660e494e8922b467ca67491199ee3b823d0c69b0f4123be0f088ee921b0e1c8de43ad83825232037c3e900dd07660ec83ac9213141459849058b522ffa476c4fd124d23567648e1c882b2354476841491fb229c45282af123923de061880091db23b46d5837911ad23ce30091068f8b005c0ee800f1275091e03c82468f871d8490947339246239447a4309a1e644320d2c7c50f860694184873291e3527425f42a7914e0a9c45248ed91f607840ef836d02aa235413790d08a831b4436a86d70a8123960f081dd0686) (ReplayFast.packedGroup 6 0x2af28a2c0f9092d450612281f304960e9c13e91b3227f150c1a491358d761b2c25b512795620cc44d25123a15212fa890d30d18c5447e3138ae2a22f3b0c38e51139a1a3dd41f38f76a21703940dd91b6a20f024c06750f9a55612fa87bc1af1b261f3a87ac73b0e9618da879cfb91faa0f947e2507b882a364c1b947b58f6a3baa69ad07b289634bc1f28d34a163368c85850ef9a3e43bc7ea4c4f989e269268ece910d9d15be2b78d1d1f6943be1f48fc4a1bb16c45fe50d589122e12852c08f04e942867f7930ca13f1d7c31b804100c2332c3358feea12724cc15a89b0a123149429486e32a4142260f381db037a2f8c44e50658eba1c62831c2091d922f8c0de4fe7802a3c0a7e4c4b119413d060d88efd8356064a76ac73d0e6a1b3a1c4c38913b53b360c3817b03793aa66388d609d37013c67395769d271cfc20a803501c601cc6c98dab06e13a3e09881bc9cd3287c15889509a3b3f241f58d1c9ca701344134df3874e0a542d28df2986f30dc7ec4e2b844e08946914e0b9f8a347c1f38fb89bff03245464df38bb237b674885369bd700f40574dc58472471a1c4c38915cd364625383dc9aef0c4c9ad4d69a56a17d4770933f120e512213ec27d1c9609fc7eb4d51806a5002695c2f71ca5099695a808f0ac234ac1324d4ba5760dca698c5c504150a0643d80ae84fb0a0413e8e7a9a571054012820b02b20b1c3f14c5b81e6009236ac1490daa49da5b8cc5b16e134469ff8f329a031d74657cbfd0e2d329617982f71c4932761798e1c992f32341944923974a12b247ac15f09b922ce49188b3067223d262fc00f17c60ca462f8c8d8e6e1d0c31d4c89812e35da63fc0f70261317e62f804b00f131c617982f71cf9317e24d83290b42176237cc6fb0df2411a62ec6c50699316e17f8efc98ab12c425687370e7a1d0c3a3863b1169314697a936c8e671ccc4594c4381ee06f261ece3f1e0a083c7514c39842e088c70148d59a6e235261bc2ff1b6d30963d382d28e030e8c38084b6983f0be417d8d8e983b12dc38b83a3072d306660c8c1b85e60b6c6cc4c199b520b9c7a44beb85da0b6c77b4bdb82ba05640124bd991024b125ead1910c712f368db8ec49793049c080436fa7be0dba5e1c759039601a4aba4bc1a002495c6a54bbf9006418c6ad46d986621b62523d4cf148d2e1e5c38225044e3542151c92905452eee02a805103792ede0d890f920ca185c2174bb381fe196c5cf4baf8c8a00725d5c11b174f05cc0de449389264ca25d0cc5d05d230725c9c0370a452e365c68b931bda11ac6e24b9388be11846e64b8d9bd637ca5c5c7590d4e427c9684b89812e06f2595cb2b18fe29ea595c60116552e1e7128f41045a340a5c1c40107fe17cc26e4b7f837a3b242914b7381c6038424081bc96df05841b98371211a51ac5de4b5d8e8616ac47b83de837306e485047c183721f020d2c1b90349171e0dc85c6968f06e47f345c9837217225a0c1b917111f7e0dc87de937706e4a23490f837251ca3ffc1b90ffd00460dc801090d706e4435490b83724982483c1b921211f3e0dc87ce91fb06e4a8048ed837249ea45ac1b9283521ee0dc887a8ca706e4329464b8372192a452c1b9284922760dc8e2a912f06e4a2c411b8372046a440c1b9275921560dc93cc8f4f06e490d47a583724b023bec1b91a5503e60dc80f88e9b06e4688474583724872390c1b9223d18fe0dc88808b8b06e48a045958372225a29cc1b90e4114de0dc8c5a8a6b06e485245338372424a291c1b90c7d131e0dc9088896f06e43a641bd837206f2241c32d25be4f646804481837205cc31f4405837242841ef43af809a08f48e243478ac6156c2ee41d78ac619fa0dcc347113a325c9c48bc917b6227464b85330a6e4e1c0dc890f090232740eb82271831075e2408483193a075c5d0840522aa2dac3f4876f07ca1654923912483af101424085370a72075c263915117824ddc5f58c9d172612dc1098595116a0bfc01787a70906455444283eb0efa30620ebc48111da0ebc44e8c970a6e14e45ec8907177e21545b98bc126ee11a464e8b47116a075c3f3888517762d7424285571849075e2ca81d70f4a242c5ea44c789022e3417f8c88896f12045b782ff1681120e2408c7105fe2e2a240c523068f0d1c44e8c97090e0d1c9bc81b8868f12045ec8c5f05f212dc61b8347174112062408bb705fe2e1c44e9495192d120644e8c9705f60bf49d38b72880b227464b84330902120c47641b996fe2ecc25b8c1b0372315417f8b83068f03cc44e8c9709124ca20dccb7f096e306c44e8c9703721d1429a85390ca223f41a381e706523c6c169801b0b8a1c5426385590b22101461e8c510812310a263c651113a325c2438680896f12dc17182e105ca131c5ec44b796fe12dc17588a5187226ec62f48a5896e22945bf82eb18aa148e44e8523192d229625b8103058622744528c96972b22bc085821e896f0b0c5bf889d192e12dc5ca8b83114b2ee4452491380124a0225bc4b712262eda25bcb8716fe12dc61c48fd913a23f464b4b818d864ac25bfc89d192e14cc29a8b7f17022e9c5ec82f1176e063c9d14ba796fe2e0417a82ed18be2e5644e8c97031e4e925bfcb7f113a325c1a388fd890e23f25bfcb7f065a171444e8c971702148e38a85330a6a121c0c885229703))) (q (ReplayFast.packedGroup 6 0x3840718712900b069436392390b2a03840718073006a09f413784b118fe20144858d9310a20e4a6c9c26f04fa48e42ca807301c6038463f803524460e3c047918304cd31fe1cd8c4910a3027476b471380e60e8c6c981bd10d631fc3fb44a98b2a017401382a9154a167454b41a5834a471c91c41a590a23b4c2ca923900e64874137827d00c212a425f8595247203840718035004e0d24008812f0e262fbc0d244a981c642fc3b08a8310f64c0c25e84a900f548e60138be6907f20fc390521da43a471e13780270b2a32b412190f7281209c287bc1e703b60384071803521ee4ad404791c6a447364c5d281bca43b16540708073006a09f41378c4906920e6c0088ed383be2352422c6eb29811c4e422871284e3487476982711c89487613f94dca27f061489f521b90f602ca90cc159037a03dc1ba52138962045a8a5c013229505ae082816a95e3198c5884aab955626d4ab58af0a40f2b9c8b0c66315c9165631c8594a0371d7c1cd4d358aae45da679c1b907c1206e325867f0aae1a8a402c73b07461d0440d4595a2c2009ca638be7285209f41378cf3007a521c122824b20360c4c0fd81e703b609f41378595100a50d48db81cd0725165601e826f04960d0c03082450626009c13e90770a864ad447b85950ab2339c3889081091a519a679c027285209141258be7298e406c137834300c234d467380c3004e09bc4a1947b24aa09c4679501b804e09bc80d51c78ac242228b0c027298e2f9ca14827d04de091412581e703b645840fd8313073607340c591b722d234928b0c26f004e531ca14824520374d6c4028d35256a00f42ac907e908b09f41bb82a9108a502c5528bdd1545335639e835f06552d7e2e2889c93472d7c169484585522752389c27d06ee5354a05459583ce076c18d834300c212da2aec84504fe335203dc70d0e25009e4d191610aba009c8d886151c8e00d403d455d93464584ab680270512229c13e826f298650448d994190e721cfc02080610c3a186402685951a36406c8e38fe127262f3c9c8855ca2c3009c4d19207004e268c13794c328224584a0c5207a36239a401390cf22c3009c8b0519b8d3e12da80dc39505920dba7f3c3a7053a0a7c02891e49c8f004c7f34d599c8e389c1758d589f5b4a141ef4853896606e41ee43e38a52149423b8bbc804f18e413789a32822009c0e683a704fa05e405183e30e4201f21f1c08f04de268ca08802701460a2445381cd074e030413e8179037a2e941f1928505420104a6193b920fe34d21f1c3e304de268ca0880270146023c14488a7039a0e9c060827d02f206f45f18543177647943ae808f04de268ca08802701460a2445381cd074e030413e8179037a2e945f1818b177631fc1a293d92922214c6b9c60127e9214e722919b1b5d0f8e13789a32822009c04780a30512229c0e683a7018209f40bc81bd174a2f8c0c5956920e22eeca648c7f0aae15842b1826b071e19eca3394c2804f48644d1826f2822034414488a704fa023c2a180b3258a009c01e8035007648dc909901b0eba1a5c90788fd00820a5430f86191a360e4c7f08ebb06b630146708c531baa527432e8fad07d60f8c23b8853230618046b9501ba43209bc962808f016600f401a803b2426268ca088289114e09f4425910920360d6c1318449069a0c9c34f84bb0cee1fda80dc26f1346023c0598035007a481cab4912920354866137839b04f9484e13789a32822030490390712aed483e3ae8896a38f18748e352079a4a530a902cb7d18c147de149832aa3cb171410451df88da2e328ebcb8d08e241227f3c0091fcd132e265869d0ae9268e31c89a299332f5c24b84a1097d2ab60e58aad0e5632621b1c3630729214e6298dd510a6357a8e4c1c91265471e14488a700c218648decfe11fdd467e166837521231ba42ba4dd3a122125a6e8c6531a7303e489b47138e2612da2a4c1890a92074a666cb4707bd331e6638dc9199e0f9c6e94cc7999a0fac1f28cc6999b33141f48dbe988737446e383e719991a7e34f869b0ae9099e69c8266957b1d7414488a70d6e23f47f049a3957a268c621824303ea2a3289fcbcb015e04c443d50bb8be612da621c26f13462af401a8239292d2af612281f30496268c1d3827d04de4e7c8b08295227d1e463c8939e86b30d64a3e49a393462af403980c10512229c1d380e32176467c3be808f0d06310c8b4d3070fed42ee55e826f00c2534c0fb81f32762322683695609887322462149a3957a45a48cf807301820a2445383a704fa09bc071808f0a861df485d868302f2064476b80f9037a03dc4d18243052a1f7c24b84b923471d942a549a38512229c11c94d30e8601044d18d1aa33f0a24453827d04de50648d981f703e64ec439f80411a363fbc328866b27c1466e1738f4ca177023c03a90baa2d309bc03094d303e62af40fb93b1236601cc0608289114e0e9c071808f22d2466c76b957920da42e28cdc26f00c246cc0478abd22eb01d40595169989e535c5715161a29a339c402515f9b46040269aca5d04fe34d28a0cfe126ea301255ec24522820a5469b49a38d8e1972360c6b70d8212da3c8c26f24b2424c4d18abd193e4b5c090895d0fae1e449535155a9a61cfc3a1807300ea030414488a7074e519407186831b5603e432e514b803604c255ec94d056a) (q (ReplayFast.packedGroup 6 0x13cc4e6448389062102765c50913990cf619d833d13650d96666836519f535be6d5802501f235ba74bce1d1d2e08447824eb7874606f2132c2650c713aa620a8fe10e31046e01d811a9cd30c5409845e38bc612fa3c8cbe30695099613287630f21394e75884091d6d364e1a08ae49ad32f8ca96426584ca2352389c0270e250996132944904de4ad48b68e53280e35a40138e1d1e260a0c7994d918bea12da6a8ceff1c2e0a0c7864d37a262524c2024d178b2241fa67dc1b91b2206f2638c34d21f12fc657585288e271c4c79146a39c323c541168cfa84f3009c5f88c1304f22ea21c4c5a10d4509f6854906c84cb099431c42679afa0bfc78c42658ba645dc1378265047645b413380271c1241dc873426584fa092c2e685d30482099c013826f1c12023c8bf863b0ebe3c4c63881f903e6099483b80a3007a281c1c48ce71d8931c60138f1304de3824047917f0c761d7c644838922ee31c2644c29103ce076c0e694070ab931c60f381db004e2f340e68be684fb1e2c31c823d22da099c013826f04fa38225f3c383070a27aa133c78b04cd1dc64fe87708f232f54013909b0e4b18ec30790e921cd1c4e0138eca84ab17342e986a1215209541cd90a9013a028c01282c7072909563af863f2136333412a426784ce23521dac027076916560188d548a833234193426784ce45b413783612182501c80d4361847a18e2133c2670c71053e0a789e484cf099c137823b1dc24c9c186835b0a8212fa133c2670c710ac60718c7e84cf09bc13e932706b60d8499f824104ce1cdc3af839b10960734193855c84fb01d40ef933f1dc2023c99380e301c20c3491184be84cf3b8431d42639d52098663882f51bd10356090934f25ad02ae7fd91bf1b8501060db908f0541009e01382610d9a03541d3826104de009c055804104fa5044131861500fe4f2c4238c8904cd0986055834d04fa010401380ab00fe09bc03094c52796211c1318267282251247348c1506b60984854830d097d0986055826300820cdc130806700d624e2131c263056225f2131c0411265035613780ab00825312055c02704c61b34392826f04fa009c1318041074e02ac12081f501aa424c6c98d372262099c841871284c709f4392826f00c2009c3c8823b053a0a840db80d50082545c60a8595001e163c13183488b2b1c941378061004e1e4411d829d04fa0354a8b8c1506b601049cf82a101924a1489881b7074e02ac9e58847001e0d242ca858d04c51e4606a804104de09f439283a7015609040f381f30f2124b61ad82d10ad23052389c04104de1c4c9cf426384c60d6c34fc69f06551c9606a804117cd0356848802701aa08f413790cf0082354206ad0912486035213fc5d70691098666d827f1a2d035601385d721220e9c2e687250476425c94290cf00a6464426084bf04fa150c137806100820ddc0588191278e4dac49684b70ebe1c4c1308951297a035413f8ae715be4b4c570492d897e1a841a44725804e174c8bb827d125a009c2eb85cd212209040f9826f008201849e588470e4a453c8a6826700a61c4c4d2472584fa05e425f80410e4a0e9c14981bd094e1c4c6279560a1ef15741205091804e175c13780610c761d7c2e988d504fa09bc993835b256a15a4020808f108e19ec3fb492d84de0104058491d8aea0b34699426199c609fc6a24041808209841a680410d9a009a020c91d01820e9c130826f125a009c13e9091039a02740bc80a321ee0a848b68040a1ef16945dd9062a123247406083a704c209bc013827d1ad2178402082a11b2646ca020c04123d135a680d90c0923b09bc13e891d0316481248ec26104fa35a40bc81cd2a4609bc013826104fa46444369091256a2474a24509184ce1c848484d6984de4b1413095231ad2424641382669ad309841378d69004d3b5e3ab86ae98ff03842638682970b042c086896693c3163438588b48dcb0dd4372909093af1634325867a8a67156429945959abe33841f38c528abb169444e439993c247cc4eb4135807604d2130c59504c2009c1378399047a1574a6980411a362a248aa455d804e09bc13e855d11aa247699f891c87332e141cc8c7e9b27150c047917f120d34de1d3914d0c3e32262a189068733009c3668241074e1654130827d04de501c1cc829511a931fe5c2802704de0184a6981f3047632225c2c0270aba09f413786cd0482079c0ed8d37123b150c7708906907f062c5c2455d8b2a009c137951704e34ad446a42678aba09c409b826681bf037c43680f88733175435c85cf0a6e241c1cc86e98dca1ba47c34805980a14da2cac0270bae09f42ca8191260a12fc8c8818b10da027405181cd107e01cc0708805187d20fe01385d704fa16540c893052322062c4368179013a028c0e685d30b9a472c20284c1097e009c137884b17b231546d18025100b077c69b459584de009c2eb80610b2a09f2389c0e904fe39922cad01b0c7512a63728374834b12fc955906c804f06940138639285102ae01a80ab241a20fc54642a9806a483405741a58c720692130c8a7055224720d2c1a5195a009c91c859504de090c87b8d36834b069491c859501c2038c13e826f068609843b284b326061b1c0c8917b07261fdc0f0871284c3009c0d2923906861654137832d04c21b1c254891d100a31fc9938d3698ff) (ReplayFast.packedGroup 6 0x1d8c31c80610ba2029404f827f01c6038431d874b04ca10543618a4100961c841438b3d06ce415a226c639225e32221ccd0e7042e394c75e42658c7244bc64488d30c721744897876321362dbc31d8061013e02948c880e301c232343a586c319120ddc47492bb014e332c520872122de28a40a282650962430c2268529147a27e4ab94265945245bc25c82650731322613f84e496df352c31c912f00c246442e885cb04fe46946b7828700c21d8c84d8415014a027c05392bb0c760a443078ccb17a624445b7946b0ca21494514939713fa125c6444d6f80c20a143b1909b0c7244bc8c8809f04fe18ec4748d21141d352e030809f0ec618ec307874b0c72038407185d1014a09fc3618d4b082a0a1c520826d0e420d9c7a74d4b80c20a1404f8763213618ec4748639225e464413f8d2109ca283a690ced121ce0a2c7514ba980c2096c8d8421183b6084410b8ba898e331c40ed4c3d987a3c02644c52914463a3c1dd8f8e829f27f40a743658746013c1b24abb865e2aea566c9e506f62b32599c8e915ff553c8734a658a0a142459946a982b233da34cc2cf0d320b422dac7510cc61aa21f7c5b50972148434c83ee94831d2c6b7479b8f365562285c50b1a4122060af80250a4a4512421c23f0c711f6e20a8eb30d8a455a0adc4e313fa056c4fc4097812e09b23cad04923ae45ac5c6460da91e149202dcba5093e016a285cfdd1c9a1f447e344d9844a3a0a1d0cd411fea0fac81e426589c613644fe406184ca37eca1b8060866b07cc8b641bf8ebe2202030c1bf0ebe0184132863b010e3c12161c5d7195a1d7c87a92fb1f9e428431f8fe0837f06fc8b6833504ca0b0c13281bf0c7245b44218989280e3ab2161c1f31409075667385a325560f6a0dfc6391bf6018413281bf260a07443b3909b058609543ed81d5097a142c4c48a5b14d2377c53689d114de2bfc1d080bb0c1a107409181c10f291f6e1d2876703a24aac35090a9095e2e6c0ee85a5231a2acc32d85d30dc6332c25b42c3837e37ec030826528d23c14043830c84ab44c4a1591d2837f09946fd8a71037e32244c481c914ea29dc52d8a692312529427e8835148220241e3921f258e377a0dfc26500c232241d28639140e43f483b85a31d2e46dc4258291037e07345ec90d107c24aac85492950586426c3a7873504aa352c5388545106a1f6c53b89d125de299274bc3af255653b2644c6391d2e16946444e9784ca37ec74f805d1d2d3a7e030833504ca09045024c8999124b141054e979d3e26226fdc6390bae3a5a5e6c5fb009a092a265c4cb096d01860308e97167708ec31c48819676455a030c639212208fc44085d706920e942eb85cd04ca2f34533875f0b9a175c5ea92c51bf60f7c0308ec4979b1d7c13281cd17aa299c5e6806180c218ea440c6392122175c2e6823f04ca09fc1d28881260a07448c891b71612526c20a90ad14ce22b470550ad83aa469c856949c9103424413f83a50c72175c2e6823f0b660cb4132888113123ab6456839b240a51b46db488190960a4413281cd110246dc4c48a7514e23ab40e4837728de105434290b1234d09fe31c827f21212dc60818b70a12323ec31c4eada2264552456c8ad14ed0ea61d482ce9d3f298453a80fd14e13a5e19a82651409247648e81e106e915be52e8cc705f215ba6b4c615249931c6600820f176130f671d820f1d3d30e61af82d0813302641ff44e5987a30e474b434b9776081a19ac20d1ad20cd413280870c2a184427290ea866b2cb41a58335041a31c43a186110c2a3ab484881d110964634a9650919d5a212c1a5826518e2021c19a820d0c7242448a48e951d8a299a8a4cead18e2099404390ea9d5b0d2c6388615041a0cd43a18ead006a0d3444d5091841a45249114c718c7208341a594490c761d3c95d830d1ad24644148833504ca487463891b122da501c9e58c1522c655442c6803b21220ddc1b8831326114246132834b243a42448a784e32472125c04484030ee201ac871514f841a453c5384c71869618e4106830d1ad2212c19a83a505222f648e28c70a34f027405180249ad335a4026820d104d35a6646820d24c64b241a58335006a35a28b8c4bf098211f45cd514fa34e06744c48a7714ce453c8b8511389fa29da5c5c35f11d9270688986f713810d2e3b1820d0c72172c86084e50c720cd41a5884b0d9a126a1a5c20d066a18e43b1863b21821a5c96492631d5a1b3401a8e84866b0cd41a58061061a0cd41328b8a8697083419a833706963c125c5c20d131229845338a7514e2453c2df8b8a866b083431c924704ca262453083350d9a30f2924c12d10a1491e3b1942f2a6132264218c88a47f43f4ab691caa4771d643328a8b22b93e06325932e9a473acc36191569a1b48a492b90b8846b343411a8e4f0452348a11ac22b046a3372686cf811c7208b46864fbb88e211a47dd5239a5962652466c8cd0735488e25f86a10aed4876a108a74a34f469c4e851f387f6281a8f4c1e7040a17160ed85c4a38f527494a8b9aa37f158486d515594ea0a9453b514fa9462622849cf5526a142465388a75131229dca838a6a9b27364c4d2501b82be136a4e5c4e709fe272a765c4fd1d953c561d28be3004a06f407d832a9e1b057ca6646ed89a21bb2747c9c712fe28ec4868a36939b1c8474748419496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c8c686c30d7212d425985b3260a018402e934924fa4b2447480a7014a038441390510a4e226c4e6804b02c2133c59e816b1b4a348454f416ba2de0e645128a21141e0f24406405b803e016c14892bb02d60c34921891106ea01840538db482d7007c0e8805b01ca0c34307955517aa490c2fc801f260a0184186805b014e0744072860f2aaa4aec14880bf03c233dc07f84e10a4e121c64680f30b3e490c8c6816b04fe0cdc984416b909654b203ec1c102d5016e00f830d0c1e1d9c84d9243269243a42fc801f03a24d2492183af00c20c342cf805b01c2027c0528c8d235a13140df801f04fe0184186860f0ece426c87480a5014e1d2c92181d100fa0cdc39084e5028a3d3c1bb82851a4228344bd8921138506fea548f1480b7018400f830d0e960744052809f01c236ac03987210332016c65b893b0889016e00f830d03a2018404f80e1014a36ac039834d0f41007e31c805b00c2007c34b81bf123d251617d82e51c61247e052809f0d9a22f248bce2b19ba08cc72748f1881a3cba469cf2f1a82089473b48bd864e42bc5f1405b837e016c00f834d2245224645e8a288ee3269408289da837f01840f0801f037e1d8c31d86390ba2332c1658651014e3184366860d84c64c22222c367050d075623191df1ffd06fe02d801f00c2075487e8639191a06fc306929522ce016c00f8c8d037e1dc43d0833d08891dc603081d500b643f400f86130c7232340df860d252a45345d48059165a168c05381e1259e33dc1428b0701e616341318f7a8c1b168c19492ab02560f82222cf05066b344c1128e3e83ab18e402d801f066a07843d081d5088a458c2c680612322029c0529397257622448ab860d067a178c9638fa50ee227f47d489c11625183603092bb0b1a455c148805b289243a4053860c9123007c19a87a105224aec31c805b03c2075422291630b1a0184a2490e90332029c0529397050a46c48e2801505aa4bb4306833d0bc64b1c7d289fd112118365178ecb0c1a31a23d0c061013e07840528be3074a325c0f080e301c201343d081bc917b26bc1a08b10908738fc8f88f8a86c3089c7d3433580b60d320dfc313062a54b202dc01f00c20d84052809f00b610545f181bf066a18e4646823b06550cd603092c3140e0cd431c85cd050e454c164936c837f007c1b08343037e210c11d88f09087007c1b08343037e0184052809f00b610545f192fb065607e467384cb87e233da0dfc01f06c2018405280a7272e0d0c82e884300b610541d284bf0982132c8c885cd0ba60a1c84688bd1736234c95d81bf002e374a469c1a7236d22f624f80ff161233da265c01f06c20d0c82e88430489016e1b0801f068612fc02d8b3b2939016e00f8361068612fc3508843066a0e940f0905d048a46442e9805b0ebe18fc761909b099643a42fcc13b21cd016e03083611086007c1a1905d048a174c2e694ab03c212fc1428377013e0294053832d066a0e5c5a5835d05920b1c1af8ccb0aea222467b8d330bf21d3c22089ef00b60f1c5c184e3157e22448ca8aab107220dc152878f21e227a445e89b2912326bc4f28891116704146f4489195e22c4a1f8c4bf1b462e6a1b0c01f00c2029404f83f106c23234440d0af1d090fc631c85d707e11e8607d8cf6888b0184052809f17c6325a1f8c5cd128a007c03080a5013e1e842e9857507e2029c1d284bf098242a495586a1272e07e42e48cf70cf6111416384971ffa47cc29247eb867e2bea1f8d191049509963f58604803f007c03083f10ebe426c132809f17aa2ccc5964443802a44c21f8c26520da007c13f83f10482079c1328639097e018404f80a5128a2e942609191014e174c2e685b3191a4aec4408ce7095a334c044847b08863e9487d8889199615d44de877113fa25dc3a785f91f52224414289c1158522061f88291003e09fc12082650c72018404f89450982174c0618a0721fa4d6c696954321b21224243930887e3007c31c826500c2029c13f8abf232208f444088b3122e0fc40ef8a4087e301742d990fd21360f1c3a783f11201220600f863901c2038c0398265098212fc03080a72322029404f85d3174a1a0c6d18c551ebe50ac31d8a070e7606f463f8f0d0c4a2202458cfa91f1610347d2444da00a407c1f38d4c87df09741ba4265803e1d8c2eb917d04fe007c2eb930d04ca2f341244265803e09fc2eb8cad0ec63f3c039820b0485007e1f7833707de007c45888d2803f09941f7801f0d8601843af8eb30e2e029c8bd8262803f1d7c13f917d0c6e183c308924d237a007c46943ef84fe099431c83ef098206642628b2d0c22332c8d6891f11824c221f7c63904ca172c2e883ef074e545430a8ba91bd90fbe31c912f04fe018413283ef234a1b0c053875f11a63acc38b917b26110fbe03082650c721b0c20d86b90ba2029c3af909b01c6038459692bb180a0ea493183ef19950996030844d22da18e4a1e80150b4a46c4142916704ca09fc0cc85df05ae16347a7444d889a099419b4b6f88123e7a51ec5a10b46130425f8ba5095a1114580444d80c2113431c8265014e16cc51e4a418ada229c8748d20947b28bc5148ecb12fa28b450b868d2701137e07d81bc84cb1d8c86082650522018404f8763213618ec47492bb014e18e48c8860d09be113451489fd207e409c2048ff484cb) (ReplayFast.packedGroup 6 0x8bc6714a0b908a1492132c58304ca0ef2197c32f292104e609c81e49413282c5044e97947646e451a45ab99ce16aa747c0f705a53a168f88f749c1338247a44b4183be2d026e9c5a319e536d682c8db51ba63c625a0cb410d6539d670e8cfd04523c12727c8550ae916ae95583db277216ac1944e478b4a54f2722d317225d38ae17d8f7a9c2f009c7824daf9f66391417f82e91b5e41bc7a64e099f560ba471f46b38d7a1acc29b864b2195182e30590989bf70b7c70a4ddf818213226e9c2f51c3136e607b82d49aa3009c6a84db5a0b23bfa6d1c7432551358e24385289a972b9c1c389da98ef0b9c7a84c3d95ca16ec5714c3389124c0a108c21107c113a65738ae109d22b7a4e1c9c31e292f9e7a98bbf85ce36da577ce7508ce3582356c2fb0d592b1661b8e4a94ab358c8ff49f5980a4372484c90913e902660af8098948f3fec1748f5c940f0c541ae81bc9387006c6a581bc888b2bbc5df430592ee393a108d115168d03f6413804f00fe00d407e874b148e076c1d28747074e012c00f89c3215611141088c77188a28841e48a17144a0c14256934b184d270e60480fc888b2d3407ec827009601fc01a8b73138603f4983860c81fb281c03f80e301fa270c413872100fe209c00f927d17ce45dc2ad86bb068a1114a544a198eca522c2a54a07938638741e289dc93fb10aca6786171865270e07e89c30d9a1b0c30649c3904e013c4e1939913fa42e417992d893fb209c02780fd13864e64363938505fe4b624e1c035271e058675f8a1e81fb01fc00f85e1104e013c0718035271e01746d1816123f20d3456280fd291612bc2a587370e7228645238a07066e27f207ec035271e01fc00f85e1104e012c027805d24460cdca6b80fc82c3368c03f801f0bc2209c0278035271e0d344e18337217242ac4418161187a29524e1c82700fe007c2f0804f006a4b2493189c321560cf485c4da380fe209c025804f01c600d46d1948b069a36e42a58737143236d26dcd2231b6b0cdc7824da380fe007c2f08827009e388c4e0834d1e09111616a8ea7088936860af84e09b3b10540c594ba9b271c2c42a415982b2467a5fbc18502f206f2191c3a501ee0c8a5c6c557230123b616a89d311d92dfe5fb8d548f2b1ddc07b44df92fa47d44d840f781ee137a07ecebf01f911be0ee831916fd07563ca8b8d08de0752588c9d51ea916fe2df8b109b1f0ceca424d8784021a4a6b7c027044e47c26a5c32b02ba4d8a696cc7d07f934866bf845f1b0d34766fa865119bb03ec07b8eb705a132de61c8398994b31f4201499f85f20b9c77b432f86760cbc4cf4c9d9c3247c47884c978eba1b3a644c6510d0126de4db810513d931fe70b8d7b05ce3bd263ec5ef217520ce47488329807021c8d98c0298e3041409f4455899a115261ccca51aaa0bd46c74bf785fa3892118c231044639e25f3c0871c8e300a5eac2e505f638ba542c13f03922a125e6cc9d1b092ea691493530c3623da5b8c9dd1c390cf619e897d067e28b259ed20f06892cee44b91e484cf099c70c4b338ce214da1b0c3611c7d27766c282ff1e6927562fa85f10d8107a65b881e8937b277490f89d48b7f16fc4de8b14962326f45154af18eba3472561c3a523352aae3478986951f53cc6174833906612da532d57f25710ab615689e694ab535c85c8a389367096c4d94a51837a0a4c24d40fd81fa2952520ca2b29962c522eec5610ab2177250cd2c9271e2202508c2b712b52836aab8a22940f4b2493e8f032155025e0aa8096930f30bca79936c81fb286452880fd130d280639f865d0bd927f65128a2b12fa2884a118a1693df3c046bd84671e0d27a62f6842e939b346c15049c3a4fa2f8c9c793f71e0527066c98a1e937b16f42dc8a2c855b271415689d4936708042ba41d98c8e07624bbc97705f20b846ce49779eae0b9c6dc47018ec61c0249dc02718f924b611f88fa915b2f9c4564921850a24b248fc02717ed24769878fbe91e715647cc48d191a23bc246cc0271c1122ae3d08d2c91331e8444c42c1804e0b0215ec027057908461088c709137196461c487f8ec221fa443c75922b91ffe0138a8e8f43545400745c583ce171215ac2b511e50aee01382ba8a3722ac82744e5874a1ffa267c37b110d13160f08da0875f11ec9a643999af6385c17f8f0e810f009c043427f94ca140c50041bf93f229944fa416b8682257a0b1c0cf0379058646c8fa8817b35fc70d82e71df101de7928e1b05fe35fa030c95105562a6a02dc03500ee02b200fc01f00b618e459693050ece426c286924f1eb6490c0b1801f03a2058407280bd00c2016c59692430c72167c8d6841b17a646343b3909b1096183c982850d249e32347ad85170a3645ec0b5827f037e17441cc946b0fed0e6613184e51b4a348450841bf803e018402d8639191a0584425924303a22cb42cf918d235a05ac982851b22f6106c3b3909b0a2e12f434c87f682d70ca4366952c82c3007c02d8b2d260a1d9c84d850d249e18e47ad924302c2058e3c585f882c3018400f805b165a1d2c31c81d1260a146c04f859f0a1a46b420d882724fa058c390405b8c72007c02d85d703a248fc2e885cb096a490c9828061061a4aec307816101ca0a4405380a521d2149c270946b122224746da4161803e0c343a581d100b6175c91f86cd2486)) (q (ReplayFast.packedGroup 6 0x37a7d0c1dd20c5206e39b881a9be703846ff4d2383ba37ca008c3a50021278620a8d228dab1c444f044f589ea1b527cfc1dd21113a4e0708e9296e700ec5b94bab80762eaa240c1a70901148e1d285229f33024483a4b8b8e7e2e2a754c75d1d512b4e178906f1e9d0de61bc838515a50446088810f004912b607784ac9d0b021c14e8c6281f70b4c16880fb22553976aae90769b7b07cc955469b8ac61a6c98b45cb9086172c7d54d6ba55e07fc3a188809ab73fdc73c8e5d23e134ae157894e8a73079c0ed853885e32adc6de82f11a56356a178c2f105de35aa715ce2b2af60bc417a8e4a9c0f381c0df45db8906176c8ce4e2baaf638ac71f4e399d0a38e26dec2f305da0bd46de433f916e0cfc4574cef81ee0b3a110c22119dd3e560dd874b10013e4e1f490109f232004215861b07c1335e17f8cd6843b08741cb4f8f8686091414a85fa893b418401243cf8d16048c1e7849c93b3276458b4f79a72e3de27c4c1f51a793de6089839701e2552223ec47d23b53dc60c081750e41398e00692988b13430c25e45878b12161c731857b1cbd3dbe8f88ef89ebf0c5c1af84b69eb72f542174db39b660bfc7e14a47948e39627abc645087d2c7e1d182ce89c3057c2704b1d84b23ca22ddcb1d0b762c7a7a9c00f16ee3cf2460c8c110d93d46122834c9e9b1d84981406d805601b2557ce3326b5258655789609c6745347194f47a81e032406683dc859b22641668f289dfb370c6f283eb199138ce7198ce70aae4fe277ccdc31d170bfc7fd4d9793b613cc56f445b895e116a675c17f1df1305e10c820f19c52ede2178bb71df92f9eaae936c970f2f9c17c82e11b312d8e75d83131b2d0ea65c38e8b182e33aa14ccb6313760a641d44f3b913a09126cbcd9703d13ca6494829a9e4b08cc1138ce49e3f38cc94a46ab8eb21aaa66fc233044e337a15bca1f056e2542785d14d185e414a231cf3708c63c2a78cc02d006232ea6f6c1df03ee0a546f64f11848a0d0c9ad417782ee42ca70ac0a1015200924f9c31316c52426171899f1c2913b64f984ed12112b26564837b13bd216e18d834882c72eec18c8162856f0adc57146d38da64b3c4ec82b710b538ce8a68ce711323c7c14d469f8c4a1a7c1a44dfd83ce076a67fc245068622721aec1af06ba0caa66ed3471c3a3cc41168cfc99b324a414f4bb59c3e3cec1168cfe85cb3a0408c8be301e60caa0dac315062e0dac0da81bc84432ed466e82e519b237f41108e32905f0b8c6b0479b8f3620ba787cfd51a3e392c3e88fc49b23370c8f88d6097ab031c82d49cba08a3fec1f58d469083272c4204bb599de33746c84ba197422ed20c1cbd51ef105de0c181770379373617c82fb1b993a0600593349cff396475882131a5139767fb903708ca411272dd28d20de196495e436b837a0dac6dc4db197c60caa685c49f08a5296616884448b13161c2c4857f201127ee52c89fa99bb0b8417d8d0b045a3dc252cccdd1b61295e52c8a569c0f141428189ce9b63396c73149fb9d0e39fc72e490993e62422276c4ed0a0a27ea6c9c15709b5251637089ba914325144504d9199d63a2c1108e0699bb11ac22f8e8099b333ac1728cd897ab2f548094945928a3a1c1708f6e972f33741694ac5958a2e263568e7d05fa3582586c1e703b6061c0bd8bbb121d17ce2f990e895535364554428182fe0a02487c18702f6243a02fc05f1b623fac1f4900889c31b8c27045cb9f1611947d14565891e4cba29ecd932359147e7908cff07ce3ca2202cbfd0e3106e60dc81bd080a031c0124093837206f4049802487b7009c53343378ebe3c0a165c0931711098e1ed83dd0ac22e5a10bc5650a3e14f20d2c6391b22069419b85d7096a12cc2e591ad0ba21d9c00f800f0c76426c6658b0d042e085424d82cb0352152c9948262842f45bc10b897d127228841c08a249e0f351c2328d3e82d705ac49c4f03803e003c88b4bdd82763c1219bcbdd04820cdc6c8c1a50ece18ec307909b17e5343e043863a866f0cdc95584bc99e73b0c85e4cf1804e2622666c33d16dd2f765ee81a50ece007c00788890c76426c8608569095e04ec58690e91d8a1bc41834bdd834a4674a248767003e426c874891b138224e475190e29557007c05841a5834a18e24cbc4b9199a12b24cac70b0fbd264e9f88a0492cb02c40578013227d06960d2801f0bae172c4b283a509364aac36181af035206dc67990971326018447190fe932706944b283a50936172c0d481af255633cc2eb8ec516623c124b2c965034a175c197801f1326185403091a512fa344c03389389327543c0d24965834a175c1978f04845f31f486d40cb825a032a10bcec5045e085c6784949893e2c32283cfb91f9610247eb41a5834a141a4a3c995132e25945ee89928137026c555493d83164752379c18d23a9141e00f91a50482287c49c897d145a1bcc51440cb8196141a498c9311292251c462893c982b4cfc6c88c148acb3e442b28d0e9def1b841c94ecb891214a25b7cef71d9610345b745b18e7a16c277cc10f02e606e40124ef79f263ebc2038fa09deb286c1be8a2e9de319bc33b85749da302a405088809d973e3c2058f889d6f21ec0564ead842a0cba030c061143d3a8e033897c9d3f346417f8cc088a7194c229416b82d624ca71dcf471c760ba47ca42238446) (q (ReplayFast.packedGroup 6 0x178c963891521f6235453394bd01d231a42068ef889930e541cd82c7234d0dbe0e886e51a6e464400f86cd0a36545c1a490e916120dbc25e949d173603fc55991a70dce0e6a1b7c1d1095e2a0c1ca949b073618d424b80a3013a469c8808be301f2335406084c906dd032e10e801f0d9a545c28d894504760a14a0c809f014a0d245f1870d098212fc350949d01960e3486484970a2201ec86d85f88197007ca9f8349293a3a9c05383970ed2202c66a8f5f019628ca386c01f0a361b341a4823b050a506405381d10dca21bc1cb87611e9a2a0c38684bd116a1a84497807a90df1b940e8809f014a2f8c142823b19aa21bc67b8d331612281ca4e8c3c928b464410e480b850a029c1a4839719aa0dd443781e119ed1b960e891ca8b071cbca37447f8eba26444a29064843b087423f8245280e2b141c789f30fed11fe10e80a7039a0914a03847f0dca28e49ad855722ee34942c18f3f1e251b9623f82450626111223fc21d039a501c12280a701a2064423f83431e2238b48bb8d2518462ecc0ea849715b5087610e8ac4862336cc724421d88fe1b9410e831107261b8489a80870d7609145d9875d03ba0d0c5be8d5f173e187c30c855b200634b47d190e68dcb11fc10e831107261b841489435011e09148bf91348cab023c92a447f848a0d2418987f686230c44122821d08fe1d7432a86e5050e419462586dd03ee1b843d146e58e3e12145f846558eba0d0c148824503a244247728b5f0ac21b843c6447f848a07744258291014a0d2482e81f903e607ec89c8cf71792457c7a6876108fe312a188c24503ce0774425821d013e0294137820d065a007c142838d0fee0c4c5d9905d28be4ea44f9889b0eba15a42ad8655221246cc30f885f1c423e8c9db86991b42138c692899716e20c4422e8f6f27f9087610e8ac4866b155c2ad89a2843b0e6c19a82450626226c5d9829106ee0cb400f905d0d9644d42e28ee5043a35dc2fd8015173e274c48a857b29ea138c2428d25131908761cb809f050a453430c885f200608740a78c6888ff11fc2ac878c866b0cd4222450b8a1634946a5433581a23bdc1cd839704de0a44142834f2a960914422837521b607740fc81fb0e6a33dc3728bc90b26202c23c85272606053c19a4ef7873609bc1488285048a0d2435283970d9621141ba854326b63bdc0e888b9896a22e277bc361029e1f42772c1d1221228e2744c5a7227939ae3008b1688ff11fc8404c5386262e5a611c1e9004e314c0f48ce1005a308a716c5570b2652fc44e4ce99d1239ac67480452a65150e39f85432365132e0ee834903f2132a6afc393258a0e6c3708d30866b375419a81d8857b189c15e4c2398a637546af8f45184638b276fcdb906553a5e04390e689d7007c5708771134a2b7c4ed8ae309d62ca24fac71722b227d24c6c01f15c2276c3b889a5257e2632747cc7d2aa93a3600f8a7297e32fc42904e878d8630aa51cc2911e75160e01385828b7f28e42df8a1e982f305c8f647cf8ab227a2129c4c904a61f3a6fccee51e252cae5958f16996b1b843b0871887c32d1c1f04c4b882a164c2024c2baa7e4cba59ad2031cb113b69f5810083671d040d984dd09da312c61582df1969238e4718e08946724bc45a45bb94662cd42dd4c03803e300a5c3d52f21512c9687b824a8fb31f647b98e8d05ce37e2590c1dd00b2009258dc7171dee1c7a56bc6c30bc1075e2ab81d6958303dc5c3482d9e8e3c2a2c1c56f14cd04960928f1486232b045908b2516362b5c188882d23d508ce7898d1f0b0608cc7ea45839f72347c7eb8fc50b065202738d0a713b5399e1f38dce9c6309dc1418ede98ef31dc7244e2fa6a62ea42b38f3c9c27351c67182e91a0d359e7088e030516387261ecca129fa09125c3ce8f13a62c7a465cc19119525de0a78f2e860b25dc6b38304964f48045364a35946a28da2bdd2f5164d0cd62bf857b0af23a320eccc3d066a2e1c2cb8f451c62384c74381d91ce130f6741904b05d23db25c3cf611cce0ba480f4a39841a16fc61e4a31946228e474b89c6905f2e1c717882f1c9529fe7e98de305f239da53cca7909e229fa4e1c3a5138528d651a84eb138d349e69381c712b53f2e0c587b69a5f019467e4d279cea26ba2d8c7190b62101246dcd2f11b6349a7e3c40d081237627e1c02714e93efe3b1863c9af30b846bc4e91810e54ec6314d0383e64a1266bccd71a0529661ca8a589ceb072c8e44c259796273a4cfcd7d133e386258fcb1f184935360138a6a850302c401d82809a13053c672cb8309b518f6aa6863c941730646b082dd1c5d0d865058396866b33946a682e91a1108c673a822384460cd2115c22b04620d82115cf311c3a08ac78249f99fc23a4447e49cf80760462445c5c50415201e70e8f1305f2361206bc1c701ad09fe7df89ce837f06fc4fc827e8827104c381880711153efe27f8a529f67043c29c44ad82324c6c2564fab8526441a7d2cf651fa60b8473b4095812a27a224ec2c709391f468088d411cee1f4481e4bd985e24e2c7a7448197b2238210dc1b30901000e10d80029ea74adc1784d8786023d4a2b2c6c30ac9187630e8d86939b1e844e64b8b8e6a2e2a0acc02102b10de61bc940291e71e844794c5b83c2316a495c00f003e24aa51ec56714793e8e2b191409a6f168c69b40df8042) (ReplayFast.packedGroup 6 0x4394447877e869f0f246c0432580e603f2191c0fd01c90c8685783250ca215d20d9cead0679008607e80750642175483f83210d86008407e823f1c56038c070860d29562e4c5e28ca705d2309a06fc6951245008601080fd047e06cc71580a7013a2e640c8817901be093e76988d681bf0384053809d01c603f4039868301be075424b8b831a9a1c9a10ec415080906ce361832080430c84361832101fa01cc01081b30e963e5443694cf1e7a367425894ec836703f411f8075064200842e780e304a201cc12780248043038c061879501fa030c03980e30036037c19080750baa008419194cf29da2e942588e4311ee08fc0d98153014e04045cc8f4e83670c8436480fd00e6030c071801b0042037c10e823f069e1d04436865d1f0e0fec9d181b2869f03f403980e3004201d40de8c7d1e190c8e3a18dab1401093e399824e86430c84137934901fa08f411f820d06460d3ca158ab91e090d3e19183212692007c8279517043a03f411e807300ea08fc94280c3069e53b4782813b11ee3c344588cf702522304a50434f97ba10ba191c321003e413c07e823d047e03f403980e101c633dc191906c8643007c07e823d047e0c84a69808716b6387478282f51e690c8600f951704e2007c07e823f00ea0874827934901c60384039834f064251a21a7cc451236024425f8c3f23510c8607e823f043a08f487c430794d2299c52d8b2714c108761a7809f013a481410e86c3069e03f49a4809f012208fc2859437123508761a7808d01c203f4a3a9349013a027c04883f1047a08fc178839b1e9a074443681bd119a0e6c3b0821d064201ec0438c39060d0d3e07080fd047a0fc4a0c81d100e6007c270868303c215c420a904f11ca12d43b28a1909661ae46ce9137260653b4098886d032206f44fe834f0c4201ea270c0fd0a66138411f85f10d86180c0c8818d05e1180e8ba80fc8be303f40398533232213840108075016603840e88519031a12f44368c3e8a67138485f81d101fa08fc11e80e106460fc400f854b0e6a1cec3b29219098e54fc8c78a5889c3074407083f1014e0a1c27085330a961cd439d9219072d16267fc8fed08163fd22c3c40d0cc114ce27083f1050e312407081d101ee13841f880fd050e4d24053823f047a0c8c1cb88452432149caa284b52061138607e80e103a24d241f88287047e08f4191801f0ec20cac43f8f4d274221b407b84e12a2e4132270d34901fa08fc35c8ca51416246a1f8c1d101fa08fc11e81df0a66038419183f10aae15842b185cf0b4627a49a490e920610fc60e880fd047e08f40ef853301c20c8c00f83f1074e4a14a6980f701f24d243a1873f0be22a24874865d1f0e40c21f8c0fd03be14cc00d83f1014e0a149a4858709c23a4c5e945878e7621b428dcc33022d138607e80e100e607440ef853300360fc49a480df050a029c11f823d064601d407b809b2062077c0e885d50eca2d0428d84e111710fc600f92b510264cfc3f083f08a67023c341450b803e17840139349209e545c873955500e63cf40e8823f047a0c8c8368f04895b102480643c38a6a3e021cfc4b7062e26ea1a7c3970a4e2ef4846884480f3162403c4071805601c2067c049019d0c6e1cf8ab084cb070c0b441d98c0639aa0adcd731411006600c8a1d147e284c5488a4a8033286c5078a210032289a09ac4ad0971032e09a86cd026a1aec36580cb02b605cc0c680a7007607348768265082a07641a1884b01ca12049398d3311de3a3c07a90a520360f0a132c15b0316032a0ecc13502b607341a194071a6a28e20adc135019614cc0ad831b22f6056ca88803b0166045c63084b101e203d425a891304de1a9414382451f1e3284a678d090a15056ea88803b016609bc63080f5272e045c25a845d068608340688285048a2abc692815b0dde1d7454a891507fe0ec45238d5b1c2635bc674802d27fa383c132415b9a4a544401d80b30b0e0a141378c6101ea4e5c06883971ef20d84570834f25ea436c0ad81d88a67032c275c48d022d13263ac84c8899704840e087572a050fc62b0853286570744541431ba2f61c7a129c5170e3d08ce25b831b1a6104d609a884b0522032c2758415007608cc9028481039a02740c6940718b6469c939871f214a1f8c07a8b8311b24644a0184168467032c0538c6109d604d401d939704760a1c04d8913022e212c1a4832b0e6e2d7461983f0826b13ac0658233240a063404e81cd026a105401d884b280e039424092731a66316c08880f504a647e467283c38e3e091446c8ce71a4a29e44504233819613ac01d80a7272e09141438233048a0a441a495371222261c47b8ce7099508ce08b845d00764e5c14880d103a21b948848c331506339c39a83710f461e6c2ac90ef078608ca275c4eb019517e61f3901089d7062c9028c6101de03c448994ab069213ac11d880b06564e248ac44eb8316318407a94ab01e2481414281170bf20ddc196917b091a15ec27589cb12860ba4373cd071ece0fac7ae45f983a230cc541873526e5146e20a8761080913263ad8a928197032c562436f804e29c210ec01f1242506456040cb843a032c11d836f2322007c366851b098212fca9f9517069204bca4e8ea7090213242fc838f21920eda2fcc4bf293a1a84260839306b617e424f84970a2201ec86d8e968bf3)))) (q (q (ReplayFast.packedGroup 6 0x5cc246886b044212d42a582770e720c641518c630e750886247818b1c5612fc0c588e102fe01e40b98281036e21ac01d80af01223e441ee848f241a12343668a0106320d0c6928221143d1d2e7718cf507ce3b7213bcb6f04ee50da39dc0af0122439a38dc18d0e3d1a1e361867c874712249cd428b93ce2d9449a42798e6e1cf43a185ee841f06340d6c48916ee4ca2041c091004901e603c83a50692020c39d81ad096a045c0c6854a80f3083c03c83a3074a3d4a107d4510912083a041d495210e31940418c11081a304a041c083041f062c03c87410e961cec3a38c1c810701e404190870eee2282041c73b00f21d0438d8083074e09e4107836f1626029c28489e4841f421c1d380830e7601e43a0871b04f21ddc27e84ff13d6029c1074279915213f44b0420f87460de45d040838e961cec31b808303b6079c1d2898f210632ac0d24083841e4cfc106801f007609e48c88c65178a05943d480af0f760244041420f841a09bc00f919118ca2f140b287a90f761f24041c20f003e076c04184091966304c379808f0d0e2fea041c1db1922323c60386f30106023c5fc828b27ad1f263e4936f0787062c143420f978a319403c8777081a32e41748c3080f301e41d28a59065e01e45a683c3189a2ec40ed8b531802083c4074a5980f203f21e1c0790e821cec1d3898f21061b0c1e185e080f3076c0f38a59265a296c52c86c3091e4cb42c681db03ce1d1c01d8241022a01e426091c32699296e010824094b34cb452c411580760454731802102352966a9381da8237038c070811b1bfa1e52526c48d24ad28fe5468a39809a1e52519ce63151a1304828804b0092073c5d344f181820c8a273c4e709e2294a50ecf47257116b699985ac9427032c1a64a0b8196092a4e9c01f20da0cf456181f313a506d63d381b494132f6c89549c9820a27220e2d1730389281e39b8317163d280643d808f062a396a43bd1d110ed27f600f941293d316345b44779807a1de2449c6270b331eb43e582c0841f16643ff87ab0ede1ea43d9858b041e009c1f5936527da224a4e5c23d01f901c62bf822d07d2011403849a38d2e325a4cbcca121522aba4c7c02100fd26362668c2e929308e407e421b92260124004821b02fe1c8237dc6fb20090e1e1c389c4928b1d7ca08492fa1922e6c34c426784ce307c5bf478d8b1a1b0c24384e529cd17be25b87df24a22ffa06dc5ef01b610c4458891b0a3a145438490db21f6494430b8c450fbd1b3e24793d08bdf033c1c88023192e24ba06dc0cf0722036c836875d029a036c836878d0dba0cbc36782c3086241b40538c6b21ce17bc60487de8f1b036c836875d065e1b3c5f682c30862029c86d8c6b21cd1b3e3358671115603141c884151a361d745f680cf2a861b3c2ba81f71be60922367c6dd23cd036e1c8841523860e94367851d26ae19dc9158673067a293476881fb1de22ff431f871d0e9e029c73a8545107641e40f9898f155202dc19f80da8d9f470c26080cf072210543ae86970d9e19c44a286e10dba2ff44a482010f19252634b8ed08f1b0e443c64945819e1d7434b86cf0cd619c45f683a5072210548e184b70bda2514ab8490f814e243a4a2cb8712921c9a3f5c7eb135110c64a28591091610c24a2c39126ae47e23edc9912aa5033e1c887db019e2514202c4150eba173c2ea8404928b0e44067892fa6ae248e8e184c0919f2a2ca52415181b60d4469340cf8d86033c0a8851d185505468e180cf014202a42c685d92a7e1f6c1c88923047e24bc2b288cf02a2064a497c1ab1479248e06791910b1a17642d285a11da2244683688b091df19ac7c348c1976e43a23edc0cf15ae1f02011c73700451f061c886118e3e063456244e58e1e1c243258e4e886302a484043c3874a4cb48f481a4819f1d7c5f683910786033c2eb8f030ba62cb428e83bf249e2bfa067c4310fda033a218c51d0c21033e27280cf0861139600f83c324820e442d2912f238a04ac2728b0d0e3d13961c884150b1a177c5fe84e5241d10c61c881a50fb6066499783912576455a1e1c7c1118214743f686130ebe0e4443684310786455a218c7c1118214743f6886d030e05ec05086130722105437086dd2a8a23bc0de84312046374a477c0cd16ad23966e683108427010c10980709183184c3af8bed0722105438f871d0b1a2ff47cc85a31e8210c23e0c18d0c230e4420a875f0e3a3acc781871f0b1a458c067930718ba06920a8c1b102a22c02067d3490722033c3ed823f069913960678391082a264430786111fc20d32067c391165a1d2c30a91470c22033c00f818702f60d2c3e081a4819f0e4420a89910c1e18447f091470a3a184c30a801f050e2cbc136818702f64a0c328932f0496090c06784e5120922e600f9163111f01fc0d2486f926e33e213bc277082d04e62c2813890272f2c16a480b8dc23aaa3f1c58f22c51f8663181e885074c1c38f427b9bba3f1c6e3840b1b8109dea5e8e3104f609dc14184071dcd11061a4844106991e961258a1e8e2f1c5c3ac86dd0db63e1a3cac24301f91d6676a87168e67105492447278b562e6a386c6c7256106d60da8b968d2b433497a929c8cc31e9476f4621982e43aa301c149233117c604391208ae3079c0ed81dd166514ce0c6811a8a1708f494244e182420cc4a8443f18172) (q (ReplayFast.packedGroup 6 0x2f9c14984c70a7119a62838b3505f219a47fc8fed1b86102c2498ff48cd3268424986691bad124e07984929343161c8158407207d1eee7d2882f134252f41708f5d081a3da2001c7bb0f66000a4f1c3e7190126ce043939f2366051a354c85f236509a603c826885b30bb416c82ef1aad0dce12b829f053607d439f86a906e50b3612b82cc931f53e42a5496b871a32d24a7cafd0bfa2be243bc25706da06c443b4871821a258a436c98f10e225aa03cc079129e21b42458bc5194e0bfc5c7494fa3f221b2484c37b129d21b603c886c911f007c44749018c9e44ea47cc7090e1e171244dc5a51c891a6e0ee8ccb0c2a1a6c6b4442b97aa10aa44ac4870e19115624f8454911b2a3c8944219808a166c10c933088ab11dc22a801b27a9222652b8a3a90cb3eec7ed42a79cce3322014c2a71ac200a46714145828a44aa428ceff1b6a38645f582f3271a35f2272c3370ba6139410e48318ca207842c686c30b9219ea411c343113644d2114c82304524c6465e4229904608344188d8b1aaa35b411491630d9a35ea411c58f1aaa208c6c548319aaa208e106822d01fa32f23cfd02908121e7c7fb481b815a2cbc058479fa9161e7c8148409081640048fc9087091637bc17f904a8f3f40a42058e8320521024a458e5e8f2f1c546b1478b8f1614a429084c117ae1d7403d8aea8f17121c6b1870f0e122f5c25b477d84364a6a186c74306190ac603c82b08e8301e45d544f189e24632301c4151411086e03c821a89df13bc301428180f20a0212fc74104bd1d1e0e88a188e8b01e43be41558ec20552132c4f904c91ace3b3909a8d3f1d0c50343ef868603f20aec15d07dd176e73a8d268a7b01447d544e98e822e2a267c02118bd11be5a5869e885f33fc12543a5874a11ba216cf8f0495058e1d281628853163435943fd841a176a1d6c03b19d50e9e1d38dec85cb3674172436b9e22092a0efc7110a79024e0ef809286af07344284339874e2942186c7471035035619c80d485332fd414c425f8cb20daa12ec377121106ee2c68b408293077c4d940c78c261d9c214842f20aa06ec0638653194a11dc2508b4e828f097456f81c5028e01844d2801f1536009c53390ab014e276c0e081491b2e1dc40b48797101220ac9108ad9122a0c3412f842d15ce0fd48dd430d8dca01cc061813b1e7212cc7c8425f90460a1a12ec061038a051c0138a670f86029c3b889a513b60704052801f15c62b9c6a585fd06ae2b1ca7993971b7507160a38061134a007c571802714ce2b843ad830d15ce029c4ed83ad0dbe09745638e710ee2071456d851110621bc4706425d804e018400f8a67075a051c8bc825f04ba53cc8558901061a2b9c05389db134a2b840e48ae30eb613fc8ca88390f1e0ff416482c70d0633dc48c81f915ca3e1c12243fd95624254270851115b50eb6030801f004e299c053877113b62b7c0a48ae115c61d6c44a430d80c2009c53380a7134a2b841d689da828f009c0308a67014e0ddc03089a5003e2b8c0138a6713b607041868ae7071a2b1c3b8814709d24a8c8788837221a2b841fe87150a2e143456d811715be133c6f48add0cca12cc57244e993b60c3457384e909fe2b82321c6731c4113a627183fd9e9a0182186c9db0a12018400f8ae30ea61bbc4d289db06ee17f43b8830d2a4a1c1456d9207096a0eb4570430d911a1e7c0b741558dbe278a030c4e90c860184aa78155061a2b820aac4e915ca25441ed86430a76072c3a289db07fa2b9c0aa8b3715611d1627f84e915ca24644d244e98c861e2c03041558dde45843a2837702aa13a47cd474587b61d1436b8ac7071613a40aa474595c225440e584fd251513a682f82c907b6003c43280a909390556377864300c2553c00786f109d20ddc7cd81550e8a2222274c95115c2072c3778ae5155a2b6c47c84e9057d23e60308643001e23e4444486580c2190c39b876727660cb45708643134a1d7c0308ae7121a276c0aa838b24be18e496185cd0ae90ff6067863884cb072490540b9817205241fb82650f2e2024415841d0e5a2192134c2cb04d10256201809507f9268638f8495082d14ce52a853313f5263e0e081c3126522861a4887faa6e0d32414c0cb0689208e216887f185d1dd604790be870f0e1c517468ba7ba092a31ecdb106910f6606089cc87ab1d744fc8af0854f00ac0178cc88283186c21483d911ee2a3209fc61b08520f541ec85a311ee419c450861b08520f541ec813f0b4618f209fc61b100206ac21483d50b4616bc1e388f720ce050445d82a7096a22bc5ca8249065a0d0c25191d910521e4ca2a813e854f0f1c19f868a8283186c21483d5097e186c21483d50b4616bc1e388f720ce22ec0a08249854e09220a0c8a9065a0d0c25188af1cea51540a0468b917622dc34588af097a4be454188230eea2582450c6790c7b3efc31e8767097d21ae1898986901f00cc2bf8027044e321490b89a08f93083407e4777806a53423b6c2db1ed51cee022876d26450f765468b790092012c76641db83ce076c180805100aa3b32151c5d7098109de2479431022e470c3cc4221816200ec057920d00f20a04a00817f0316123c24682210306396c500831d03490886247818b0076500403c8281044204bc72d81828443062c01d80af012201e414081b728022384244817f245e) (ReplayFast.packedGroup 6 0x205c3fa816c8927153c3678493079a1dac2cb884f07ce2e746418b7a892721ac614849319291b3e5c8803b0d9e063462b8c288d9f21ac6588c2d0b1a2e022a7cb61172200d49298c28800300043f3876b102a51e40b6400190d614b4297880f28f210e421b800101ce153c32083bd07ca0f9c3678b3f0aca2d9a367cb910d9e21aa407c8170fea203c0b6c7b907a621ac0b68c9b0d864f3c0108b75091e28ca0b6c3cd167e24245b383e502d92426435848f0b1a1b0c13b92b1168a2d5416d8b50901f205c3fa83d3079a21ac407890916ce2d242c686c328722d541798b449213203c40b87f507a621ac459cbe9279e326a324c46728f114c625284b6879721ac9838c6682db0f2c2988b6681db1924076816c914b4c1c435487f89421c3c58e480f87ca203c5b545318a6214bca38486b99522f1c17f8b9105d20bec61494ab18b1219e2048c8b0122361c07080e301fa03e434143d38a6214bc1e9480fa16a0f2a3dcc3e507950f36298852f008a0f9c1e64747804e08940f246318c4e203a12fc73d04be0c9a300c18702f61c8448745ff847654dc43545bd859e4da416845b78f3e410a2c1d1f91a4914ee39f9545100113d639a93e08997070c27a4419921224d20a1ca0d028616da203d54f0c750e1633188b28707013c7ad434f804a113c47a42b3896e1b7c58442378076242a0f1c01f0042032c2f041c1953e050e0f1834f13be045c8c1801f15f22bec3ab87eb13522b6c0e085b90cbe30ac26581431b5a2ad402e887e83830e0c4d481c1046e29ac00f8af915f61d5c3f58adb0b720acc2658af3156a11241c28a23069a03f44fc43858182281c6818dbd125e3a6c065438395f619f457e86631bd10d3e0f18237014e29aa11bcafb0fd6007c57c89a9004e08dc57b81c90b062b6a11bc237004e2bec00f8af9238619f457e86630bfe3d0a11bc027003e2be408b91830c0236320f1c74714d6078c4ef811723060e0c6db839b07261b8411b801f15f22bdc3ad86e113520d3c907946315690d3e00f8af90c0e247a11bc75d004e2d342598ae915b62bcc452834e83c71d1c5358027003e2be40e681e315ee470c56d8afd129e1d4c1c28b4d15d21824318911110ce2bd440881570a1e47e4259885315e60f247f4901d080e10620f1c74714d6007c57c875b004e26a456d947d10721ee429d8a230b7a01ac19d81e3046d14ee00f8af913521d6c29d80c116ae2d7c02e940496bf4fbca4c8af325662ad25abc9a906622ad495984b88e8f1d1c00f8af9014e277c08b918315ee1d6c4d48adb28c62ad425c92b3144603f40358cc88e8f2b6c05384b32212045c8c18f470e8e008496c4b5389662bca5a6c4b3143927d63af8b32939b07dc4e647c5801e091490a89f48a6735642998de905ce3daa299c2e90f890dfe53a898914e60dfc530407980f214ca414c0791051208e03c88228f1701e43c5483180f220c213cc07904f12d2e03c9440946701e45194a0b80f2282a509c07914250f7603c83dc968f01e47b8490f80f2243a165c079059517be03c85ee90a701e4429466180f219823c6c0790f191cce03c8732819701e4065447f80f211fa1cfc079073d0f8603c83e0836b01e40da423380f208ca402c07910092c9603c8b24962301e45884b4180f233ba1a5c0790695259603c8964967701e475b43ad80f20eb20bbc07902ed2cde03c8d0a885f01e4217499580f22652229c07908a508be03c822e966701e47c041df80f2077a593c0791d99024e03c8092837301e40dc421180f20842214c07908512c7e03c8db8837701e40dd4b1d80f2329207bc07901ed0d5e03c835693ab01e44ea4b1380f234e2476c07911d92c3603c8bf6906701e44194b0980f234b2580c07916752bfe03c8cfa80f701e403d46d580f21b524ebc07913ad2bc603c921a8abb01e42ae46c180f21b02575c0791775120603c848095af01e47d04ac380f22dca560c07917252ae603c8b468b9301e42e447df80f21f7a4ddc0791375242e03c890a955b01e4a5048b580f222d243dc07910f5194e03c86528c9701e432548a580f2229244ec0791139094603c8250955301e49394a9b80f22fba42ac07910a91e9e03c87a681f301e407c474d80f21d32390c0790e4118fe03c863e8a6f01e429b4a8f80f230fa29ac0790a69131e03c84c6896f01e425b41bd80f206f2545c0791ba1223e03c875f0dbe2152406c079003e003c85e863f1de10aae31c85d701fa18e4a1782ab0bae2a4c50742ab95162a3c00f800f0c7217443b1863b1996426ca1785d70b6632341558a2112fa019c40686c30d9a0f2451284b11446223c3f68d28911f175c1dc8f07111e196c44d4a8b951e18e4a1785d7028e2a2c50f4a9580ca2692155c2ab00d233f2547c01f0c72175c547895095271b341184a8f927203f4499806b0d9a0cec6894a8b9a5e269253cc1d10ed1171e03c82950b8d29a63328de894b70dec6db40dd838e037207dc0fb22c92736a2189cc94b3346c8d945c198421702483c079120d295e15880fc8b072f842dc85829403002c5004a518716286612b8286941301e489a4a07871a0dce06087a106e5280600d8b1c923b3e2448e49fb89622e1a4fcc06b19810526335867102920d12467c5b9119d27ae00682c71179139603c85cd003e003c3af863f09c914e603c817f26da))) (q (ReplayFast.packedGroup 6 0x554c03788af2386176c915832d02e2197c0078b2f050e091402e837f069222dc33f8be30cc2354c0f7817f117646d46178383a97a09ec17c841686ff1d744ea880b04d90626067839102e201bc06d8189050e02a463d8c2f228e1b7c5f686c1211a003c1a683491a064db44c3849d058e41741c18244858723c478e4229a4a21e8a0a4c3a70291062621890e682fb35fc6c184091b1905c63e0837f045201bc0c482c3031e05c40be8c6282e30624161818f02e236d2161c06f06fe0b0c6318171196d05f64c8802302f90b0e0b882290586062428e89228313456411480a300de0dfc0078c050e3e06246318b7087cb316c45e43b784862db4125437f876e30141db822907ca0dfc46890bc87cb0edc0b8822922b249b21bfc17101b608a403791c307ca41b47828027273e0dfc49843e582e20edc114806f001e0f363ae8716876f18440c781710c19062603d8cf32aa505f627287da82e3028c037817d0c220e441c7819102e2022c0c490c9076e0f349bf91f903a90f366f58496876f028c5b8421d832207a67978f1d081a3cca0b8c61102e2470c8108b0c82fb1d7c114806f001e05f46798ec326f505f63af87db26b218da0b8c6cd0eba0edc114834300de1aec0f4843102e208741f2851d0b7a0f340be808700f50f360f4875d076e08a41a1806f0d7605c410e83e50a3a16f41e643e58eba003c22b87c4843b08a41a1875d076e156c168818981461fda0bec0a3088905c60f48229068608741148991180a06240be927502e1087603781e9086208a43ae83b70686028c98689bb0fc107a611483430eba028c0f483910b26419423f86db0dba0e4410e899126ae1c7c86b83b7045201bc0078287015205ec3d188ab123a07dc0db8101166e16c20f4c6bb0eba0edc114806f001e065c0f485f1010e282429b86db0dba27320f4c2290686028c1f281e888af07dc40243e58eba0edc4dd935908fd0f3605181e8876f1b8442e4229814608a40138b70860f0a4c56b427183d20c4c65b42298f8201bc11489451a1e5042114c1e904e20e3c3e090c9045211747008cb70b7a0c4c50287ed1d7d08a6138838f21921f040378a6b140a0edc49b822901fa335a138d3570f8201bc8e1826728221f6c4f084c0849f118c6908f36821f07840f4802711ad028e0c5871a80df0c1c06080a3014e093c1388d3300de377c993908d0ab24a0c1c7917701e619a4562406f860e028c053824f04e234cc05f81b700de421489883cd21ce300c043810f0b9e0f4e2ea86b90a6d043e0e6801f23861304858851d245e043c36a8c98879b027400f955507fe17cc47495170a2a14d4710406f860e02fc12780a700de0f7c2d785570ac245dcaaa83231806439a191c0e1048901be18380e10146029c12782711a66470c037930723f2043c5058c0316e101be053801f1a4a26cc7988f271e3a33f4037822d1c3901be016857d008a034461d856b00dd0c1e183809d049e073419180e5014e09c434180f725060ac49e9823911950c1e0e6832301ca01cc127809d0146029c1388a8f02a60ac48e183072496147425c4307839a0c8c072809d014e093c138868301f241cc1ff807301462a3c0088191060e009c7998f2f08163caa183c30723663014043930721cd09c68e1856d082a1e848748191238209c447388eb25ce2372127c0a7039a030c19180e5049e0f4c0bc819100e6030c04e80a3039a1a0c54780f91f2204741e643d380e6030c04e80a3039a10541588153151e492c7c88515079b436c48a856126a50ec61d88e1d271627721e5cfb11c820ba47a5427d822e470c13e84ba856b009c49f801f19e2041c013836f09f629cc1968a710eb650742aa41b988f62d0a0d1c22118490456819902f26ce3762002c58d0c9615d2000c86b000200143bc8c66800b001400083cd10d616342d186c30bb246b46058c95080e1d7c88c4005881a328a000c00118f20f2c08a886b178e326c0028b910346324c23d849f08ae0b9c6144005822a326c1f58bc710d6240400293371926117c64a4115837204545b0886b056a0f3464986c708f6127c25e43cd800231e215ac00118f221ac0278bc7104e09dc11c8b9118162fa432493610ffd04566238b61000231e45e3804f022a0bcc5c8411581fa21ac247929b1b3a045404e82b0837321ac0dc83c518cd06e6435930716b1068e23387731109066e0e7918682db03d401d91871b3a05cc0bf91a71a6604b40de40ed8b1a4f12063c013001e475402b8015007605cc0bf81b8800b15f401683bd0fd21dbc3f887b10fce2054398852d0336068c394852f045a35bc85b8c0f087210dc002855318760ad42e14001914a00046338c93018e15646518409191610349aa8c94818f000464988a518ce031c5b080ed07ca0f3464d40ed818e2d840b6876b109e000464988a518ce0f3464d85970f924494352886b08f64d34651886b08f6193c20480ec879b21ac23d86c300424d340078ca30812219c64580cf0eed031e4358001192611ec4528c67078e14b429583e7079a326c361934d19461024645840d01223254384870f099a22d459180c707fd0f364528c67079a1dac42783e710d60004649847b0c9e165c606822d178d05b64528c6710d60f4c3dc88b281db322c2068091192a133443f8b4e80032294633800108be119c22e849301da) (q (ReplayFast.packedGroup 6 0x19e20b8c9c506f6286a076c1e101da155c2c686710cee0d2482e834d036a0c5c18a807300ea05c44e181d1286105c603a81e1018634cc42c82c7125e12f2076c1710ca21b8416a801b001a07845fe80ed03a206ac36381df004228f20efc0e3036905c607680e302e21d7439b80ed03a206a40da86510cfe11ec41884bf0b4631520dad05d1ea105c602688950e3903b6328804d02e2347458f83150dc206f41b380ed20f603f2076c04d01da22548a340ed82e234743288b1f0dc2314c00f81b5241e1d841a6867f048a03b49f941718ca2077c026801f03c202fc0f88cf7050e1b1c1a4905d069a05c4a8b832283e319440d8804d03e244ac16a800d003206dc57841f1836e19440ef81e104d215844ea834920ba0d3418b85c90645077e1ec80c118a505c600d82c704d9034e18b831f048102d686d88f6809b1c2c3888715009a05c498180b5112e034a05ac7110e2a05c4981801f009a1c2c32881e11512077c2f68d1b03fa190c36384b90b5607c495589fb0b8a02d431a41fd897e13047de8ab910b216ac6738f5083bf19c433b84c0809b194499c838d06b60e3c38a86951e361c44385837703c205c4981932b03be41b419786710d86296402641dfa6560ed40ef86430fbe1ac40438d7a83bf0ed44e88a5f128d05c600c8171071a02c20bdc343048105c6328801904e504b673d8fa905e6379a084ca6d14e22f7c53a41019dfa250c17c91848127007c0078cca80df0a244538d1a80330404049817100de00641c7817b223a04b407e848302120cf47824109801e19c433589951a36042446a8a0482f705c408081df003104b6007941103be427a00cc17102024474049806f001e00640439411128a427c4f08b330b1a122c45c401982e2040488e80fd012601bc00c833d1aa221ba00cc171012601bc007875d0ce619c433580190dc248c42f78d1b1dc1006608080fd02e2447436184830cd61d74037800f0ce2437c339809323862144565812d0e1217bc7398d1b003104b670f82ed1e110136121824b009a222a080c12d02f604040b88f3309160b0a069c4bf0d420622000c00101a50626388870b096d04b60b8817b0ce6024c0139437025a01bc92c865f23864e7c5388a73119e2622096c12d165905ee096817102f61d7c9868b332aa505ee491817b020204b4049817100de003c3ae86710cd6202c0c4870b0dba2ff44e68c6303fa0d0c4dd80da83fb003c36e88ef0ce22ff4121824b03fa2a320c4c171025a1f7a0bdc17b04ee05c20bdc171025a01bc101800f2536092c12085a5085253ea0b1c0272489040609681710e1e1c2425b851d012601bc4708101151a092c12286c110b504b609681630b3e05c42c6873f0e721d0c0bd8673101a22d20bdc171025a058c0bd858d077d05ee049808703d104b609681710126021c39c874302f5058e0b1812d82e208a42ad8591049e0624096818b040d04b61278189030a05e4037800f02e2186c30b8ef11ce6187c12e8b0d0e9203e458991c1025e04b479e8349164909760b8806f001e186c30b8ef1012610948e08bcb08b1093e049861f1dc248c40378812840f01bc00781710126186c30b8ef11ce6021c8e181890322093c103422980de003c0b880930c36185c7788e73010e470c2f6864f0ca206240c8818b04524d4412742298ca2021c103c7eb286231fa0c4c093010e451c0c680da82c701bc6378093010e1ce43a1817102c605ee28a84911612439a0b1c73f02e201bc8a38179030a058c30c8abd02f639520b1d147030a05e40378189048a058c482418980de451c0c3c179030a05ee3908a8c82c70914223887b02c505260a485951c350526019802f1afd040629a8b3281b7267c12e8d791aa9024e06d817101261c24387851d0a2a0624067839100de003c59780a9031a05ec0a48101030e155c2b085631e5a19e455e88fd107a1e44958869d09d9061e0808093072206340548287165e05c4384870f00de003c1038791164e061c91e8297073e20ba0c3c10100de062406786390cf104061c8828702e2024c384870f09c60cb40c480cf0cbe01bc8e18101030e081c09d9553096e22a445b86850d56354c99e420793aa3aa20c3c10107222cbc037800f0152024c0bd8187019e05241228721004a0a1c0b887090a3a155c2b0856304da4a0c16393fb2562180473986c08203033c0a48245012601bc8e1817107220a1c12d8709157a48f4597800f015205ec0c38721004a0634387851d0a2a081c0db8297096e0e7c08084a108a5081e0078721151e12ea0a4c0930722061c0bd80a9050e2cbc0b887090e1e14740c480cf00de003c47c81db0292096c1498295157a0c1c54784b703e60c320a4c2071b8a08cc217813a812710c4067839102e2024c143894902920d3482e83831caa4a0c7d982288293024c0b88391050e028433889d502920dfa1c1c949069a0d242ff83828127024c1c89147086205c491e829d05423d0429c938d0f75024e1c881890142033c8a39553065a05c403791c30cf222a44578287048a0dfc02e88b71aa6024c33b821f172a13dc5424093831201bc0678391228e554c8e185db115e19e4122805d065a05c432f80a1050e0dfc45b8d5303de22ec054800f06922f8c9158417074e19fc0d881ab1f7a48bc04944178ca219ac31e43a7831210c40678391228e) (ReplayFast.packedGroup 6 0xcb400b80fd2322069400f8fb3044109ce24d832e84db2aec51442698246513212ec7090e1e12da11bc1cd245e10548d342078246071c03383f083fb005c31c41c5a2a201641a7414991f24cca096c0170489045678282f31b0903fe065824081ab045c0e6823681a7460c13d40c789fa292a025c42d050d0126180804b0091020e0078e150262074c59d40779392258c08689828083037ca864029999e33146b78cba803b112c33d4017808200a4041801d002e034c6f382e71ed10106063820d00ee00a40b287a9102a020c00e8017008246442eb840d01aa07f422e847b206a3d9431d931d0ece381206ac5d70e72184c12e4029805239ea05ec40d1ced007600e8e7b003a00a60208e77081a01da00ec077003a1034069812c803b034c020801d1be20bcc7d7401d81a601046f18077041a031c2eb80bd2a9e020c2e6858b02ca1eb442b80d504d201048c881a50ba60ebc81a87a9102a00a435984bf09320074320867a81ab007c00786230dde1d7c00285e50c09034e041919104d2035413b81a48107020c063c027017b01048c881e8810701dc04180bd081a39ea05ec083008239da041c077041a031c0b2808323e202f420684090f5220543d98041232209a42e985d70b9a034c24b84c1097a1d9c3598499022a423407f8c43089a147c3a58baf00523b046a48219203103fe2529131002620ca069c08300ee083406391f1081a01048c882690bae07a42038d410ece0f9c25f849f2021031e05e91910082175c22e8d890452130205ec08300ee103402080770106102400f80bd04da40ca05ec041041a01dc0418409003e003c67985d7017a29148f840bd84d2010403b801f017a071401d8fcb0d6609cc69d83e7201d020e0208083207d02f62e6801f038a031c3599130810702f410680770082464413485cd003e003c823846b23e2379c06980f301d22684063803b0105034e00f82fb05d23f2c7ac40bd817a411c1758f68817b46442eb80bd09821acc3b3825c817b040c03b80412322083422e849723e202f42e985cd0082464424b946b0c1e196c07f82690bae007c0078767095e116c37184b701a60e2205ed19104d2175c25f849f01d101de03b91911ff101de10685cd05460b0c0a48207005e175c03b954f017a07f4183823b0ba6175c00f800f13ae1d9c23789ff26550c1e00f800f0c461bbc77885e50271005e0208017009a0cda0fec5d703f90b0e8c88e59040e46447454149a322396205ed1911cb2081c020919105e622c203bc2072322386c03b8149017a0b0a0a4d191040e040c0a48f231c360a8c020820d003e188c3778019066e04e432b85e91d8d01de0818076817b040c00b80bc8547081c02091910ba6175c13780270e26386c79182a328720b0e1798f0085473c8472e8ed8840f464400f82a3040e09bc01387131afe00eca0042a38082464400f8d5d1cc2395c136c1c500763f2c3598272840f01048c88269003e081c359826d01aa069413b82a320163f2c17d8fc08547007c01d8fcb2206083400f862304e63edc46d802b03ca1eb442b82a30bce0bec7f842a38272160437d4273a11a0a1ca68426da322081c3b385d7080e35fa103d1911b8607168c882690bae007c00780d5034a13041108fcb165e081c8ea4041a32201040e28e58849f00ac86941c58082464413684871ff646441368489008203ae17f8dc28083173402094b90bae0a8c20387670ebe553c01392bb04da121c244845d041a007c13981650f5220541618409049e0c1c22e902d1bd2071407584c30a2610e418082c6860f191417d82ff1bae36dc0e2819109860c0421b82c789324c7a127c477049e4092161cde705fe411a139c5cd008252e42eb82a3080e1d9c3af954f257609b400f8e7b081239bc23b824f838a144c180827322610716048852507fe108c5934041a32209a40208e650546175c20387672a9e32341368477097e178c66991e1035e06a40db81c5049e2c920e2d1910052425a020c2a30bae101c3b3954f2322323413481c5058606940208cd28587175c15184070ece0714013919104da121c23b85d3041a50e40f98c4f0b950a8e136848709122dc2139c51329ee537c0e984d3037909b615185d70ece4644359825c84d3323411e823f0ba6175c00f920d006a2a34267804b009e09a42bb8cd3122109a600f85d3241a32342eb85cd0ece1acc203934921ce1d9c4194037806e4a6c5a3811280930124586425d880e1c92127c4bf01132e6c1a440298ba6175c2e6820d0c4608f4a1c80d519ce101c3b384c1097e00a40448c550e4e04b40d781a90b0a227414482ba8113130423b808921f6066e4d0858881ab420c2eb823d003e03540cd822109821acc6738ec504531d9c203419b8bae08a40c58fb30142066c1434229803e1eda0fcc03b03f204bc854887b18b503562eb86f10452175c2e99439003e093c06a8b2f050e066c7d991d4833700ec00f800f098212f43598ba50a7a47540e7874081ab00ec08181e7003e262c4a08a7d0442071c06a84c1097a298c35981f9025e42a43938c5b033621ea127c18b2106175c2e99439049e02441d18b6e849f007c49e42298bae174ca1c801f04de08a46a883b5011e211a114c5d70de1081e1a484c1075a11f20c3d20d030e17aa0fec9f50cf907c6338866b1a36483a0efd4111432))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc4a3a83650b26495c370801901fa008465680750f2a056c91a85690f4e0a240e083d513a6021c4f741fb8eea03f403a825300321d8428d80210f2a23641c581fb0ca219bc35883ae84a70f0483f859104a50e2e46c80fd00e601d430180190ec2146c1c583af06561ac21d7cdb705b236a21c5c1d101c22c7a0fdc07300ea180c3b0851b0042312c4c8844503f626ea18ed51105610bf634180e101ed060633e83368263385c4214127a30636a202ac127047a005c02a908f036e06a40d785a503020c7407b82d31a3a0b3c59281310ab6196417e8cd10bb212c408b860c85fb01540d481b7030203dc18e8131211e16940d481b701ee0b4c32c855b1a3a0e7c48384b1010e273c65b4181a11e082429980ef030108262d2834e83030bf42994127824e423c71f41278716169402a8209063a049c84781dd01fa06041d78da918fe0b9c18b8d05044a385403b43af822e006434341818b4a0e2c02a8209063a423c0c085328717169402a8209063a423c1d7838b0a650ebe02a91c5036e16348b182bf8b1a0afa1c5c1810b4a0154104831d024e423c24782fda95e3d3a15fc5c70cda01bc14f41818b4a01541048127139d05d60ba818103790a060198f18806300c40179476837f000c3d44193a0da0d2487d8b6e82bf15842ac839e82af241c42a839e818f1b3400b834c807f03cc01f408989fa0afa041c08322ee157c92b8479007a00e40ab80890ab646440ad80c70105056e07e80e301c201cc5cb80f717361a0c67b887b05fa0c743ca4157810602248bb855f01fa038c070809d0d0603dc063c03d149a345c3fb40898106293401e8d17278601245624083810600f468b90870c19020e0418089076a00f468b8a128113522c0448083007a345c06386df1c42284a063c0c7011200f468b80830196464401c83b90522053c23c907d02ae06fc5da8f2509b22f020abce0718d1053e26e84db0e7e0244a678b82818f022401e8d170106032c8c880a7013a055c18b884b1696339466e8f2f08f2057a044c03d1a2e020c0658089076a0d32057c09d17c62c32044c03d1a2e020c065919101120064275882918ea31a45b188408113020c01e8d170196007c0578089014e0c5c0ad8f328113020c01e8d17019645dc8c88557011214942758c68815f464466e4089818e053c75f81cd09e1020e8fc848d007a020c05780ad23220ebc1228d1722ee156c562838b27521fda041c08923220ebc1228193007a345c009801b077e06a41f8808312ca0ffc140826687ff004c04393cb1a6a082a041c03d01050fc68c883af0112022c1df81a9003609140c9803d1a2e0c4c0e9803f161a1112044c03923f211e42588088832700f41da8e6d03250efe43d844722950ed625a91f8832700f468b919103263f2c0da87f68763087c45b8b9514d1064e1c881cf001e00f401c90871e82064c2208ec8875f47e446491770ab647e423c948b210e003c01e8d17232200e41d783b10cae52d45bb80ad01620c04046901b0c720ddc007842b19ba0ed49768a1f05aa519a1dac0c7146235047c9903c876345dc2ad8559003218e466e83b118d2031e27380c7149d0ec697a8d930122100495c867907610ebe843803d1a2e2b1217ed2c51cd22bc213fd2530305057eab78a530a06290a01cc039075e39ea01cc27f24ea495c90a804f2632157c98383bf0ab2155c1ef84a7095e12c406180fd009e00e455683571e1a057c83388f7180a04ec4bb427fa3f24c1c1f88e7d090a0fc473b8479090a0fc48bb8557297215641da848d260e1bd41ff94ad21b643a417e8b0d296a387414886e514164d1c08e827e87ff0fc42058e6e85fb358417e8e4a87e345dc2ab94b9090a123423c930718d20ffc8bb855b158a2f4475383f1081640b21f8d1770ab2155c1f843ffa2ee31a42ad85590aae0bfc5628bd11d4e102c6eb83f1a95a436c586857a87b30c4c4908aae877f4c642ab9352876b163c2d19085073e0024258931e875f4c1c82391f9091a0bfc6f343a7967a0d321d1c2f50ed90e7e2ef80170bb10e4601e881a871f500474243899fae1bd47e943838dd2241a1bfcca104810d7e1af86ec86d3089c2bf85c084d70da413543678b460d3a1adca010d1d0d3e4f4801723590cde3338de8862f009c502831701fa2a4c19b434b804e29ca19bc0fd268d0c7e0138a76862f0d3407e802704462812186caab16550c1e35b81890cd619c468d42eb85d6098474f42eb99b64f0465d42c3821604344b642a3808218e2102d03f0dee4102020c01700820cf204bd57d145d010600b80fd065a46440d285a5003e003c02086b9040a01042e8832d002e03f48c881a5061a0b0c34d4041860e0c34020832d002e03f48c881a50b4a1854307834b012e05e414340418ba20a8c00b80fd065a46440d285a5003e003c0d481cf05d60c1ca89830d0c2a183c9198e95199651ac00480130ca20b240208bd307a10c363b192bb112d0c1e00b832e85d7005c07e832d232206942d2801f001e1ae41758205840a35a47239445120e1c0495242eb865a06a48c895130587005c07e832d034a0b0c6508b31293e009c76242c38ec6005c16187a70592184c74a892e858717443b185a5002e007c0078ccb1c6e225c37185f51e3e27ea151c2a3002e0cf2151c2a3065a005c19782031d021a5c01d83e48547) (q (ReplayFast.packedGroup 6 0xc345bc80e3066208e403980e1006a2ea45ae8075025e21ec092407581fa2de42d98083061a038c1988ba9006a01d447b8355094e2bc21aacda701c6027c15882fd26561fda03ac0fd16f201cc2d98083061a038c198823901c255dc01a925b0b4e01d404f83551b56045409d89a10d8e45ec5e8435581c60cc401a80e300e6038404f8dab1752129c9958ac319c10cc603990b904862ea467388f720ce1c1c2fd430d96f203f418681151f5208e40a39419015606ec1428fd6861b038404180fd061a01cc7ce8fed022a08e431881472aee12b2186c0e301fa01cc070801f01060454013862714f6102449589b913e233dc26381051b850b0e17982ed1b6d0ad675880471fc909f60e389b0848f091c1d18dfb1c4909d618c8293037909ae0db91f684a70a8418c81bc84a30d34366855084231a5c2ea853681db08ec06586c502b60d245c680ed25d503160628c628413005c03f41c1874638220ddc37706e639c2084c6971101035672a8146818b03540558317018a49646788343042204841b7832d004e29cc3ad91fd273d03560558027127d0316055836f065a009c10480c5063e00644e8939f19e20414979893e818b1a94377876901560cb406a80ab062e021c1a48e9103e6112435080c5053a12dc2fa826a81ab1a941b780270cc624fc0e5810881570f6c06a9109015603540438775236503560558317010e534c0fb91b30f42004406a823b019639544ea8fe081ab02ac18b808729a607dc3d080d507a60c5c04383b32366534c0fb80ab002203540ad801f2a7e009ca3494170b1e12fc87f80270032021c252946915a626fc71d8daf00f610341e540d5802206ea055c0ab19e2021c12894d303ce0f6c00f802714e6327c53a40ab99e202ac25a80ab062e021ca6981f723661e8406a81c11622032a0e0c0d5062e021c8d987a104961b241c186b9182906ee125831681ab094400f802714e2017409092bf066247ea055c0c101aa0f6c14481c10156094418b808729a607d406087a103760d5c25c41bb804e03444e88107056a0cc46d440aba3f20a240e083bb062e021ca6981f7236602ac0dd802729663a32055c28903820eec3b281d1010e03042598a8b015509460438317076608460138a6084131d5c53941fb8dae0b141be835483b325ec8f18980839312bc293419d8bfa1d4c33181c9118e18b4395819c8393198c397872d10e616d20ced10f0dfd064e18b811482c7009c08a415b8b1a0e7a099cdb7117e0bcc16e8e28823f092c00b86c30b1a505a08ac115023e3cd4245813282a7188436687e2823f197c08a8e1d02a6047c6c2848903d1054e32f8115091a277208ac1151c3a277470e81151e6a47341748efa823718841048cdc822b046c6c2849504ee045436182771e0a15943288152822b045478e411b823616340ad411b8206058c78e811b0229058e2c8815b820638745e682e71e0a1c3477d411b83d22ee440341158772045408d818d03d1046e0ad83b9022a07a4244811b0359056e11583b9239e1e920a9c27d0cf904ce24381e8823f3cd417f8e1c822b045470e40d98c5e441406c410f858626da057c117024d00460c9801080eb09440594011802204cc0878989039203f40108cad00ea017400f8a730eb6468441c88370f1e43c40a9801913a213fc638810528c60d64530811f015e268ca8982ed0ce6315c9fe8bcc82a7072400f8a73234220dc426875b14ce01cc03a805d14ee444c2fe892513a23ea40a98ea10e0a20843818a6f05ee29ac3688513290623d20a9c2ed1cf5043e0878a7082670044a1b8e8d14ce29d401085b91f4d02be0ce813317c9004608780af131229c400f8153015e132419688d701fa0d24039807500ba48b408289d101c20042057c153069203f403a815b004e03f403a81631da603840578f1282a7054c0c9c193004e007c00c81d91e65064e07e807502b74b6c46a415387de0cb40878a7100ba007c53089890b3a29ca087c0fd00ea043c0ad815307de0744259819282b7056c087815303a203f403a834915022bc20c9c0b322962bc20adc10f06560e6c45684af01fa01cc0108075003e02cc5be8083011e38bc8798210821f054c0e880fd00e601d400c80e1021e146425a854b06921cd45018010821f056c00c81530f32038406a81d101fa01cc2a5810f0d96094a0adc01902a61e6407080d5013a074407e949b082a0bf4222415381fa0084656830d03f6056c0e8807300ea03848d38357002203e4041815306c6526c636854b185e1d947c8819282a70c3404180fd00ea03840108cad00e600440e881fb011e0bf41ab874502a6056c00f924b242209d44468519051220b474d81c106ca3cfc6868e232a8255921b2c021003e37e4ab28ad0861b07ec07e807525b507ee0ad80fd004232b40e8807301c207ec1868519234e152c11b80f709e90c36070815b03a2008407e8075003e22b41cd80b3011a51d4108808315fe43ca108c9b3061907ee070815b01fa0084656807301aa08443b28253073607ea129c0e106ae12f2108d25701c203540ad80fd004232b40e8807300ea007c981949b10c207ec28791a706ae03dc1b68379042243cc4d98b2a83f7007c4568db71bf227da0adc0fd004232b40e8807300ea00643b0851b03f60e4c5ed8775119a01340aa8b1b0a2e495c55990bf01c2) (ReplayFast.packedGroup 6 0x3acc29a43899fc2056a02dc05b03490e0e1c692248703436c2834359937606720dfc1cb28fa06fc1ac437f9f0a12a20c0c6ef03010df625884b317e105363ae84050299001600286bd02b50de601b8146830f53b41bf408f8042023c2c680fd047e1df4306408f9396045401a8021071e023c0c38286811f00d408a8021071e4d2404782850bd60de40af877d073e237c2d183dd1182066a1bcc0fd0042023c01a8115071e4d2411f810906f222c40cd835b18d50de601083dc86e71a5c25e43698cce1b5c1be928e86c70ddc210811506c655b431c83690dca029c55f8285236604f426f8a29055a28ac886883721e21fca1b4c1150c7219e4142914c86c755b466e42a98d2219720f7c009002607fc440407580ea0aa469240379c4601d4692877d06c6012487981ef006e1b1c5c4436380ea2a3469241ef9472349203acd250022029c03a9398806f34949cc803703de0dcc05541ef9a4a252401b92b91cc600d41b18f28806f18e469280fd06d2318c731800f02760cb402e88b7115e0d2401b938506f225843cc87511f7a22ec01a81ef079e3d6c1e481c712a50de66929399003201d201bcd251cc64e6432f86650cc60bec10f896121e60e3401b87f70d3e432403d849686d334949cc8373252e0da4134879f003246aa1b9c32d06db029c0174369804e29cc18f8fc30b720d962fe904286c70f741a5d08d033509fe04e91d484e70f1408f40379cc600da134c627069508de14d8da3053907a62418927233907864e4887082eb05d448941bf834244b20dece09038238f20cec533037e0bd40f0413d827a006404bc0970a0628ba04bca23145e13f45148a2f012e12d40ce84af145a25f45128939038e1d4433181ef00ce287a0cec4b50679025e517809709fa28a204bc01f033a025c0de81e90a0616ea0f4c01f1111025e04b8a2d037b04f40e684e32345025e0ce80970a06288a04bc19d1492025c51d86a5003e0eec2f091f91bb50676517813d096a007c2df84b5037a007c5158a2d067a06720dec0a7132504f64e2813d0a1228ba09ec1bd1452138c7a689c50a0a288c4be84e3138a1414279813d096a287c2578a251272019c515886d145a16fc3ab833d214504f65138a231272287c257897d144a0e0409e8a20837b13fc4e241a989de1cac13441a38d860d3c5c685a10b3e06220b6c2730679037e6288c2e81470e247ec409d813a037c25e80a302fe0634365854a8147027406f84b8813b028c04e80df034612fa051c48f014605fc0c5818d245e10540b9809d044202843a683ad1f66123401d84b5119209fc096892903d2018603088b712c2198c461409d891e062c20a818d02e6029c11b809d14ae1204095882881bf062c20a80df04ee05b42588221013a295c509416d84ee062c20a817302fe00ec9298363035205b404e8a57037a032c06091c710510d8e61280df8076489c06f803b095e062c1b140df8142062c20a80df09620eb48b8834881bf029c3be817f02e6062c20a9023037a028401d925309821b3406f83652a163a921b2c343048a0dac1498aae86c7494c13b818284ff05cc0bf84c7037a385409583488347068c0c686cd0d4a020c3be82770316003c01d826f0142028c1b183ad04fd0d8e3e88d251e1e1be457343578cf204521aac67320c90ad615a9076866300246b5431d87d233b2158c7a114b106a60d482b0824b049407e4049864a0122127c02b0e8d00ce019824e861b006c4f542fd803e29e217bcb6309050b7e1d5873a817313cc05c41b3865a06ca16ec75d0eb10ac60db873283c30b7c17b8d56837f37a47b582dd0a6504f636f861324f242f41fd800f1de2223c31c412989fa38d207bc839106e1e3c8788a87027902ce0548fb302fe242a04cc39500320e4a03acb7900e703f4017832d004232b4039831d00e901ce1968021195a038c03980e101ee33dc0084075983600ba023c0350122361c059802101c201cc0718125195a090c01282b1008e30bc84682b5153604a450e4047932e011c42f829e808f011c2b085691f3e1f3c04c4047804a100478694cf17922412017c0fd006a011c0488d870166038403980e300ea08e43478125056a0a1c0df8ac1005d06fe04880b301f233dc2b3856d0abe100c200935520fe1bf426b84d5037a12aca6781e902761b1c7108396824b038c0f082fc805f045401a8047012202cc6c380fd04de01d411c868f056a0084068820d005e3bb47758d750b0a189c2cc94e2805f011c6c3802101fa00d404880b300ea08e434782b5005e04941738de4824b011c6c3802101fa00d404880b304de01d411c868f056a00bc106857f024a0594a7191691b8504960238d8701fa01d411c87a9024a379c0018d70824b1ea440a87b3008e361c07e809100ea08e434780d1041a224c75e8d11207207b480a8b85024900be6cc8f671d3a3da4767802f037e1f9215ac285130d049698e843d0932130c8df935280eb038c0108091195a0bf41588c18808f2de402380210b6d011e2d9857f01060c345bc80fd01c60cc403a80471c46009c070820d024a1ea4a718ac125b104962d98e23004e038c198823900e6038494b8eb51ca6189c00187b50e8a4b64017932506d1011e711802701fa08e407180e1041a00d41818523252e4b6472994e30f521ecc15a8047095901d607e85b30106))) (q (ReplayFast.packedGroup 6 0x2fc7f28211047a0a1476d82191d6208ec1178f8a847b396405f8fb901360bec7fd41ed920e057a05fc08106f20452040c0bf1cb20a24022821101023e2c0f68a3f006a398c11e8f29050a0bb47dc41ed9f163964117824a810308347f281151ff216140408d29049e1ea43d587b30ede07b418e8eb104763fda040cfe5022a24b44a48ff7006e52cc0408eb0817f396407e8d29022a02fc7c58fe51ff2161412787ab0ede0c747fb822f813609920a7c9391d46287a05fc0fd1a523fe47f281151cb2161412787ab0ede0c7447d8ff680f31da425b4045817e038c05f81cd034e084411780a5041a396400f80d1022a009c694809f008a032c7fc809b0b0a3fdc12294b3049e3d143d68fe50f962c8415e828926b635dc13b8dc3179211ec4fb40458422027c1178d29017e07440e680a51cb20454125824104e61ea440a8045030e2c8404d80e7093201647fd93211fe6191421d843f08d211842618dc327463fd2022c2551cb208bc108824b022a34a47c582730f5e1dec12080bf03a207340d380a5041a03447f292b9122a01140a3806d00f2026c83e805b1d96053a12ace59045e084412581151a523e2c7fc858504e61ebc3bd8241013e02fc0e881cd034e029410680d119ce3f94022806d218e01e404d907d00b63b2c5c1819a817f0844117825510960a4404f8aa905a63e2c05f824a85a709544258291155234a41178e5901a2045401380cb01363fdc1228f4519ce3f9212ace5905a6084205fc115045e34a472c82730f5e1dec07280bf0422029410680d104aa3f94022809b00da3fec03c82e918b63d72169c0a700e508be08a8e5901fa34a4112801f145652cc1178f8b1cb203f400f884b0bc20cbc24d89270b1a0992117c01f022a396407e8d29044a28ac4fe94b28423084411742cba9563d72108c115062e009c00b8a731ff217f41088019063d08461658211022a0c5c11e823b1f1633c486a8078859704540138ff5059600644e880b109fe3d341b742cb822a3fe40138317002e29cc2fe831e84e7093c138c5851ff1099617a8ffa83eb07d48984211822a0c5c1068087004e3ac41178e5904ca0a2494282a1035606dc0648211013608fc8818d29008600ac199859b22623f92108ce591f160bcc6e1803b042209a616d8f5c84cb045418b822f002e318c07fc021013603fa117cff9022a3fdc31c8268831346bc949919281ef042c22e867918c608bc4b08019051621b413288b702760cfc1d88da906920624130838301ed062600c886d0516042c1bd8db703121a8445d81230f3a000440c40f7915213ec07b888684cb08bc4b08019051619e413286c704e63bcc0a34265845e258400c828b0a0a042c33c800f1aca37a460283cd0e3e0ba44118d9a845f1174377810b0cce37a40c0850304e222a42ed8265257e0da440e843304c20ee435a86bf25ea08bc13d427188ba1bbc08586671bd24ccc0c0800f218a09c4145814721263bca138c45d039e263a132c4f90cce53c41324261953234ac567425f82160cda123c257108908460798c5b05963ca20eacb7705a5068e65b94ab048d05d642f8e8882b739cc29b40318062357204dc09b02b61b0c00f85e1004203b642580ec82b7026c00f86c3069e167c2b3815f0ac61e341b38e87171a4c1c7a684bf1f7a244204dc1a3013504ae047824081bf2584284828a813704ac1a7859f0ace1b0c0af85630f1a1694983858d033602c40679285050e037c04d847b256104ae1a786c300322e3208ec0190a41010602088b0819f43a40cd40b5a0d2351203ccd29026e370a02ac5a5073e0146011823b00a217441a64051a5c6008e011858f0ab202d4067805500a202d41cc405580b6051a028c0b500aa008c03c855b0b4a4e2c08e9159064e082c0288174823b4e2401140cf850a45345f940b580b62cc42ea86f0804701e4011823b0ab20a1c3d181f30baa033c02d8e71189e3dea011c07900b6033c01189910b1e15641d386df1ce20e02011c55900f20a1c3d180b50046016c2c7811d14ca43a4197891a823b0c9c5988054816b01e43de855b17b101e6661805b028e045202dd19100b604ac11d815b00f207cc719825b1a46156c719828515a501e60ad805919ce3284095823b0b4a016c0ee80cf26b642a412f838d219202d410885d5079a484c25884270c2e2c1c2a48271043e01e41308da4816b0e3485490c90d42016ca9f815f1d4e4e2c08a813b00f6075408e8497016a087a12fc23b19424d6c8548059029a0a1c0af87a3098a00ec178415b825608f473288c302b60bec705415b871a04ac11d823d1186016c73281dd019e097ca9f815a84bf0f3417a82ff22f636a2095c05b011e016c2f0875d019e04ac6509071252a542c02c8e9516020df42598543025e074ca09825e86fb1c7c2f0875d019e0df2095c05b0bc21d742ee85a503ba504c35c838b001200541c489911d5204ac7ad86e111da226a1c4c05b28260d1c1c4438b80b60d1ca0991c502560e261c6815b9186399447182f505fe4e2c6d4412b80b6504c06789911c162c14118817080b7016c00b85a502b6064c9208389033244bc8e2812b002a106c16a88fb0a810e2600b805b0b4a056c92091c5003e003c2e881db1a01056e00f800f0712056c307838a8327005c0c9405b802e007c00c9191018e016a1c5c01f001e) (q (ReplayFast.packedGroup 6 0x3040118187132e129403c4025800a39ec012809b022a00ac0a3919100060014725809f017a0a1c59a825710be55144418f9b120e0152015c0252322000c002809f014e008402e801f1cca168c88582871cf62cd40e880bd185e05d4aa2878b120e144425f82fd0a6100960028e4b022a029c010805d19ba00940418942804b051c0dd8a1e800b0084015809f014e0294010805d01a209bc0028285022a009402380030b16278c016808101822c849ad8ca1028e0fac02d9043081a038202dc6a101da0c3404d805b072d0386505836b22360e82060c0ff04890206010805d000a0a14012804700060344137858b13c600b408a809f014e405420684ad0316551404094cf080215640608547028e055c01b40c18f2e07b45054081832a1b943cb80cb202e0bd47cb402d9c6646cc8a69015032a12b2012c97d000a0094053801f0bc204548c88003005a0eec0a184b5157e0084068826f0b16278c09e8a2b050a0ddc040813701c203047199419057e062c6e7805b1d95038615691ef061205ba040c01f004a178400281152322000c01683bb028612d41a3813d14560a141bb80a7010247bc156810516510206010805d1c660ac40cb90fe805b09bc0129191000605943d787ef0b16007c515802100ba0454053897f138e00b459881472316442451b4025803e28ac0108005022a029c13780830006401c0b287af0fde00944bf89c7005a1174083807b822e52c2012c003027a007c5158115050a008402e809f07d600dc1d085b7208638cc1b188e90bfa4a5413193e7094a01ec50a4005813e008400f80d104de00940028a2b1bf204f47e991910bc2177400183810a0e162c4f184d11f8a05d44834005804a105404f80a50042017400f80d104de011c08a80030b1605944f187a90f5a3f1440a87cb010203b407f85a3030e0a1c2838b21093217dc201817501ce0014261844f1fb23d5c7e840819bf20b02012c02100ba045401280e10102008402e80470006282c125824528620174372910919ce4b540a340e1804201740128047000609bc22e91f107d603848218a0b081a121c81e40e18042009402e808181da01ce04d8e2a808f4c1c8c88a0a804b045404180a7070e007c50f80030776050c143832b027a029c00f817104ae1b8415684df23de0d5448c8a2c804306fc1dc811b006a038c07e80e1064a029c04f80730042077411c802501f2011a010c3b90f9201cc04f8125022a03f401080d10d1e0ad4121832d06da39e47018d671c2239ec04082bc80e7029c0398b3480f314a41af84b100f1046e0f5811b016a07ac00f811503ea347c5dc81d9023e28aa0fac115016a43840f5801f06ee0a1c4c68d3f01364cdc6fb8cc908ce121c57c41eb9a8e338c0f582ff199252ac70941eb9a8e0bec68f41d9813637da0dfc0830005062e0688e7713c640420bbc3970f3636da0a9c105138904e61978743262e16a40d940f581ea10244de402d805a0ef207ac60b07e62a72075c22b143d019e03381be817f15e4845813880db1be41024057a10e000a021c019022d00ae11281148027083400187c919ba054c1184003805608440098e3304b23d1c001836700860f5c72c8ffb148e03ac022c03b18b5010e009802b042238cc12b82590086000c2d1943f07be0d1ca09801506620b5c7c582691cb1010e01582890026000c2d18211022a083400b806d1a5201147c5809b047639647fd91031d624a1412780430f521ecc40a81eb060602fc24c83df1c66014c00a805704ae1b3424f953f1fe60b5c7ae931d08ba11a42308dc302ee3fd205fc02b000601147c5823b00264a14a7e40458026000c1968187005608440c5914d04b2096c833861f0026000c0368d29022a0cb405f8e5904e2093c3d488150b4601140078499000a3fec0ec8b2101ce07d407980f51eba3fcc323843f0986550a0fac02b0422062c8a68013000639642d18045001e187c12d80051df1076600980030b460114007802b0316187c108914d04b600147fd8e59007603aa0c5c013000600ac19681f5017f004c001802b048201b6285942a805700ac72c822f000500ae72c80030b66004c1e38045022a3e2c04d91030056083400b823f047634a4758824f0f521ecc3668147115e22dc03383ed10321ff443c86a70d5e1a24956402b9f1600ac72c81150006026c88180132ada34a412787ad0f964a5473f9413028e188c03382c08057396408a80030136440c009956d1a52093c3d7877b252a3ac40218e7f0b660f1c013821300da0fb4a0986cd0ff21ff451688091076266c0ec86b31309000e31c8013008a52dc72c80031fee0454a5980bf041a3fe42bc82891a5200ac15d40bf80260454ab68cdf1455000e72c80031f7202fc1768f8a817f000c7dc8e59017e0be46e140bf8422000c597804504fd000e72c8ff90432004c05f832d000635dc7ae8a4705ce09dc6e1400384220a1476d8e591fee15e41068115004e3ac412280030f52538c017818b1b8502fe72c8f8b05e60b6c1658dc28103000c3e34013822a02fc0098ff70c7252cc51582271cb1004e08a8045010202fc33c80130d9a02fc1a64013817e03f40d280bf0102471400980091f16011415180ac843301141ab40bf8102045405f801706f102fe040811506f2023c1068ff91cb2161408a80271a5200ac0f287a90f66) (ReplayFast.packedGroup 6 0x18e406380470c720144020801f05462ada00fc1fd003e0c045bb80fd034a4714860942f2412066483540418c72007c02d800300ae083c2c380910081015e00f8057041e40fa020c03b003e02b404e804080b7420c31c405783fa04f4009840d1cf607f409e8013081a138c031405180ae011c0fe8623050a04540df805b0b16018c2068ee900a202d4469824f0f5a1f2c00083e7202238cc94a893b1d71018e08a81fd207e04f411280fd1a89016e0df8057017a39ea02bc63900ae46440014057808e323408a819100ae014402d863904de007c1dc858b00ca089412787a9102a01b46f384090136375c6f480630602130c2668de1082219148f88437058e0a9a036c01f035901961dc805100b6007c66487d521c5015e02d8d6100ae007c3ea920280b718e404d80c700b5018e87d90db0d6618fc292405b8206183202ac06d0145014600f82090c71011e0c98638808b4a6c002c005022900b60008114805704cc16c8da905f20b8c7134007806e0002002c00700560014008831701da026c0de860d295638aa015c011000200ac002802d062e091467380c3010e20049ed8655004e007c5398df729660fac1258317048a0a440658d7704ee2334182402d802200146788027003e29cc18b800100ea49fc6fb8057296204dca6b9307019500ae00882911096009c00f800514e60c5c00081cd00322d2c072831f064617f467391428023001400840018002051c003c0050155000600081fd028e094400081fd000e05840a3800103fa0c5c00390cf013603f40d29083050a0bc2003c001028e07f418b802b005a001c573402d800207f401589c100fe00b404d8951143e2b944d280650cc63462016c00103fa03aa015c001285e051a003c6152aa6458c04d8050800300b40008ab100562b943468ae30eae0c6c4a8939f056e051c4d281c7024201143148adb000e000401589a5189e4e7c0a3801900f201544ed4007920623fc4a88ae7061e2b1c9338ad90c12001c2578adc808b2314570402d95c600ac572875700022ac44a8939f056e051c02d8ae7240e0c3c563926714a2276c6a584cb15be091c86690030ad20752015c001156223fc4a882b7028e2b8c01581e7005a2b1c022832d04762694162805b06162b9c7cd87d70fa61d4c36b878710221f741a981fb049a02140cf814b229a2b6430491af1882035c42483f500c60b7c2db4045805a2b1c0008ab112a22694090804513b6449c012404580322b9c0228ae1096a2b6c000802b005a2b1c28181cf0eca26945588f9b224e0a64162810b0db23d2c0c78da8808b00b4563801915ce1b5c4a889a5038e2b8c9898128805b0adc0a3802b03ee00049cf800f04ae00b411d85d50dd2334489387711b5200ec08980f302b100b6016800115c6449ca6b402d856e051c9cf800100b6294457389db0ee2352c4cc8ae1096a2b8c0a3939f14a21dc403d402ba73e0adc0a3802b005a095c14d8dff048900b657182b7000200ac016805b15ce1d4c1968147250a2b643048ab1158e0b1436b884915ba1a649388f68805b0adc121802b828e4e7c15b85d5250a0004558802b00760b34563928d058a00b48938f48805b000455882c515c62b6430482b7065a026c02d8f6b15ce199c3a986d715b621242588adc8057051c9cf82b715c64a1456c860900022ac4015832d0136016c4d28ae70ea600b43b8810b014a2b6c56384b10dae212456e402d95c62b9c3a98de90cce2b6c2588add081e12d4570402b800200ac89387711b5100ae0a3939f250a2b8c00c80a515ce2b1c3a986d715c62b643048001156226948938da91092042c56e84b115b500069cf82b7028e003c0f98a0111e600041a18215021200ec1248f870ca21832000c147273e0adc0f98001014a2b1c1ce802d134a00645738ae515c6340c56c8609120623fc4a8800715ba52742578adb239a042c0c04001828e4e7c15b81f311e625444ed802b158e26940228e710ee21bc4000812315ba52744518177008e3952022d53f13b600ac15b814703e626940958ac7056e051c68181f312a20cb4012812315ba5274497844305a900ae9cf8147056e07cc500825705360a7411b80c919860114903877100562d6c6f4402d95ca0adc0a3939f15c2029c4ed8081013e095c016926b15ce352c19685010549029e4a88ae103960adc0a381f3273e2b8c00c8ae7014a2b1c7cd86d70251029612b8f6319a1027e2d982b7028e2b84572939f03e62804106802713b6020412b829b053a08dc93580c916720114196923b0ee23642040c9db15c22b8c572875712a22b1c73882b880f32e8c1c686e1034e06c443b92091a3a1c6202dc01903fa4e7c0a38cc3065a276c4d2805592a22b1c01281211561011e0fe939f028e015402d8cc3001e023c9c1824303ee46f4023405b83fa00644ed939f028e003c1a18e63198608fc4d282cf1ce204146db83071baa447c3ec405580aa08fc016405583fa0154047824280ab00644ed814703e6313c44f8da8808f1d747f08358805b0064180802b951a0352012c10506f60002010c8651b6d001608a8005013e008402e801f004a0a140158cdd27fa28ac0238943166a1aa40a3402b800a008402e80251cf60a1408a809f014e007c8c88003166a02f4aa286a9028e39942d181750136241c88585e102be54fc0f1868b03a2)))) (q (q (ReplayFast.packedGroup 6 0x26ea046c09b0556025c04c816b011e020c046409985560c5c011892680b70c5c1558019030a0f4402d4097812e0a1418b409785560c5c0cc8b2f050e171c5ec82f11e9e3d4c348803b03de316a046c2ab1c66000411180e90bfa28aa045ccc70001022619e834d01fa16fc2f0814f1a2901f608182571436096402bca2b1faa189c3158d1f02060a2402b8e51049e1ea43d787b30fde4d94757807d077206b400c813d02d61b5c209407d9ca2347c7ea8fc1110a04f422e8fdf026e061c6db8fe305860b9c0a48f83179e3d62036c0fd2339006e01d8d3d00360f92030c22d216e485c05f405da1b643ec2b0855924a243140c0800e80a3014402e8e4105de393202ec2f905e63dfa028cd65058636a2025c05113da0dec56a40338a2e470c06891f920a2460c3e6402d806e00b2018c281006600c200ec01d0dc2026c00b801902b606b407680d1016200d4661828700ba09140178371130e06c402582330e1e20041a5404b9986012c09d811480bb007400b801f03320452013d183159236da00ec017003e007400c8133004e01849a880d126c60a1c4c3805c80c3006400b81ad090e009c00e801901a24d8c00b8287130e066a02ec005230605f2013c0272655014e1708d94804f00640689363293a07cc88e401d803202c200bc01f00a6005c00c8191013a061400e831702060a1405480a1229a009c02d809b00f9016e0b591a318d213f404b8125161d009e1a6801d802e007401387390e6e014c0bc818500b601741a4825303e602640db94a70349017614291330539016e00b801d0032009c3b4819101061d3c029809d065a052c07080e70cc603dc07c84af0002012407583cf078e00dc04d8060804f1b2c00ec01d002e014c0138019032202740c291a300b6052c07284fd00ba01b404d8c6880db1a941b587d080bb014c02d8017013a064400e80e701ee03e400c814b030a468c0728755065a017425893ef01d5016e00b819100da0284054828500a6453402d807d8106066c00390fb0be6064c347405b847623cc8c880ce803b005c036828500a600640c8818506ee007411d854b00b645344798083019d016e196814b01c20394331951d01cd007603e8017003219f403680a101520a140298179032202740c28377065a152c0ab805b161a0224312914d1252033c2c8801c811303940a5808901c101f603e8049036901f600b809d0fed01b60298017032206142a580c480b702a40638348809301240714053802e020c10e402f98e627ca00bc1150162005c1c6801f00da04cc0688011005e014c16782d5068654fa029c09b0fed00be000808300da04cc122803712863bf41ec82e70dcd005e01780350016020c03680ed00a6000c03e931f000208ec00b809b0d9a018434790e300b603a203ec24519423494000405b87ce12b2029c02f006a020c03681330162041c06880ed06ee0e5c029805b03fa08ec196807d01ce05dc0a5890d01c901f68a681f707be001a02dc12d048a026c3668397069201f4350949d06ba0d6c27491dd0335014e058805b025a091404d84b306925274164807d229a226414d835b0aae014c0008e6511860bfc3e6407d81ce05dc0a5838501c1016e11d863909660cb40da8e55108a039c06f817702960384082807d02de509c585402f810601b409980b1020e034407680ad011602340488397005e034c09782390476057402d9345027d057625988a0827f016c07381770dd604140e4827a825f0a6c008812d048a039c0a5809b04be12bc07c40d3815a030c43d812f0692024425883e301a500be05680910116020c0368107065a04fc061887b22960c541a1831906c20a6ca5e802f025a05dc0a580e507f2038209fc0ad011601b40838377027e0a6c0fe832d02b904fe056809100da0ddc1968239047604fc1a195370452057607580df02ee059c073413f80da08ec041810701da05748a6813f041505768a8800680b70e5c0ae837f173d0016002805a837b0014a27414f800a053a0adc0051035003e007815a81ef001407b40df800a037a062c005018901860028060837700141d841ad800a0e420d2c0051d09067e00283b6833300140ef4195801e07c20c9c00f0389063e0028418812b003c04a418b801e2f6a0c3c00503b50606007827882ef0014145416b800a27620b0c00504410546002815082bf003c6d84159801e32ba0abc0050bb504460078110829700144b04147800a1b4a09bc0050de504ce00287b68257003c7784129800a05aa092c00514210486002955e823f00142b9411b801e3d52084c00f1ddd041e00286568207001433c40ff800a128a07cc005043d03b6002830081d7001445d40e7800a22ba072c0051151038e0028a8c81c3001445b40d7801e17b206ac005241903460028b768197003c29b40c7801e2f8a056c005015902c600280b0818700140e940c1800a24e205ec00f0ae902d6002894a815700144a940a7800a2542051c00512a9027e002895c810f00144a64085800a24d2040c005126501fe002895680f700144ad4079800a257a03ac00512b101b600280830cae0d343668639022a0d5c032ce33000d003e002800e80c71a5c172405b8516087c130810d14b500460088b7880af15fc2bc8e5080a3045c0878db6808f095c58f4041a07611942388de0803f18e404d86392322) (q (ReplayFast.packedGroup 6 0x14349278032800b00fc03680191356009c085866b0ce2019c049806f01ae181c38a84e30ce6197c03a837b00fa14fc41c88350f1e209440f8809105613842398433000a2a9c54c8a97153a062462083f5078e2ef45cd8aa303522a82002c4330a7e20d44048117016e01fc157800501fe2bb420f921f078e0fd45cd8bbd22b501fe05b853f107641e41a8407d8ce219ac03380d70126197c00c802709c6181c037806d007e01d44d5810b0e2a1e0c0728acd154a05443bf87810f7e43c41468169049a051203ac9ab13ca05dc085853f107220d440f880908ea03d44f3403f80da19ac3388067012601bc06b860709c6009c00c865f010a26ac085807b013e063c05a80ab0eb614fca3180bb107220d404393c9103e20241e38473083a10cc1fa8bbd173600fc03a406d810219ac338806701ae009c036850d00fe043403e407f8cd619c4049806f01ae1d0c38a84e3003225d44b3896f12e20abc54883f712d24cec147824d03ce03ec89581af0d8e0ca2036c66b0ce2019c049806f09c60064036897312ea4fa44b3406d8cd619c403380931362070c335867100ce01bc271806c80fb269c04080b9135901b64d780810f0a2672033c7090fbd009e01387df0ce619ac33880d700de024c07c806701462ba44d48adb040e2d4a033c6730cd619c40498af915ee1d6c03780f90032028c8c189a900ce2b6a013c0190ce61b843858117004d003e338800e804716340114065813a04ca031c0070241017e48b86a280b707e495540598202522c14140579faa0fac68f40478bfa26c201fc43500fd0096a5881148037001c2f04015803e28aa003c2ab02060c5c00d82ab000e03f436386cd002a047c1a2803f00ca009412c8ebf05ee07fc088403f823e00640b58143013a097a012c2ab003600640b58a2b0ea6001c07e86c70d9a005419684b5096200047a38a29144a297402f82ff081d006e00386bb0d9a005400d89c5004a00ec4518117022654441a2815f096a019407880c304e90096155811f055628ac00386cd1759006e00383450556001c36680151d7e03f40cb86cb0d8e0c5c17b8201022e1224032815904ae01f200ac007002a0fbc012801b0d9a1b1c27582f68037009400d8007002a0aac1f78019096a05ac0a186670d9a1b1c1d440258036001c00a82ab023e1a5c18b802502d6011c25a81cf02861b1c12f803b007e018c10183c304d60e92023c007002e06b2012c2ab0036001c08f832d062e006466189c51436030401281230966289200dc0070556047c1968157003628ac51491a110721e3c0238019138a053c6384047808e001c00d82ab1452047c196831702d624344e280570786016c1434057800e005400d82ab0d9a0fbc18b825904ae286c77a828500ad011e36380068037001c00a82ab07de006c36382f70752123427581430032199c0b5401b8556504c0034015868a001e00d8015000e19b433a806f0fbd001e00380150556047c0a1810b008e36a401d9253022e080c08c801901de4ccca8990711f59011e1558143023e001c00d801506760cbc34b81ef032a05ac0238a290eca12cc1f0404781820c5c1b494eb143633444e240078036005418b80070fbe0a5402383c32139011e00d80150d6a1afc47e87df0c320aac08f811b0286042c03680590036005435a86bf11fa1f7c30c811b23f1001e155806d002a006c18b88f30d6a1afc00388fd008e1644190811f02860cbc08584951b51011e18b80150556047c0458d8f02da06cc43181b70ca2011c14d408b80da03f4046401b81fa005403683170e7e193400d88f3054206dc0458693017a05b42c8808d842e0002045c015260e0aac00d928500da3afc39f82a1036206ac42983c7053a06dc19c8a2b01fa00048cb8a21018209b44bc8c40800f122c2588f47000d006e03680150036122c7e4800680b303f4045401b8036023400a806d0c9a1cd42d6868129121644003401b80da1cfc39e8317229a033412c92b914ca016429d801b04560a1409e805080fb051c18b839700f90236036873f0e7a005415580190ae219c43398fcd213a047c8c1861d1b1e36a200ac06d1fde0c5c00a829d0542095c0db849b062e0a147a94015802a0c5c0368fef0d2e07bc00d80fd0456025a00ac06d1fde3b54838808d007600540478fe7053e1cdc3b281090269023e0468015062e0a4c0594015862e01b476a8fef011a00ec047801520fa0aa45ec839722f60b7203ec91700f9023e6688257122633640c580f306e902360368ed5062e023466882ab023e0cbc11581531b5102360ce8015859e0b4400a8c3480db0c5c04688f3011e01b43a1859f01321634190811b065e02ba036c2ab023e023c0468317053a0a8412b81b7093605b40368a1b138a0304a948024813303f4047808d250a000404c803b272e244c84181b3226243fa04cc0fd011a467404bc14f05d5023e1558317011a029408f808f067652440b681b310c6025a047c2ab023e00640b5808d011e073c431806d14561d4c50b8a29029e5262047c2ab062e0234052808f042a126c04bc1b7068e2c7a047c2ab003205ac18b808d014a4a14047829d0536181c2cf80c907be01b45158a1b012e1d4c36b8a17059e0b4442484511449025e07e8096811f03f43648317011a0294047806d012f286c50b82c5029e3412047cb41052e) (ReplayFast.packedGroup 5 0x443b091c3000612d428b8a83034e020c05880d1000e04cc002847b0cee538400e8f990335007600b806a800b145c3b08155190e125c329845a8007470c08b8027000a1d840418003003a01049288aef0072152c4d081a729c2436a01cc50d0e2a01bc025401d8106016401c80052386034422c81b90a1a007437888b080b3470c08b815515661fda01cc02700220eec00187ed0072160a025c0750701009e8e180d120a2001401380170fd6049a013c027238603448288011158a026c02c4027a38603448288083000a0044013804b0f86494402e8381166a01d617c87cc8097470c00880050106009c058896b0095009e00b87eb046204c2002d1c3004a005c00280268023470c008406f81361244016870f0e2a01d428880050122075c037825d21be03b43914075985e1c54143800500ea06f4928407580ea01dc33b811c80ef01d4384870f023a19bc0958ab9012901d62868c2f23861c5414380b0803f007c571406f803e05d2036c01f15f101ae00f868a80cf007c13e4063803e06ea02dc01f0b7d015600f8a40809b007c031403d803e354a01dc01f0bc100d600f809e8057007c58a4023803e26c2006c01f1605002e00f8b16800f002c0068007000a005c0d1400d803e03f41a6800d07fa08ac011919c801b007c044400b801600941a6400b801600f401a803b0152003401582f10cee121c026402b804a144438f847b069a4bd4ac1802a809b007c04d8a7f105e016451a8df503d20c4c75d403d8032056a005c5170ec200943e1922b009a002c01e8b1d069a3332026d1c302b5011e00f80471369006e08a801b009a00048418055050a525402d8065048252ac4cb405b800603a420685f91a81015602a801b803e006a02ac04d165e00ec02a8067013a05fc0b9824115d615747d98c5b00b60dcc45e40678076056a02ac04d00aa01941204055850e00ec14980b302b5013604d8161107e481400c818d00aa0c7a021c2e11ed500fe060806b010100ce2dc8757006621a443e863280671e243c980dd03424a9a013c1330c1900960078025000a1c7c00c917b068611fc2224025801e00140a6400f800e0452002c09b001e1b1c1258483004a001433586710ce600643ae80270e3a1f7c026806f00ee04e46d44027801e1b1c1258483004a009c33980190e161b840b881e11b6d00963398042801f003c35a83c5000a1d7401282b30335009600787df0dbe19c435a80cb0eba050406a8b1c801f006433981170ce219ac049873f078a026c007803715c6043c012400f8eba2ae442c8e43001d001600287150ce6006408b8db7003219cc8c140058cd619c4033800501ae))) (q (ReplayFast.packedGroup 4 0x4468f8fd5193a3f0418e8fb48033004c0b1800700e600441618d131b520be47ba8fd507d608d471c810b08ce11b40388f7d00a22b4422a8f768027001c009801900371b1c04d801103690066009809b0022092c0014013802e1832008c013078a0042009c0110136038c027802c8023001c024800f8d5a30da006c00d05f231da006c0531b6d002e22290cd0009001e0018065033e006c10d80448007003c07e805b0076001c0018035001a007a001c0fd00b600ec00180010016350a001c0fd00b600ec003800300f22b94006c0691a85000e001800d00f622445708033135d0036001803d02ae016c2a28e9910721cbc43a8ed7138204a401d800717860f1c034899b10721feca8f83b9006d000e001800700162a54053400b800e01a401f4003801e002c001805b001a013458c80790bfa0362006c0fd001a001c1a0834d1a25003602d803b0006011c6a7400b802201b425a8023006a019c003801f00d2000c005802b00aa016c3a890a3095e0032008c01f000e0eec0094007802a030400386a500b600445178003145200647c68a0f02c6281400e8377143205c200ec011145e000c51480c1000e1a9402d8015007600644e28163140a1d5c7ea838d0572286a008c015000e1a9402d803b06c9001e0268114800b295435680208007) (q (ReplayFast.packedGroup 3 0x47c4313876f08ba01842a686ef0d4a19f2009c2e1177d003e0028f5905f2367a005c0050022347c17c82e1197d002600282fb008500160418019003600140098007001d00160098005000e0044356826700be3f547f18627002900160b18005002600441069537000e007c00591f111c9001600180190026007422e8005239a0044122809b08ba002c133817b00c5001622e8bb306260cd4010800501e6494c004802e80434ac40128c88803b001c009801d001f026c007401d802200c40b1820d0032004c12292371aee07942b787ab23e21dbc00e82f91afe00a46df8dcb063a372200fc0110d5a015c188401d82c6) (ReplayFast.packedGroup 2 0x70002026c3068017158900060418115000200dc001804f01c5000e4a1800300220024125809b000a0702004c0050016005c004809b0305002600283051faa09dc004400b841a005c041806502c6001400880db100600340058031002605941f5800f0f56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38299 : (runProg 6 (evenMask 217) (s38299,get4 s38299 0) p38299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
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
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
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
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h40 h70 h76 h82 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38299 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7763,(R u1 Z5 1)⟩,⟨Z961,Z5189,Z961,Z961⟩,⟨(R Z1920 u102 102),(R Z6354 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2769 38),(R Z7177 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3868,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1091,Z5391,Z1091,Z1091⟩,⟨Z2168,(R Z6593 u118 118),Z2168,Z2168⟩,⟨(R Z3016 u90 90),(R Z7282 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z455,(R (R (R Z4514 u32 32) u96 96) u100 100),Z455,Z455⟩,⟨(R u26 Z1314 26),(R (R Z5739 u32 32) u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2364,(R Z6803 u88 88),Z2364,Z2364⟩,⟨Z3200,(R Z7502 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z709,(R Z4929 u76 76),Z709,Z709⟩,⟨Z1510,Z6122,Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R Z7086 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,Z7640,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R Z7794 u118 118),(R u65 Z31 65)⟩,⟨Z980,(R (R Z5260 u32 32) u96 96),Z980,Z980⟩,⟨Z2015,Z6410,Z2015,Z2015⟩,⟨Z2855,(R (R Z7212 u82 82) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u70 Z281 70),Z3980,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R Z1180 u88 88),(R (R Z5458 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2218 108),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3063 127),Z7334,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4544 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1383,(R Z5776 u100 100),Z1383,Z1383⟩,⟨(R Z2396 u102 102),Z6835,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3229 u118 118),(R Z7527 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4983 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6168,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),Z7106,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R Z7665 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R (R Z7829 u40 40) u104 104),Z88⟩,⟨(R (R Z1017 u82 82) u88 88),Z5293,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2110,Z6460,Z2110,Z2110⟩,⟨Z2912,(R Z7234 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z334 79),(R Z4100 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1208 u32 32),(R Z5614 u100 100),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6736,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3110,Z7384,Z3110,Z3110⟩⟩,⟨⟨(R Z590 u44 44),(R Z4789 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1414,Z5960,Z1414,Z1414⟩,⟨(R Z2477 u44 44),(R (R Z6865 u40 40) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),(R Z7565 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5054 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6202 u82 82),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2669,Z7129,Z2669,Z2669⟩,⟨Z3538,(R Z7695 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z150,Z3828,Z150,Z150⟩,⟨Z1063,(R (R Z5341 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2142,Z6536,Z2142,Z2142⟩,⟨Z2977,(R (R Z7255 u82 82) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u70 Z380 70),Z4286,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u26 Z1293 26),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2347,(R Z6755 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4858 u32 32) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,(R (R Z6003 u40 40) u104 104),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),Z7601,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5142 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1815 u100 100),Z6252,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2698 u100 100),(R (R Z7152 u40 40) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3595,Z7729,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,Z7767,(R u65 Z19 65)⟩,⟨Z967,Z5205,Z967,Z967⟩,⟨(R u38 Z1930 38),(R (R (R Z6374 u40 40) u88 88) u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z2814 63),(R (R Z7188 u82 82) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1129,Z5402,Z1129,Z1129⟩,⟨(R u108 Z2175 108),Z6600,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3023 63),(R (R Z7290 u82 82) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4524 u32 32) u96 96),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1357,(R (R Z5743 u32 32) u96 96),Z1357,Z1357⟩,⟨(R u38 Z2368 38),Z6814,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3209,(R Z7508 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z713,(R (R (R Z4941 u32 32) u76 76) u96 96),Z713,Z713⟩,⟨Z1520,Z6130,Z1520,Z1520⟩,⟨(R u49 Z2550 49),(R Z7091 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,Z7644,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R (R Z7800 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z984,(R (R Z5264 u32 32) u96 96),Z984,Z984⟩,⟨(R Z2024 u104 104),(R (R Z6423 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2874,(R Z7216 u82 82),Z2874,Z2874⟩⟩,⟨⟨(R u70 Z290 70),Z4044,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1186,(R (R Z5462 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u108 Z2225 108),(R (R Z6651 u40 40) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3093,Z7342,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4552 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1392,(R Z5786 u100 100),Z1392,Z1392⟩,⟨(R Z2400 u102 102),(R (R Z6841 u40 40) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3235 63),(R Z7535 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6178 u82 82) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R (R Z7671 u40 40) u104 104) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,Z7839,(R u65 Z115 65)⟩,⟨(R Z1021 u88 88),Z5297,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2116,Z6470,Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R Z7238 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4148 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R (R Z5656 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2318,(R (R Z6741 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u108 Z3114 108),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4797,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5967,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u108 Z2493 108),Z6870,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3260 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z765 15),Z5066,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1770,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1770,Z1770⟩,⟨Z2673,Z7134,Z2673,Z2673⟩,⟨Z3546,Z7702,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z160,Z3832,Z160,Z160⟩,⟨Z1072,(R (R Z5365 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2146,(R (R Z6544 u40 40) u104 104),Z2146,Z2146⟩,⟨Z2986,(R Z7262 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z411 1),Z4296,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1297 26),(R (R Z5725 u32 32) u96 96),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2351,(R (R Z6762 u82 82) u118 118),Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4909 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1491,(R Z6022 u118 118),Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R (R Z7051 u82 82) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u96 96),(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z922,(R (R Z5146 u32 32) u96 96),Z922,Z922⟩,⟨Z1828,(R (R Z6267 u40 40) u104 104),Z1828,Z1828⟩,⟨(R u49 Z2707 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3633,(R Z7739 u118 118),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R (R Z7778 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z972,Z5215,Z972,Z972⟩,⟨(R (R u38 (R Z1948 u6 6) 38) u40 40),(R Z6386 u88 88),(R (R u38 (R Z1948 u6 6) 38) u40 40),(R (R u38 (R Z1948 u6 6) 38) u40 40)⟩,⟨(R u127 Z2837 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3880,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1155,Z5414,Z1155,Z1155⟩,⟨Z2179,(R Z6622 u118 118),Z2179,Z2179⟩,⟨(R u127 Z3045 127),(R (R Z7300 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z503,(R (R Z4532 u32 32) u96 96),Z503,Z503⟩,⟨Z1366,(R (R Z5748 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2380,Z6820,Z2380,Z2380⟩,⟨Z3216,(R Z7512 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u70 Z717 70),(R Z4946 u76 76),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1546,(R (R Z6143 u40 40) u104 104),Z1546,Z1546⟩,⟨(R u113 Z2575 113),Z7095,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3437,Z7649,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3739,(R Z7813 u118 118),(R u1 Z44 1)⟩,⟨Z988,(R Z5269 u100 100),Z988,Z988⟩,⟨Z2029,(R Z6442 u118 118),Z2029,Z2029⟩,⟨(R Z2883 u40 40),(R Z7223 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R (R u70 Z297 70) u102 102),(R Z4070 u76 76),(R (R u70 Z297 70) u102 102),(R (R u70 Z297 70) u102 102)⟩,⟨Z1194,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1194,Z1194⟩,⟨(R u108 Z2271 108),Z6691,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3097 u44 44),(R (R Z7355 u40 40) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4735 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1397 26),Z5843,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6847,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),(R (R (R Z7549 u40 40) u88 88) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6186 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z7117,Z2645,Z2645⟩,⟨Z3496,Z7684,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1045,Z5307,Z1045,Z1045⟩,⟨Z2125,(R Z6488 u118 118),Z2125,Z2125⟩,⟨(R u113 Z2947 113),(R (R Z7246 u82 82) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4176,Z353,Z353⟩,⟨(R Z1283 u90 90),(R (R Z5661 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2329,Z6747,Z2329,Z2329⟩,⟨Z3124,(R (R Z7427 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,Z5979,Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6882,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),Z7578,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5077 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1789,(R Z6222 u82 82),Z1789,Z1789⟩,⟨Z2684,Z7141,Z2684,Z2684⟩,⟨Z3572,(R (R Z7712 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z165,Z3858,Z165,Z165⟩,⟨Z1077,(R (R Z5369 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2156,Z6568,Z2156,Z2156⟩,⟨Z3002,(R Z7268 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4326 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1301 26),(R (R Z5731 u32 32) u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u38 Z2356 38),(R (R Z6772 u40 40) u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3185,(R Z7486 u118 118),Z3185,Z3185⟩⟩,⟨⟨(R Z697 u6 6),(R Z4916 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1496,(R Z6102 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2538 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7631,Z3321,Z3321⟩⟩,⟨⟨Z941,(R Z5154 u100 100),Z941,Z941⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6294 u88 88),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2739 113),(R Z7168 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3641,Z7747,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,Z7783,(R u65 Z27 65)⟩,⟨Z976,Z5244,Z976,Z976⟩,⟨(R Z1998 u40 40),(R Z6400 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2847 127),(R (R Z7204 u82 82) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1174,(R (R Z5443 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2189,(R (R Z6642 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z7317 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4540 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1375,(R (R Z5752 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2387,Z6828,Z2387,Z2387⟩,⟨(R Z3225 u118 118),(R Z7521 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4951 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1550 u96 96),Z6158,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2598 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,Z7657,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u65 Z65 65)⟩,⟨Z1004,(R Z5274 u100 100),Z1004,Z1004⟩,⟨Z2105,Z6452,Z2105,Z2105⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z7227 u82 82),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4084 u76 76) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1203 u32 32),(R (R Z5603 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6710 u118 118),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u108 Z3105 108),(R (R Z7379 u40 40) u104 104),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z586,(R (R Z4773 u32 32) u96 96),Z586,Z586⟩,⟨Z1404,Z5866,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6856 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7556 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5018 u76 76) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,(R Z6194 u82 82),Z1712,Z1712⟩,⟨Z2664,Z7125,Z2664,Z2664⟩,⟨Z3510,(R (R Z7690 u40 40) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1052,Z5312,Z1052,Z1052⟩,⟨Z2134,(R (R Z6507 u40 40) u104 104),Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),(R (R Z4271 u32 32) u96 96),(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨(R u26 Z1289 26),(R (R (R Z5709 u32 32) u96 96) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2342,(R Z6751 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3140 63),Z7445,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4854 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1473,Z5991,Z1473,Z1473⟩,⟨(R u113 Z2526 113),(R Z7041 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R Z7586 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5127 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1810,(R Z6232 u82 82),Z1810,Z1810⟩,⟨(R Z2694 u100 100),Z7148,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3579,(R (R Z7717 u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3862,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1083,(R Z5377 u100 100),Z1083,Z1083⟩,⟨(R u108 Z2164 108),(R (R Z6575 u40 40) u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3012,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),Z4460,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1305 26),(R (R Z5735 u32 32) u96 96),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2360,(R Z6794 u88 88),Z2360,Z2360⟩,⟨Z3196,(R Z7491 u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u70 Z705 70),(R Z4921 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u26 Z1505 26),(R Z6114 u88 88),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2542 49),(R Z7082 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,Z7635,Z3353,Z3353⟩⟩,⟨⟨Z951,Z5177,Z951,Z951⟩,⟨Z1897,Z6318,Z1897,Z1897⟩,⟨(R Z2750 u118 118),(R Z7172 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3652,(R (R (R Z7752 u40 40) u104 104) u118 118),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R Z7764 u118 118),(R u1 Z8 1)⟩,⟨Z964,Z5190,Z964,Z964⟩,⟨(R Z1922 u102 102),(R Z6356 u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2773 38),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z194,Z3873,Z194,Z194⟩,⟨Z1094,Z5396,Z1094,Z1094⟩,⟨Z2169,(R Z6594 u118 118),Z2169,Z2169⟩,⟨(R Z3017 u90 90),(R Z7287 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z459,(R (R (R Z4515 u32 32) u96 96) u100 100),Z459,Z459⟩,⟨Z1341,(R (R Z5740 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u38 Z2365 38),(R Z6805 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3201,(R Z7504 u88 88),Z3201,Z3201⟩⟩,⟨⟨Z710,(R Z4930 u76 76),Z710,Z710⟩,⟨(R u26 Z1517 26),Z6124,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2547 49),(R Z7087 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,(R Z7641 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7795,(R u65 Z32 65)⟩,⟨Z981,(R (R Z5261 u32 32) u96 96),Z981,Z981⟩,⟨Z2016,Z6414,Z2016,Z2016⟩,⟨Z2859,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u70 Z284 70),Z4000,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1181,(R (R Z5459 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u108 Z2219 108),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3068,(R (R Z7336 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4546 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1388,(R Z5779 u100 100),Z1388,Z1388⟩,⟨Z2397,Z6836,Z2397,Z2397⟩,⟨(R u63 Z3232 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4988 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z7107,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R (R Z7667 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5294,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2112,Z6464,Z2112,Z2112⟩,⟨(R u49 Z2917 49),(R Z7235 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4104 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,Z5649,Z1235,Z1235⟩,⟨Z2295,Z6737,Z2295,Z2295⟩,⟨(R u108 Z3111 108),(R Z7399 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4792,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1429,(R Z5962 u82 82),Z1429,Z1429⟩,⟨(R Z2478 u40 40),(R (R Z6866 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z760 15),Z5058,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6204 u82 82),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2670,(R (R Z7130 u40 40) u104 104),Z2670,Z2670⟩,⟨Z3540,Z7696,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z152,Z3829,Z152,Z152⟩,⟨Z1064,(R Z5342 u100 100),Z1064,Z1064⟩,⟨Z2143,(R (R Z6541 u40 40) u104 104),Z2143,Z2143⟩,⟨(R u26 Z2978 26),(R Z7256 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u70 Z390 70),Z4288,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u26 Z1294 26),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2348,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z7457,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,(R Z4904 u76 76),Z669,Z669⟩,⟨Z1482,Z6006,Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z7047 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3295 127),Z7604,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5143 u32 32) u96 96),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1817,Z6256,Z1817,Z1817⟩,⟨(R Z2699 u100 100),(R (R Z7154 u40 40) u104 104),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3613,(R Z7732 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R Z7768 u118 118),(R u65 Z20 65)⟩,⟨Z969,Z5207,Z969,Z969⟩,⟨(R u38 Z1932 38),(R (R (R Z6375 u40 40) u88 88) u104 104),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2815 63),(R Z7190 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3877,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1130,Z5403,Z1130,Z1130⟩,⟨(R u108 Z2176 108),(R (R Z6603 u40 40) u104 104),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u63 Z3024 63),(R Z7291 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4526 u32 32) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1362,(R (R Z5744 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2375,Z6817,Z2375,Z2375⟩,⟨Z3210,(R Z7509 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z4942 u76 76) u100 100),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1534,Z6132,Z1534,Z1534⟩,⟨(R u49 Z2551 49),(R Z7092 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R (R Z7645 u40 40) u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u1 Z38 1)⟩,⟨Z985,(R (R Z5265 u32 32) u96 96),Z985,Z985⟩,⟨(R Z2025 u104 104),Z6434,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2877,(R Z7217 u82 82),Z2877,Z2877⟩⟩,⟨⟨(R u70 Z294 70),(R Z4052 u76 76),(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1188,(R (R Z5463 u32 32) u96 96),Z1188,Z1188⟩,⟨Z2230,(R Z6666 u118 118),Z2230,Z2230⟩,⟨(R Z3094 u44 44),(R (R Z7346 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4578 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,(R Z5787 u100 100),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6842,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R (R (R Z7539 u40 40) u88 88) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6180 u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z7112,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R (R Z7672 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,Z7850,(R u65 Z116 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5303,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2119,Z6478,Z2119,Z2119⟩,⟨(R u113 Z2940 113),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4152 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,(R (R Z5658 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2319,Z6742,Z2319,Z2319⟩,⟨(R u108 Z3116 108),(R (R Z7409 u88 88) u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4802 u32 32) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5968,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2504 u104 104),Z6878,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3261 127),Z7574,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5068,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1786,(R Z6210 u82 82),Z1786,Z1786⟩,⟨Z2678,(R Z7135 u118 118),Z2678,Z2678⟩,⟨Z3547,(R (R Z7705 u40 40) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z161,Z3847,Z161,Z161⟩,⟨Z1074,(R (R Z5366 u32 32) u96 96),Z1074,Z1074⟩,⟨Z2153,Z6558,Z2153,Z2153⟩,⟨Z2992,(R (R Z7263 u82 82) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4298,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1298 26),(R (R Z5728 u32 32) u96 96),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2352,(R Z6763 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,(R (R (R Z4910 u32 32) u76 76) u96 96),Z694,Z694⟩,⟨Z1492,(R Z6024 u118 118),Z1492,Z1492⟩,⟨(R u113 Z2535 113),(R Z7052 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R (R Z7617 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z938,(R (R Z5147 u32 32) u96 96),Z938,Z938⟩,⟨Z1834,(R (R Z6268 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u49 Z2718 49),Z7159,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3635,Z7740,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R (R Z7779 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z973,Z5218,Z973,Z973⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R Z6394 u88 88) u118 118),(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨(R u127 Z2840 127),(R Z7198 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5415,Z1167,Z1167⟩,⟨Z2181,(R (R Z6631 u40 40) u104 104),Z2181,Z2181⟩,⟨(R u127 Z3049 127),(R Z7307 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4534 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1369,(R (R Z5749 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2381,(R (R Z6822 u40 40) u104 104),Z2381,Z2381⟩,⟨Z3219,(R (R (R Z7515 u40 40) u88 88) u104 104),Z3219,Z3219⟩⟩,⟨⟨Z720,(R Z4947 u76 76),Z720,Z720⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6144 u40 40) u104 104),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7096,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3439,(R Z7650 u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7814,(R u1 Z45 1)⟩,⟨Z989,(R Z5270 u100 100),Z989,Z989⟩,⟨Z2083,(R Z6444 u118 118),Z2083,Z2083⟩,⟨(R Z2884 u40 40),(R Z7224 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R (R (R Z4078 u32 32) u76 76) u96 96),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1195,(R (R Z5600 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u108 Z2274 108),(R Z6694 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3099,Z7358,Z3099,Z3099⟩⟩,⟨⟨Z568,(R (R (R Z4740 u32 32) u76 76) u96 96),Z568,Z568⟩,⟨(R u26 Z1398 26),Z5849,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6849 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R (R (R (R Z7550 u40 40) u88 88) u104 104) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6188 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z7118,Z2647,Z2647⟩,⟨Z3498,(R Z7687 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1046,Z5309,Z1046,Z1046⟩,⟨Z2130,Z6490,Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R Z7247 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z359,(R (R Z4210 u32 32) u96 96),Z359,Z359⟩,⟨(R Z1285 u90 90),(R (R Z5662 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2330,(R Z6748 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3126 63),(R Z7432 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4851 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1469,Z5982,Z1469,Z1469⟩,⟨(R u49 Z2515 49),(R Z7038 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5081,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1791,(R (R Z6226 u82 82) u118 118),Z1791,Z1791⟩,⟨Z2686,Z7142,Z2686,Z2686⟩,⟨Z3574,(R (R Z7714 u40 40) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z173,Z3859,Z173,Z173⟩,⟨Z1078,(R (R Z5370 u32 32) u96 96),Z1078,Z1078⟩,⟨(R Z2159 u44 44),Z6570,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3003,(R (R Z7270 u82 82) u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4328 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1302 26),(R (R Z5732 u32 32) u96 96),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2357 38),(R (R Z6786 u40 40) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3186,(R Z7488 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u70 Z702 70),(R Z4917 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1497,(R Z6104 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2539 113),(R Z7066 u118 118),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,(R Z7632 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z948,Z5173,Z948,Z948⟩,⟨(R (R Z1844 u40 40) u44 44),Z6298,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2743 113),Z7169,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3642,(R (R Z7748 u40 40) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3704,Z7791,(R u65 Z28 65)⟩,⟨Z977,(R (R Z5247 u32 32) u96 96),Z977,Z977⟩,⟨(R Z1999 u40 40),Z6404,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z7205 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5454 u32 32) u96 96) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),(R (R Z6643 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),Z7320,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4541 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1376,(R Z5765 u100 100),Z1376,Z1376⟩,⟨Z2390,Z6829,Z2390,Z2390⟩,⟨Z3226,(R Z7523 u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z730 15),(R Z4953 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6162 u118 118),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z7103,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z7659,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3761,(R (R Z7822 u40 40) u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1005,(R Z5276 u100 100),Z1005,Z1005⟩,⟨Z2107,Z6454,Z2107,Z2107⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z7228 u82 82),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4092 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1204 u32 32),(R (R Z5604 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6731 u82 82),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3107 108),(R (R Z7380 u40 40) u104 104),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4781,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1408 26),Z5868,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2454,Z6859,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7561 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z5047 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1723 38),(R Z6196 u82 82),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2665,(R Z7126 u118 118),Z2665,Z2665⟩,⟨Z3517,Z7691,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨Z1053,(R (R Z5316 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2135,(R Z6528 u118 118),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R Z7251 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R (R Z4272 u32 32) u96 96),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨(R u26 Z1290 26),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2343,(R Z6752 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R (R Z7446 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4855 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,Z5994,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z7042 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7587,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5138 u32 32) u96 96) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),(R Z6240 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2695,Z7149,Z2695,Z2695⟩,⟨Z3589,Z7722,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3863,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1085,(R Z5379 u100 100),Z1085,Z1085⟩,⟨(R u108 Z2165 108),(R (R Z6576 u40 40) u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3013 u90 90),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4470 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1306 26),(R (R Z5736 u32 32) u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2361,(R Z6795 u88 88),Z2361,Z2361⟩,⟨Z3197,(R (R (R Z7494 u40 40) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u70 Z706 70),(R Z4922 u76 76),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u26 Z1506 26),(R Z6115 u88 88),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2543 49),(R Z7083 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R (R Z7636 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z952,Z5183,Z952,Z952⟩,⟨Z1911,(R Z6342 u118 118),Z1911,Z1911⟩,⟨(R u38 Z2763 38),(R (R Z7174 u82 82) u88 88),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3654,(R (R Z7753 u40 40) u104 104),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,Z7765,(R u1 Z9 1)⟩,⟨Z965,(R (R Z5197 u32 32) u96 96),Z965,Z965⟩,⟨Z1923,(R Z6368 u88 88),Z1923,Z1923⟩,⟨Z2775,(R Z7185 u82 82),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z211 1),Z3874,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u70 Z1110 70),Z5397,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2173 108),(R Z6596 u118 118),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3018,(R (R Z7288 u82 82) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1343,(R (R Z5741 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u38 Z2366 38),Z6806,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3202,(R (R (R Z7505 u40 40) u88 88) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u70 Z711 70),(R Z4933 u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u26 Z1518 26),Z6126,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2548 49),(R (R (R Z7088 u40 40) u88 88) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,Z7642,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R Z7797 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z982,(R (R Z5262 u32 32) u96 96),Z982,Z982⟩,⟨Z2019,Z6416,Z2019,Z2019⟩,⟨Z2860,(R (R Z7214 u82 82) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4006 u32 32) u96 96),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1183,(R (R Z5460 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u108 Z2223 108),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3071,Z7340,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4548 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,(R Z5780 u100 100),Z1389,Z1389⟩,⟨(R Z2398 u102 102),Z6839,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7530 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z7108,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R (R Z7669 u40 40) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R (R Z7831 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5295,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2113,(R (R Z6466 u40 40) u104 104),Z2113,Z2113⟩,⟨(R u49 Z2920 49),(R (R Z7236 u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4112 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1236 26),Z5650,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2303,Z6738,Z2303,Z2303⟩,⟨Z3112,(R Z7400 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z618,Z4793,Z618,Z618⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5963 u82 82),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z6867 u40 40) u104 104) u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),Z7567,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5062 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1762 u100 100),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2671,Z7131,Z2671,Z2671⟩,⟨Z3542,(R (R Z7698 u40 40) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨Z1070,(R (R Z5352 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2144,(R (R Z6542 u40 40) u104 104),Z2144,Z2144⟩,⟨(R u26 Z2981 26),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4292,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1295 26),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2349,(R Z6760 u82 82),Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R Z7459 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4905 u76 76),Z671,Z671⟩,⟨Z1483,Z6014,Z1483,Z1483⟩,⟨(R u113 Z2532 113),(R Z7049 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z887,(R (R Z5144 u32 32) u96 96),Z887,Z887⟩,⟨Z1821,Z6264,Z1821,Z1821⟩,⟨Z2700,(R (R Z7155 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3620,(R (R Z7734 u40 40) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R (R Z7769 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z970,Z5209,Z970,Z970⟩,⟨(R u38 Z1941 38),(R Z6378 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2826 63),(R Z7191 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3878,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1153,Z5407,Z1153,Z1153⟩,⟨(R u108 Z2177 108),(R (R Z6604 u40 40) u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3025 63),(R (R Z7292 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4528 u32 32) u96 96),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1363,(R (R Z5745 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2377,Z6818,Z2377,Z2377⟩,⟨Z3213,(R (R Z7510 u88 88) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u70 Z715 70),(R Z4944 u76 76),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1535,Z6136,Z1535,Z1535⟩,⟨(R u113 Z2569 113),(R (R Z7093 u88 88) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3433,Z7646,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R (R Z7802 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z986,(R (R Z5266 u32 32) u96 96),Z986,Z986⟩,⟨(R Z2027 u104 104),Z6435,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2880 u40 40),(R Z7218 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4060 u76 76),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1189,Z5484,Z1189,Z1189⟩,⟨Z2241,Z6670,Z2241,Z2241⟩,⟨(R Z3095 u44 44),Z7350,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4696,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,(R Z5788 u100 100),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6844,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6182 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z7115,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,Z7677,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R Z7851 u118 118),(R u65 Z117 65)⟩,⟨Z1023,Z5304,Z1023,Z1023⟩,⟨Z2121,Z6482,Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R Z7244 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4160,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,(R (R Z5659 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2326,Z6744,Z2326,Z2326⟩,⟨(R u108 Z3117 108),Z7411,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4827 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5970,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6880,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3263 127),(R Z7576 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z786 79),Z5069,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1787,(R Z6212 u82 82),Z1787,Z1787⟩,⟨Z2680,Z7136,Z2680,Z2680⟩,⟨Z3548,Z7708,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z162,Z3848,Z162,Z162⟩,⟨Z1075,(R (R Z5367 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2154,(R Z6562 u118 118),Z2154,Z2154⟩,⟨Z2994,(R Z7264 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R u1 Z426 1),Z4310,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1299 26),(R (R Z5729 u32 32) u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u38 Z2353 38),Z6767,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3175,(R (R (R Z7472 u40 40) u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4911 u76 76) u100 100),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1494,Z6026,Z1494,Z1494⟩,⟨(R u113 Z2536 113),(R Z7054 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,Z7627,Z3319,Z3319⟩⟩,⟨⟨Z939,(R Z5150 u100 100),Z939,Z939⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6288 u118 118),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z7162,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R (R Z7741 u40 40) u104 104),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u65 Z25 65)⟩,⟨Z974,Z5221,Z974,Z974⟩,⟨Z1977,(R (R Z6396 u88 88) u118 118),Z1977,Z1977⟩,⟨(R u127 Z2841 127),(R (R Z7202 u82 82) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1168,Z5417,Z1168,Z1168⟩,⟨Z2182,(R (R Z6639 u40 40) u104 104),Z2182,Z2182⟩,⟨(R u127 Z3050 127),(R Z7308 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4536 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1370,(R (R Z5750 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2384,Z6826,Z2384,Z2384⟩,⟨Z3222,(R Z7519 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z726 15),(R Z4948 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z6148,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2594,Z7097,Z2594,Z2594⟩,⟨Z3445,Z7651,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3758,(R (R Z7819 u40 40) u104 104),(R u70 (R u65 Z62 65) 70)⟩,⟨Z990,(R Z5272 u100 100),Z990,Z990⟩,⟨Z2084,Z6446,Z2084,Z2084⟩,⟨(R Z2885 u40 40),(R (R Z7225 u82 82) u118 118),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R (R u70 Z299 70) u102 102),(R (R (R Z4080 u32 32) u76 76) u96 96),(R (R u70 Z299 70) u102 102),(R (R u70 Z299 70) u102 102)⟩,⟨Z1198,(R (R Z5601 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u108 Z2280 108),Z6698,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3100 108),(R (R Z7363 u40 40) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z573,(R (R Z4757 u32 32) u96 96),Z573,Z573⟩,⟨Z1402,Z5850,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6854 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R (R Z7551 u40 40) u88 88) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6190 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2655,Z7120,Z2655,Z2655⟩,⟨Z3500,Z7688,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,Z5310,Z1048,Z1048⟩,⟨Z2131,Z6492,Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z7248 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z370,(R (R Z4212 u32 32) u96 96),Z370,Z370⟩,⟨(R Z1286 u90 90),(R Z5665 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2338,(R Z6749 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z7433,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4852 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,Z5983,Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R (R Z7039 u82 82) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z7584,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5091 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1808,(R (R Z6228 u82 82) u118 118),Z1808,Z1808⟩,⟨Z2688,Z7144,Z2688,Z2688⟩,⟨Z3575,(R (R Z7715 u40 40) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z179,Z3860,Z179,Z179⟩,⟨Z1080,(R (R Z5371 u32 32) u96 96),Z1080,Z1080⟩,⟨(R Z2162 u44 44),Z6572,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3005,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4426 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1303 26),(R (R Z5733 u32 32) u96 96),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2358,Z6789,Z2358,Z2358⟩,⟨Z3194,(R Z7489 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z703,(R Z4918 u76 76),Z703,Z703⟩,⟨Z1499,Z6107,Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,Z7633,Z3351,Z3351⟩⟩,⟨⟨Z949,Z5174,Z949,Z949⟩,⟨Z1871,Z6302,Z1871,Z1871⟩,⟨(R u113 Z2744 113),(R Z7170 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3644,(R (R Z7750 u40 40) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7792 u118 118),(R u65 Z29 65)⟩,⟨Z978,Z5254,Z978,Z978⟩,⟨(R Z2001 u40 40),Z6406,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 Z275 70),(R Z3974 u76 76),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1177 u88 88),(R (R Z5456 u32 32) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),(R (R Z6644 u40 40) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),(R (R Z7325 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4542 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1381,(R Z5771 u100 100),Z1381,Z1381⟩,⟨Z2393,Z6830,Z2393,Z2393⟩,⟨(R Z3227 u118 118),(R (R (R Z7524 u40 40) u88 88) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2619,Z7104,Z2619,Z2619⟩,⟨Z3455,(R (R Z7660 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3762,(R (R Z7827 u40 40) u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,Z5285,Z1006,Z1006⟩,⟨Z2108,Z6456,Z2108,Z2108⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7229 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4094 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1205,(R (R Z5605 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6734 u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3108,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z588 u44 44),Z4786,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1409 26),Z5871,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6860,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z7562 u88 88) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z5050 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1736,(R Z6198 u82 82),Z1736,Z1736⟩,⟨Z2666,Z7127,Z2666,Z2666⟩,⟨Z3525,Z7693,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z1057,Z5323,Z1057,Z1057⟩,⟨Z2136,Z6530,Z2136,Z2136⟩,⟨Z2961,(R Z7253 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z378 u40 40),Z4282,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1291 26),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2344,(R Z6753 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z7449,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4856 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,Z5996,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R Z7043 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5140 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1813 u100 100),Z6244,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2696 u100 100),(R Z7150 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3591,Z7727,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3864,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1087,(R Z5380 u100 100),Z1087,Z1087⟩,⟨(R u108 Z2166 108),Z6578,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3014 u90 90),(R (R (R Z7277 u40 40) u82 82) u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4472 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1307 26),(R (R Z5737 u32 32) u96 96),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u38 Z2362 38),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3198,(R Z7500 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z707,(R (R (R Z4926 u32 32) u76 76) u96 96),Z707,Z707⟩,⟨(R u26 Z1507 26),Z6118,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2544 49),(R Z7084 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,Z7637,Z3359,Z3359⟩⟩,⟨⟨Z953,Z5186,Z953,Z953⟩,⟨(R Z1918 u102 102),Z6346,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2767 38),(R Z7175 u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3656,Z7755,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R Z7766 u118 118),(R u1 Z18 1)⟩,⟨Z966,(R Z5198 u100 100),Z966,Z966⟩,⟨(R u38 Z1929 38),(R Z6370 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2806,(R Z7187 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5401,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2174 108),Z6598,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3019 63),(R Z7289 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z472,(R (R Z4522 u32 32) u96 96),Z472,Z472⟩,⟨Z1355,(R (R Z5742 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2367,(R (R Z6811 u40 40) u104 104),Z2367,Z2367⟩,⟨Z3203,(R Z7506 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u70 Z712 70),(R Z4934 u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u26 Z1519 26),Z6128,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2549 49),(R Z7089 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,Z7643,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3721,(R (R Z7799 u40 40) u104 104),Z35⟩,⟨Z983,(R (R Z5263 u32 32) u96 96),Z983,Z983⟩,⟨Z2022,(R (R Z6422 u40 40) u104 104),Z2022,Z2022⟩,⟨Z2872,(R Z7215 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u70 Z287 70),(R (R Z4008 u32 32) u96 96),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1185,(R (R Z5461 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u108 Z2224 108),(R (R Z6650 u40 40) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3075,(R Z7341 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4550 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,(R Z5785 u100 100),Z1390,Z1390⟩,⟨(R Z2399 u102 102),Z6840,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3234 63),(R (R (R Z7532 u40 40) u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6176 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z7110,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R (R Z7670 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3769,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u1 Z104 1)⟩,⟨(R Z1020 u82 82),Z5296,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2115,(R (R Z6467 u40 40) u104 104),Z2115,Z2115⟩,⟨(R u49 Z2921 49),(R Z7237 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4128,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1273,Z1273⟩,⟨Z2304,Z6739,Z2304,Z2304⟩,⟨(R u108 Z3113 108),(R Z7401 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4795,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5964 u82 82),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 Z2492 108),(R (R Z6868 u40 40) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3259 127),Z7568,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z5063 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1765,(R (R (R Z6207 u40 40) u82 82) u104 104),Z1765,Z1765⟩,⟨Z2672,Z7133,Z2672,Z2672⟩,⟨Z3545,Z7701,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,⟨Z1071,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1071,Z1071⟩,⟨Z2145,(R (R Z6543 u40 40) u104 104),Z2145,Z2145⟩,⟨(R u26 Z2984 26),(R Z7261 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z406,Z4294,Z406,Z406⟩,⟨(R u26 Z1296 26),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u38 Z2350 38),(R Z6761 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3164 127),(R Z7466 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4906 u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1490,Z6019,Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R Z7050 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3298 127),(R (R Z7615 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z917,(R (R Z5145 u32 32) u96 96),Z917,Z917⟩,⟨Z1822,(R (R Z6266 u40 40) u104 104),Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3632,Z7737,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7772,(R u65 Z22 65)⟩,⟨Z971,(R (R Z5211 u32 32) u96 96),Z971,Z971⟩,⟨(R (R u38 (R Z1946 u6 6) 38) u40 40),(R Z6379 u88 88),(R (R u38 (R Z1946 u6 6) 38) u40 40),(R (R u38 (R Z1946 u6 6) 38) u40 40)⟩,⟨(R u127 Z2834 127),(R Z7194 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3879,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1154,Z5411,Z1154,Z1154⟩,⟨(R u108 Z2178 108),Z6614,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3037 63),(R Z7293 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z492,(R (R Z4530 u32 32) u96 96),Z492,Z492⟩,⟨Z1364,(R (R Z5747 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2378,Z6819,Z2378,Z2378⟩,⟨Z3215,(R Z7511 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z716,(R Z4945 u76 76),Z716,Z716⟩,⟨Z1536,(R (R Z6142 u40 40) u104 104),Z1536,Z1536⟩,⟨(R u113 Z2570 113),(R Z7094 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,Z7648,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3738,Z7804,(R u1 Z43 1)⟩,⟨Z987,(R (R Z5267 u32 32) u96 96),Z987,Z987⟩,⟨(R Z2028 u104 104),Z6438,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2882 u40 40),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R Z4062 u76 76),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1192,Z5492,Z1192,Z1192⟩,⟨(R u108 Z2269 108),Z6672,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3096 u44 44),(R Z7351 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4724,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1396 26),Z5835,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6846 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R (R (R Z7548 u40 40) u88 88) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6184 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7116 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3495,(R Z7683 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R Z7852 u118 118),(R u65 Z118 65)⟩,⟨Z1025,Z5306,Z1025,Z1025⟩,⟨Z2122,(R Z6486 u118 118),Z2122,Z2122⟩,⟨(R u113 Z2946 113),(R Z7245 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z4172,Z349,Z349⟩,⟨(R Z1282 u90 90),(R (R Z5660 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2328,Z6745,Z2328,Z2328⟩,⟨Z3119,(R (R Z7416 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨Z643,(R (R Z4838 u32 32) u96 96),Z643,Z643⟩,⟨Z1447,Z5978,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z6881 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,Z7577,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z788 79),Z5072,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1788,(R Z6218 u82 82),Z1788,Z1788⟩,⟨Z2682,(R (R Z7138 u40 40) u104 104),Z2682,Z2682⟩,⟨Z3566,(R Z7710 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3854,Z164,Z164⟩,⟨Z1076,(R (R Z5368 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2155,Z6566,Z2155,Z2155⟩,⟨Z2997,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z4312,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1300 26),(R (R Z5730 u32 32) u96 96),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2355,Z6768,Z2355,Z2355⟩,⟨Z3177,(R Z7484 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R Z696 u6 6),(R Z4913 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1495,Z6028,Z1495,Z1495⟩,⟨(R u113 Z2537 113),Z7056,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,Z7629,Z3320,Z3320⟩⟩,⟨⟨Z940,(R Z5153 u100 100),Z940,Z940⟩,⟨(R (R Z1840 u40 40) u44 44),Z6292,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2738 113),Z7167,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3639,Z7744,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R (R Z7781 u40 40) u104 104),(R u65 Z26 65)⟩,⟨Z975,(R (R Z5236 u32 32) u96 96),Z975,Z975⟩,⟨Z1989,(R Z6398 u88 88),Z1989,Z1989⟩,⟨(R u127 Z2846 127),(R (R Z7203 u82 82) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1171,(R (R Z5432 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2187,(R (R Z6640 u40 40) u104 104),Z2187,Z2187⟩,⟨(R u127 Z3051 127),(R (R (R Z7313 u40 40) u88 88) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4538 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1371,(R (R Z5751 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2386,(R Z6827 u118 118),Z2386,Z2386⟩,⟨(R Z3224 u118 118),(R (R Z7520 u88 88) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4950 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z6154,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z7098,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R (R Z7653 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R (R Z7820 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z996,(R Z5273 u100 100),Z996,Z996⟩,⟨Z2104,Z6448,Z2104,Z2104⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z7226 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4082 u76 76) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1201,(R (R Z5602 u32 32) u96 96),Z1201,Z1201⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6706,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3101,(R (R Z7370 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z579,Z4768,Z579,Z579⟩,⟨Z1403,Z5851,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6855,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7553 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5014 u76 76) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6192 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2661,(R (R Z7121 u40 40) u104 104),Z2661,Z2661⟩,⟨Z3501,Z7689,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1051,Z5311,Z1051,Z1051⟩,⟨Z2133,Z6500,Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R Z7249 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R (R Z4270 u32 32) u96 96),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨Z1287,(R Z5669 u100 100),Z1287,Z1287⟩,⟨Z2339,(R (R Z6750 u82 82) u88 88),Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R Z7442 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4853 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,Z5990,Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z7040 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),Z7585,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5116 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1809,(R Z6230 u82 82),Z1809,Z1809⟩,⟨Z2691,(R (R Z7145 u40 40) u104 104),Z2691,Z2691⟩,⟨Z3578,(R (R (R Z7716 u40 40) u104 104) u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3861,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1081,(R (R Z5372 u32 32) u96 96),Z1081,Z1081⟩,⟨(R u108 Z2163 108),(R (R Z6574 u40 40) u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3008,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4428 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1304 26),(R (R Z5734 u32 32) u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u38 Z2359 38),(R Z6791 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3195,(R Z7490 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z704,(R Z4920 u76 76),Z704,Z704⟩,⟨Z1500,Z6110,Z1500,Z1500⟩,⟨Z2541,(R Z7080 u118 118),Z2541,Z2541⟩,⟨Z3352,Z7634,Z3352,Z3352⟩⟩,⟨⟨Z950,Z5175,Z950,Z950⟩,⟨(R u38 Z1873 38),Z6306,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2745 113),Z7171,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3651,(R (R Z7751 u40 40) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,Z7793,(R u65 Z30 65)⟩,⟨Z979,(R (R (R Z5258 u32 32) u96 96) u100 100),Z979,Z979⟩,⟨(R Z2002 u40 40),Z6408,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z7211 u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z276 70),(R Z3976 u76 76),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1179 u88 88),(R (R Z5457 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3062 127),Z7333,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,(R (R Z4543 u32 32) u96 96),Z512,Z512⟩,⟨Z1382,(R Z5772 u100 100),Z1382,Z1382⟩,⟨(R Z2395 u102 102),(R (R Z6832 u40 40) u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3228 u118 118),(R Z7525 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6166,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7105 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,Z7663,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u65 Z70 65)⟩,⟨Z1016,Z5288,Z1016,Z1016⟩,⟨Z2109,Z6458,Z2109,Z2109⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4096 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1207 u32 32),(R (R Z5606 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6735,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3109 108),(R (R Z7382 u40 40) u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4788 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u26 Z1410 26),Z5959,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6863 u40 40) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z7563 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,(R Z5053 u76 76),Z758,Z758⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6200 u82 82),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2667,Z7128,Z2667,Z2667⟩,⟨Z3536,Z7694,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3827,Z146,Z146⟩,⟨Z1058,Z5326,Z1058,Z1058⟩,⟨Z2141,Z6532,Z2141,Z2141⟩,⟨Z2965,(R Z7254 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z379 u6 6) u40 40),Z4284,(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨(R u26 Z1292 26),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2345,(R Z6754 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R Z7451 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4857 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,Z5998,Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z7044 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),Z7596,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5141 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1814 u100 100),Z6248,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),Z7151,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3593,(R Z7728 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3866,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1089,(R Z5381 u100 100),Z1089,Z1089⟩,⟨Z2167,Z6586,Z2167,Z2167⟩,⟨(R Z3015 u90 90),(R Z7279 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1308 26),(R (R Z5738 u32 32) u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u38 Z2363 38),(R Z6802 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3199,(R Z7501 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4927 u76 76) u100 100),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1509,Z6120,Z1509,Z1509⟩,⟨(R u49 Z2545 49),(R Z7085 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,Z7639,Z3392,Z3392⟩⟩,⟨⟨Z960,Z5188,Z960,Z960⟩,⟨(R Z1919 u102 102),(R Z6350 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2768,(R Z7176 u82 82),Z2768,Z2768⟩,⟨Z3660,Z7758,Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38299 ok38299)
