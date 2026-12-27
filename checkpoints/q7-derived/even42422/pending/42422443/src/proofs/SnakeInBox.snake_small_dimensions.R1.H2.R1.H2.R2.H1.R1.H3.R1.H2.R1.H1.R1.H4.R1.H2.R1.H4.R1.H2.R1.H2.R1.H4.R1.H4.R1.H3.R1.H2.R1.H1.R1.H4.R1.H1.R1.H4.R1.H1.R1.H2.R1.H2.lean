import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 9002902897670079692812) (lf 57349)) (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33539064438813) (lf 102258876825640) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908965) (lf 122604942393356) (lf 1908965) (lf 1908965))) (node (node (lf 9740061028098481635332) (lf 3408215) (lf 9003001981259928535060) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 819734301314039824) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 927836086473424940) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554573095084) (lf 1098969576328912934) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 5435957261) (lf 107212048007184) (lf 909818389563260966) (lf 5435957261)) (node (lf 1369155863667081232) (lf 810731500105793560) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 7852499027) (lf 8265069186607118663734) (lf 7852499027) (lf 7852499027)) (node (lf 16577880279) (lf 1004423676739420234) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 981891932693938220) (lf 108857020432444) (lf 10330428896601853558792)) (node (lf 135802102669491) (lf 819740898383806492) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321693) (lf 1117015860944044108) (lf 6510321693) (lf 6510321693)) (node (lf 2105595) (lf 891787498379329544) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1335435) (lf 3506487) (lf 7453223277486374420500) (lf 1335435)) (node (lf 6509830173) (lf 6862873421732043227152) (lf 6509830173) (lf 6509830173)) (node (lf 4362575929) (lf 117653516156968) (lf 4362575929) (lf 4362575929)) (node (lf 15638257863) (lf 81370236289044) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403029131) (lf 3162467) (lf 801730898994544676) (lf 10403029131)) (node (lf 7046766601) (lf 1116971880478769168) (lf 7046766601) (lf 7046766601)) (node (lf 51132458639373) (lf 9150666019036560490540) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132323209296) (lf 1004418177570586674) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013707411) (lf 107212584583192) (lf 9002893906963499352106) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 927825091357147160) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134471) (lf 1116994970222952506) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 1044957723861254236) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 981891933365026870) (lf 891820483728162884) (lf 1269787)) (node (lf 35737953558569) (lf 963856087936237596) (lf 35737953558569) (lf 35737953558569)) (node (lf 138553499295900) (lf 8855419057754612645974) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034801) (lf 8117234002149041668108) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 828743699323617300) (lf 9463472261)) (node (lf 352291) (lf 8264843985735028801552) (lf 352291) (lf 352291)) (node (lf 12027664488512300269574) (lf 1080987063388209192) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860028456) (lf 1099000914557960212) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 7453367401470543560740) (lf 81000833945388945089052676)) (node (lf 3020251149) (lf 9150666003643397701648) (lf 3020251149) (lf 3020251149)) (node (lf 1071978770998018190) (lf 1080962874132135988) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 122609103093820) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190675) (lf 878304192388087836) (lf 9003056040948131495986) (lf 99516071190675)) (node (lf 64325524332597) (lf 8855446045267516456984) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 963883575726948416) (lf 51133398278219) (lf 51133398278219)) (node (lf 114248065300118170422165562) (lf 7748299118475156291592) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 33537319477261) (lf 113262784528448) (lf 9003056050843736145988) (lf 33537319477261)) (node (lf 94300641436780481642561560) (lf 9298167905236374257692) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 17248821469) (lf 738665112055087112) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 747674509326467084) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 8117450179329202356244) (lf 4765048839)) (node (lf 810742502000967812) (lf 1134986279256391696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613961) (lf 7896026213243641315372) (lf 1613961) (lf 1613961)) (node (lf 16040943819) (lf 945846088077295652) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907278172292) (lf 3539325) (lf 8560280132286187012132) (lf 774704907278172292)) (node (lf 11409866894) (lf 963853888912687128) (lf 11409866894) (lf 11409866894)) (node (lf 12396716473473078755344) (lf 8855401024664405458996) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 136905641205941) (lf 1044942872669577284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838659591) (lf 13086752808) (lf 945857082321141816) (lf 5838659591)) (node (lf 134702591025301) (lf 6715389547731715719196) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675162) (lf 1135043453861691456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 8560036922513145774088) (lf 16980599029) (lf 16980599029))) (node (node (lf 121506572181645) (lf 136352529055820) (lf 9002956974950468698186) (lf 121506572181645)) (node (lf 102816351084699) (lf 837768490630152232) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 666609717040283660) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 882782497342455820) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 548869) (lf 3244331) (lf 9002920912068589207564) (lf 548869)) (node (lf 1826977) (lf 1080987066810892384) (lf 1826977) (lf 1826977)) (node (lf 35738221977629) (lf 1008908577555300392) (lf 35738221977629) (lf 35738221977629)) (node (lf 2007269) (lf 1004423672578670604) (lf 2007269) (lf 2007269))) (node (node (lf 10268778631) (lf 3391835) (lf 7231871364596804927524) (lf 10268778631)) (node (lf 7046766631) (lf 9150422809263519252496) (lf 7046766631) (lf 7046766631)) (node (lf 1053955576127045770) (lf 1080958476085723180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 882798991828877354) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 981874338628845584) (lf 1098969576328790054) (lf 88520417976457)) (node (lf 92487031319405306755432466) (lf 9150395792063801491480) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852417045) (lf 8265123229802647207990) (lf 7852417045) (lf 7852417045)) (node (lf 16577650871) (lf 1099000918181838922) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 1116999921515298860) (lf 1044946171204288572) (lf 10268893333)) (node (lf 135801968418983) (lf 837755297698627612) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 1135043453861691468) (lf 8389369933) (lf 8389369933)) (node (lf 2056439) (lf 1098953083654373384) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 8560027921910960783380) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 8855121781696298680336) (lf 4362346513) (lf 4362346513)) (node (lf 581699) (lf 136347495530536) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 891794096455729172) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624270987) (lf 3342691) (lf 828752496758816804) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 8855364976076177129488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 8855256909476329340980) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 122607895019576) (lf 1990771) (lf 1990771))) (node (node (lf 12013756563) (lf 89620398833688) (lf 1098971775352045610) (lf 12013756563)) (node (lf 33538930286643) (lf 1116976278525280280) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430036119) (lf 8265105217603160948794) (lf 14430036119) (lf 14430036119)) (node (lf 16712114409) (lf 1099005867393450088) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361555) (lf 1135014320695902262) (lf 7748542345840383574084) (lf 10537361555)) (node (lf 66524279136297) (lf 1116978477548535836) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 9150593984532266614870) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 6789140486433576091660) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 828743700665794580) (lf 10000375941)) (node (lf 1400995) (lf 774698303698042896) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 1135039055815114792) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803301) (lf 90164181827620) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000834017453136398098436) (lf 3449251) (lf 8560172045895129923620) (lf 81000834017453136398098436)) (node (lf 4094009357) (lf 6715317487938654404632) (lf 4094009357) (lf 4094009357)) (node (lf 44535523155985) (lf 963869282075770932) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121131123) (lf 122610311200828) (lf 8121131123) (lf 8121131123))) (node (node (lf 99516071190661) (lf 963877533110681628) (lf 945857082320977976) (lf 99516071190661)) (node (lf 33538661720085) (lf 819740897712603164) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357895706) (lf 981902372551442496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 6272631650169745866760) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 123156241842240) (lf 945864778902536262) (lf 51131384569869)) (node (lf 136901614280857) (lf 819749693805658152) (lf 136901614280857) (lf 136901614280857)) (node (lf 876647) (lf 882780300131205128) (lf 876647) (lf 876647)) (node (lf 3449251) (lf 7231889365801174908940) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 909808493958610964) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 7600833256674315042832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 837764092986343468) (lf 1663051) (lf 1663051)) (node (lf 16980517099) (lf 1044925280483532836) (lf 16980517099) (lf 16980517099))) (node (node (lf 9731956875) (lf 3506559) (lf 7231952430489609371686) (lf 9731956875)) (node (lf 130853293572238) (lf 1134990677302902808) (lf 130853293572238) (lf 130853293572238)) (node (lf 63228026216531) (lf 9150593965840568942644) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863540) (lf 909835982755938374) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282175639) (lf 117660831105064) (lf 8117513249515194957880) (lf 12282175639)) (node (lf 1098979476296319124) (lf 7600833263271384809500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510321755) (lf 1080977167783411788) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719069) (lf 828737103596027912) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084556) (lf 1008919577168183374) (lf 1098993765584617552) (lf 990879889489084556)) (node (lf 102816283967642) (lf 1008905279020367912) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925283) (lf 1004393985764278284) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 945832893065166860) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1098955282677628940) (lf 1138821)) (node (lf 1237135) (lf 1117024662070427760) (lf 1237135) (lf 1237135)) (node (lf 68723839311901) (lf 113254932676648) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 1099000914021089292) (lf 16443547813) (lf 16443547813))) (node (node (lf 684626317392527492) (lf 3318163) (lf 8560036937906308562980) (lf 684626317392527492)) (node (lf 3825541157) (lf 1080943082922835984) (lf 3825541157) (lf 3825541157)) (node (lf 51132727140427) (lf 8265069181109560524844) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958123) (lf 1004423674591936554) (lf 1958123) (lf 1958123))) (node (node (lf 87970662170764) (lf 1080943082922598416) (lf 828755795293700138) (lf 87970662170764)) (node (lf 102816485367955) (lf 9150404799263056248856) (lf 102816485367955) (lf 102816485367955)) (node (lf 7852302357) (lf 927843783054721082) (lf 7852302357) (lf 7852302357)) (node (lf 13872528070710259515496) (lf 990907373118521426) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805780629) (lf 927848737702264884) (lf 127550328799292) (lf 10805780629)) (node (lf 1107986675685277846) (lf 9297996768450533867548) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218715) (lf 9298122896727891165262) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 9003001974662858768392) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 7748380189865518874644) (lf 2483101701)) (node (lf 10805813393) (lf 6641530507245635469328) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 1080977167783411752) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 122605479264276) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 882795691481989156) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 8265105194513416765456) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 8264979113515059462196) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 122607895183416) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 963877532842246168) (lf 9002839868166017318962) (lf 1220629)) (node (lf 33538661834789) (lf 8855364980474223640600) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101255833) (lf 9298276008120105762874) (lf 15101255833) (lf 15101255833)) (node (lf 141303956185273) (lf 6789032397843495747592) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 990899676335702084) (lf 12550627475)) (node (lf 66524816023605) (lf 8855364982673246896156) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 9150593986731289870426) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 7453223273088327909388) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 9002839851673342902292) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 79169132494864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 810742496027377708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 1004410480049553444) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 86321394720901) (lf 3187075) (lf 8560199067492894195748) (lf 86321394720901)) (node (lf 11611234469) (lf 8855139800492854706200) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192781) (lf 1116991671688069172) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131061) (lf 1004411581708681284) (lf 8121131061) (lf 8121131061))) (node (node (lf 810733705035423890) (lf 1116999920441557020) (lf 7453367412465659838520) (lf 810733705035423890)) (node (lf 101716973740197) (lf 927827290380107804) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003542139083) (lf 1135024762163740736) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 738665111048454152) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 136352529055808) (lf 8117513257211776352326) (lf 85837127663780156267462668)) (node (lf 136351858475160) (lf 927836086473162792) (lf 136351858475160) (lf 136351858475160)) (node (lf 106994141370981130044981282) (lf 1004413776705437704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 7231952416195958210572) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3244369) (lf 945837291111841812) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 6862999522521609830416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50032947060747) (lf 9297996777246626889772) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175112365) (lf 1004400584578973734) (lf 16175112365) (lf 16175112365))) (node (node (lf 1171595) (lf 878287698908119056) (lf 91264834306086) (lf 1171595)) (node (lf 4362444817) (lf 774702703086764056) (lf 4362444817) (lf 4362444817)) (node (lf 133605092909203) (lf 9298276004821570879540) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 1004423676470984774) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 131954482479144) (lf 9003056044246666379320) (lf 12282159239)) (node (lf 31339772796967) (lf 9297933718055750565916) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869901) (lf 1008923970718318668) (lf 6241869901) (lf 6241869901)) (node (lf 1056879) (lf 9002839845076273135624) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 1117005970372755534) (lf 8560280157574954451026) (lf 270359)) (node (lf 1126002723126591642) (lf 837769590141796392) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8929278100447367282850) (lf 76972189777932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 7305793435686459179020) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 6567779561946705330196) (lf 1138823)) (node (lf 1318945) (lf 684626310882066448) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 131948912050216) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 1004396185324437524) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3473761) (lf 7453250307880231714852) (lf 2885787659)) (node (lf 57728185999397) (lf 963849490866470928) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458688525) (lf 8855401020266358947884) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 122607492366386) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 1116999919636250640) (lf 93463857561642) (lf 5570207763)) (node (lf 133603213631667) (lf 1008889885857677336) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426780905495) (lf 1116994970222854202) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130805) (lf 1098993765584617535) (lf 16712130805) (lf 16712130805))) (node (node (lf 10805780617) (lf 107214598045750) (lf 1098993765584617532) (lf 10805780617)) (node (lf 35737953558581) (lf 1080949679992602652) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553499295962) (lf 9298167932724164952142) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067577) (lf 666609714691473420) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 801722101559345172) (lf 4630618117)) (node (lf 15100813457) (lf 702640711807500304) (lf 15100813457) (lf 15100813457)) (node (lf 11953940561512599404548) (lf 1080981565829988392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196226605860044900) (lf 1004423673115541524) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 42333143965709) (lf 3457393) (lf 945846087204700196) (lf 42333143965709)) (node (lf 8633913990596238000266) (lf 8855419019271705673744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405532717255) (lf 98961147297844) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 107758515421244) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946361877) (lf 1135014318682636312) (lf 882803388868755506) (lf 1946361877)) (node (lf 64324987412517) (lf 9150548914451132366872) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843353) (lf 123151745384512) (lf 1843353) (lf 1843353)) (node (lf 2056315) (lf 8559919828922833928200) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 1116999922454822970) (lf 8560235113882099269700) (lf 14698373275)) (node (lf 35737953443865) (lf 9150548916650155622428) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600452128) (lf 630578720997998600) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1157563659344281824) (lf 9002749775282748817420) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1006706695) (lf 3195211) (lf 1098959680723976212) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 981863889644093456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1908935) (lf 8855247897879028072492) (lf 1908935) (lf 1908935)) (node (lf 1958123) (lf 1004413778584485924) (lf 1958123) (lf 1958123))) (node (node (lf 6346382602072256233604) (lf 3391869) (lf 1044925280483409956) (lf 6346382602072256233604)) (node (lf 11476983951) (lf 819738698689347608) (lf 11476983951) (lf 11476983951)) (node (lf 12396716473473078771788) (lf 8855364995867386429492) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 136905641320629) (lf 945863680263340100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 107214463729704) (lf 8560172056890246201400) (lf 1237015)) (node (lf 134702322573477) (lf 1080949679992406044) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410684874907) (lf 1117015860944044096) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 6789149491433807593480) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121506572230797) (lf 119859854393420) (lf 990902974870585418) (lf 121506572230797)) (node (lf 32439015923739) (lf 1080958476085461032) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 1004423672310235144) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 7748461250260765179916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 8117513229723985657876) (lf 22541666230281)) (node (lf 127005875298439) (lf 8264952072126085890064) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291233317385855918146) (lf 1008900880973955116) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135039063198040236) (lf 1004411579695415334) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 1695887) (lf 837759150552727568) (lf 7748515307749944885286) (lf 1695887)) (node (lf 7583834153) (lf 8855211858086892765208) (lf 7583834153) (lf 7583834153)) (node (lf 1089988771729391762) (lf 1080963973643763766) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 122609103142986) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 878304193461829676) (lf 945863679390810172) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 8264952078723155656732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 1008926169741606988) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007711) (lf 1044909887320457224) (lf 1007711) (lf 1007711))) (node (node (lf 221199) (lf 1008923977362178134) (lf 221199) (lf 221199)) (node (lf 68723839311931) (lf 1008906378532012072) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258149) (lf 891789698409218060) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 8117450174931155845132) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 909804095912099852) (lf 90117)) (node (lf 1319067) (lf 1080983770423492698) (lf 1319067) (lf 1319067)) (node (lf 68723570860077) (lf 102259682132008) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 945832893937762316) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098951421958) (lf 3424599) (lf 9003056024455457079316) (lf 9740061028098951421958)) (node (lf 57727112241189) (lf 819734302119346192) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 963864884029259820) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 1099000915765919782) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 927831143100301328) (lf 8560199068592405823526) (lf 5435957257)) (node (lf 1466419) (lf 810731500911099928) (lf 1466419) (lf 1466419)) (node (lf 6241804309) (lf 8043744286519220420662) (lf 6241804309) (lf 6241804309)) (node (lf 16577880247) (lf 1044946171204460618) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 1008900885470511148) (lf 1044943972181000252) (lf 10330428900450345598984)) (node (lf 101717107859607) (lf 819740899189112860) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057741) (lf 1135030259721961548) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105591) (lf 945830694042075144) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1597579) (lf 3522871) (lf 738671708118220820) (lf 1597579)) (node (lf 2214797329) (lf 684626312492679184) (lf 2214797329) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 119852807847976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 122605479100436) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476770955) (lf 3195235) (lf 9002812838871671652388) (lf 11476770955)) (node (lf 57728185999369) (lf 7896134284241535614992) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249052440094493458500) (lf 9298276000423524368428) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175194345) (lf 1004423675128807474) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161191059) (lf 878301993096364056) (lf 8117459198623085019178) (lf 14161191059)) (node (lf 8929061900174174208146) (lf 963853888912982040) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16577650899) (lf 1135009369000869946) (lf 16577650899) (lf 16577650899)) (node (lf 141303956283625) (lf 1098999263142862940) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 1008913531129298998) (lf 7748524331441874059332) (lf 3959660571)) (node (lf 35737953558553) (lf 981870486714155036) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 9150566962934502342742) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 9002677717688710758412) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 7231952420594004721684) (lf 10000343173)) (node (lf 417827) (lf 8855139796094808195088) (lf 417827) (lf 417827)) (node (lf 12027736546106338197510) (lf 1117015860944044072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803303) (lf 1004393987374891044) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 882795692287361060) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 9298239956233342550032) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 1116991671687970868) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 115455096930364) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 107212853215260) (lf 882806686598266936) (lf 99516339626131)) (node (lf 31339638464533) (lf 9150666008041444212760) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626072694859) (lf 1008919572671742016) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599027) (lf 8117233999950018412552) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 117658683621440) (lf 909835981749305414) (lf 33537050976269)) (node (lf 101717107974297) (lf 9298239962830412316700) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101304993) (lf 1004392885984198664) (lf 15101304993) (lf 15101304993)) (node (lf 3227907) (lf 8560036924712169029644) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 8560172037099036901396) (lf 9597689991)) (node (lf 1026919682631049378) (lf 6641602564839673528336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15637979273) (lf 8264961094718503436332) (lf 15637979273) (lf 15637979273)) (node (lf 16846250187) (lf 1004418176631062564) (lf 16846250187) (lf 16846250187))) (node (node (lf 774704907479523460) (lf 3359103) (lf 9003001990056021557284) (lf 774704907479523460)) (node (lf 15973302438) (lf 1008889885857480728) (lf 15973302438) (lf 15973302438)) (node (lf 1728595) (lf 8265123228703135580212) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 1044957722250641476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 13086851112) (lf 990893079265935416) (lf 5838921751)) (node (lf 134702322458773) (lf 6862963500321660567580) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029609626) (lf 963883575726948428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 765686707470549000) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 720662262378037388) (lf 138551552344140) (lf 9003002010946742485066) (lf 720662262378037388)) (node (lf 138001260109995) (lf 98960341893160) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 1004384090159480844) (lf 1892515) (lf 1892515)) (node (lf 3408153) (lf 891789696731414540) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 90119) (lf 3457325) (lf 945832893065330700) (lf 90119)) (node (lf 1269911) (lf 1080987068958376032) (lf 1269911) (lf 1269911)) (node (lf 68723839311925) (lf 1080966172666970152) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876165) (lf 1044912086343999500) (lf 1876165) (lf 1876165))) (node (node (lf 9731907717) (lf 3440987) (lf 7453232293481722200100) (lf 9731907717)) (node (lf 31338833174537) (lf 9297996761853464100880) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 1116987273641558060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194319) (lf 1004410480452206634) (lf 16175194319) (lf 16175194319))) (node (node (lf 720655664502898824) (lf 981891930814890000) (lf 9002956955159259398182) (lf 720655664502898824)) (node (lf 102816619602099) (lf 819738699360550936) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852499013) (lf 9150593966940080570422) (lf 7852499013) (lf 7852499013)) (node (lf 9150697582724241866934) (lf 122609640030288) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893321) (lf 98966985769012) (lf 1098989367538040892) (lf 10268893321)) (node (lf 135801968418967) (lf 8264979100320919928860) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241755165) (lf 8043744299713359953998) (lf 6241755165) (lf 6241755165)) (node (lf 2056431) (lf 8117513223126915891208) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3440955) (lf 9002749779680795328532) (lf 1089541)) (node (lf 6509830161) (lf 9150269686876188377104) (lf 6509830161) (lf 6509830161)) (node (lf 614467) (lf 138546787221544) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1004411578487455764) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3178857) (lf 8117396144929766834212) (lf 11476885643)) (node (lf 12550774955) (lf 9150512881256066826256) (lf 12550774955) (lf 12550774955)) (node (lf 44535523139655) (lf 9150404814656219037748) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 882806688410271800) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161240211) (lf 107212584878104) (lf 828760191998033970) (lf 14161240211)) (node (lf 31339638579237) (lf 7896134288639582126104) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 8855446063959214129210) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641238713) (lf 5460866824533992112136) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361547) (lf 107214866481210) (lf 8117477227315245695044) (lf 10537361547)) (node (lf 66524279136281) (lf 1134992876326453276) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 9298167937122211463254) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 738667308729532428) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 7748461254658811691028) (lf 11074117765)) (node (lf 1466531) (lf 810727101253877776) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 1135043453861691432) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 90166329311268) (lf 16175145189) (lf 16175145189))) (node (node (lf 86321394720907) (lf 3506553) (lf 9002893903664964468772) (lf 86321394720907)) (node (lf 33538124849165) (lf 6862891440528599253016) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 981883680853688372) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 134148203995196) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516339626117) (lf 981891931620196380) (lf 990893079265771576) (lf 99516339626117)) (node (lf 64325524299813) (lf 837755296490520604) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439179) (lf 1008923970718318656) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 6789140484234552836104) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 123158389325888) (lf 990900775847329862) (lf 85837127537679366701088780)) (node (lf 101717040857240) (lf 837764092583575592) (lf 101717040857240) (lf 101717040857240)) (node (lf 942183) (lf 1004410478170505224) (lf 942183) (lf 942183)) (node (lf 3383707) (lf 765688907835981836) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 7748542319452104507412) (lf 11208351879)) (node (lf 1368103) (lf 8264916043329066860560) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 837764093791649836) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175161517) (lf 1098968476817285156) (lf 16175161517) (lf 16175161517))) (node (node (lf 9731956871) (lf 13086851107) (lf 828753596270444582) (lf 9731956871)) (node (lf 4362444841) (lf 6641602569237720039448) (lf 4362444841) (lf 4362444841)) (node (lf 102158438020456222074355730) (lf 9298167918430513791028) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498612) (lf 1004413780866187334) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429659287) (lf 119859854393384) (lf 9002956965054864048184) (lf 14429659287)) (node (lf 1098977826827436180) (lf 8264916049926136627228) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332555817037) (lf 1117005965339246668) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249050845) (lf 7748461248061741924360) (lf 17249050845) (lf 17249050845))) (node (node (lf 990878240020267148) (lf 1008919579315667022) (lf 1044956066809086032) (lf 990878240020267148)) (node (lf 137451504287914) (lf 1080962874132037672) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990851) (lf 765688908842614796) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 990868890009960460) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 8117513225325939146764) (lf 1204357)) (node (lf 1826967) (lf 1135039060579942512) (lf 1826967) (lf 1826967)) (node (lf 33538661785629) (lf 117653516058664) (lf 33538661785629) (lf 33538661785629)) (node (lf 15369543845) (lf 738671709124853780) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3375457) (lf 765702100633337892) (lf 1138699)) (node (lf 2751766537) (lf 1116971880478670864) (lf 2751766537) (lf 2751766537)) (node (lf 44535388921869) (lf 8855364991469339918380) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 1044928579018416170) (lf 16040911055) (lf 16040911055))) (node (node (lf 87970662170760) (lf 1080953530431176720) (lf 882798990016872490) (lf 87970662170760)) (node (lf 133603213615283) (lf 837753097870065688) (lf 133603213615283) (lf 133603213615283)) (node (lf 1531287651155066948) (lf 963872580610555962) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 13872528070710259515448) (lf 1004423677276291154) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715094446217) (lf 981891933230809140) (lf 134148203872316) (lf 101715094446217)) (node (lf 1107986675685179542) (lf 85767007764508) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890977949) (lf 8265123242996786741326) (lf 123709890977949) (lf 123709890977949)) (node (lf 1958111) (lf 6051198665889813790732) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 9002758786880050085908) (lf 4630585349)) (node (lf 15100813469) (lf 6715317483540607893520) (lf 15100813469) (lf 15100813469)) (node (lf 1663171) (lf 1135020364117164072) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 945837291984273428) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3342697) (lf 891802890870947876) (lf 1155085)) (node (lf 129205167038635) (lf 8855401004873196158992) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 8855274923874838855732) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 1004418177973239864) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677893651) (lf 981891931351760920) (lf 97861904072754) (lf 1677893651)) (node (lf 33538661834773) (lf 8043744270026546003992) (lf 33538661834773) (lf 33538661834773)) (node (lf 2040023) (lf 113254932774976) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 630578718649188360) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111123) (lf 981891933633462330) (lf 1044942872669454404) (lf 14698111123)) (node (lf 31339638497305) (lf 8043744272225569259548) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827023) (lf 9298167939321234718810) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 738667310071709708) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 882786895388966932) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 79169937801232) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630405) (lf 7896017206044386557996) (lf 1630405) (lf 1630405)) (node (lf 1925227) (lf 891802892548751396) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3219847) (lf 9002920925262728740900) (lf 95117487743109)) (node (lf 11611234445) (lf 9150287705672744402968) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395921) (lf 1135006070465986612) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 909834883244310596) (lf 8389566517) (lf 8389566517))) (node (node (lf 810731505810817156) (lf 1135014318951071772) (lf 882806687403638840) (lf 810731505810817156)) (node (lf 101716973740181) (lf 963856087935942684) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 1008926169741606976) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 8117306057544056471560) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 138551552344128) (lf 9002956972751445442630) (lf 85837127663781805736230924)) (node (lf 136351858458776) (lf 963864884028997672) (lf 136351858458776) (lf 136351858458776)) (node (lf 1892581) (lf 945830694914506760) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 7305739392490930634764) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 990873288056635412) (lf 13356032135)) (node (lf 12282290311) (lf 810727102059282448) (lf 12282290311) (lf 12282290311)) (node (lf 58829979639883) (lf 94563100786732) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517037) (lf 1004403883113906214) (lf 16980517037) (lf 16980517037))) (node (node (lf 13892706443) (lf 107212047712272) (lf 1044926379994873894) (lf 13892706443)) (node (lf 7583834157) (lf 774702703892070424) (lf 7583834157) (lf 7583834157)) (node (lf 133605361344659) (lf 837769591349788726) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 1044943972181205062) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 136352529055784) (lf 891820483057057852) (lf 14429642887)) (node (lf 30239992635415) (lf 6862999529118679597084) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369947) (lf 1080981565829988428) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 882780298319200264) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 1135020368882270286) (lf 9003002015344788996178) (lf 270351)) (node (lf 35738222026805) (lf 100059853537320) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 122604942229516) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 7453367388276404027404) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 6789140490831622602772) (lf 1204359)) (node (lf 2214830105) (lf 6346364587667236257808) (lf 2214830105) (lf 2214830105)) (node (lf 532543) (lf 136347495432232) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 1004400583371014164) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3490145) (lf 765702101975515172) (lf 5033271307)) (node (lf 57727112224777) (lf 981863889644388368) (lf 57727112224777) (lf 57727112224777)) (node (lf 51132727140421) (lf 8855446056262632734764) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211049) (lf 882803389875388466) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570453523) (lf 1134996725959720976) (lf 1044928579018129450) (lf 5570453523)) (node (lf 133602945163411) (lf 1080947480969347096) (lf 133602945163411) (lf 133602945163411)) (node (lf 12617996332616565440534) (lf 1135009369000771642) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775554745) (lf 1098993765584724050) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416458905) (lf 107214598144054) (lf 1044956066809086012) (lf 12416458905)) (node (lf 31339772813353) (lf 1116978477548437532) (lf 31339772813353) (lf 31339772813353)) (node (lf 123160135155868) (lf 9150666037728258162766) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067569) (lf 7231790286609372577804) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 801722102901522452) (lf 2483200005)) (node (lf 1008894837687255184) (lf 7600761199080276983824) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 125357547602052) (lf 1117010363385823272) (lf 125357547602052) (lf 125357547602052)) (node (lf 13282160193960349040680) (lf 1044916484390510612) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 42334217707533) (lf 3482023) (lf 990882084149493796) (lf 42334217707533)) (node (lf 1417261) (lf 9298140877041540218896) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 927840484519837748) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 122608700391484) (lf 16577880275) (lf 16577880275))) (node (node (lf 3556974613) (lf 107212853018652) (lf 990889780731052082) (lf 3556974613)) (node (lf 64324987412501) (lf 9298122867041077215256) (lf 64324987412501) (lf 64324987412501)) (node (lf 2039961) (lf 131948912148544) (lf 2039961) (lf 2039961)) (node (lf 8389615707) (lf 6051198663690790535176) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 1135014320964337722) (lf 9002956971651933814852) (lf 8043618171440365453450)) (node (lf 66524816023593) (lf 8265123215508996046876) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 1004379691844468744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3162371) (lf 6789149493632830849036) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3244363) (lf 7453367392674450538516) (lf 1543577607)) (node (lf 99517413499013) (lf 1008885487810969616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630345) (lf 9150395803058917769260) (lf 1630345) (lf 1630345)) (node (lf 2056427) (lf 90165322702884) (lf 2056427) (lf 2056427))) (node (node (lf 702640716170477700) (lf 3416479) (lf 1098968476817162276) (lf 702640716170477700)) (node (lf 16040419495) (lf 83567179005976) (lf 16040419495) (lf 16040419495)) (node (lf 12396644407632502292496) (lf 9150512901047276126260) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 139104664576181) (lf 1004418178778546244) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3691192343) (lf 107214597963816) (lf 9002893914660080746552) (lf 3691192343)) (node (lf 134702322573461) (lf 1116978477548240924) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407790235) (lf 1135030259721961536) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 747672308961034248) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 123156241842252) (lf 1044946171204337738) (lf 88521223348365)) (node (lf 67623924949035) (lf 1116987273641295912) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 1044909887320743944) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 8117396131735627300876) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79790579942186610048679940) (lf 3424597) (lf 8560235087493820203028) (lf 79790579942186610048679940)) (node (lf 1035927981061849222) (lf 8855247882485865283600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 1080958476085624876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957100675244) (lf 1004413778718703654) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 1187857) (lf 89619861864464) (lf 8560172046994641551398) (lf 1187857)) (node (lf 7583637521) (lf 9150359763266782461976) (lf 7583637521) (lf 7583637521)) (node (lf 1089990970752647314) (lf 1116992771199598646) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 945866978798223434) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 107213926957100) (lf 990899676335603772) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 8855247889082935050268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1080983764853276748) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 7748515291257270468616) (lf 974959) (lf 974959))) (node (node (lf 778267) (lf 1080981571400237142) (lf 778267) (lf 778267)) (node (lf 33539064504365) (lf 1080963973643681832) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564549) (lf 1004411577950584844) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 9002893890470824935436) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 7748542315054057996300) (lf 155653)) (node (lf 1319063) (lf 1117012567442522202) (lf 1319063) (lf 1319063)) (node (lf 68723570860061) (lf 927843783054671912) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241477) (lf 1004418175020449804) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061028098951421956) (lf 3490135) (lf 6789149506826970382372) (lf 9740061028098951421956)) (node (lf 3825541159) (lf 9150404794865009737744) (lf 3825541159) (lf 3825541159)) (node (lf 1053962173398212802) (lf 981879282807177260) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211023) (lf 93462716710954) (lf 7584211023) (lf 7584211023))) (node (node (lf 82209907356971112272592904) (lf 927848735286345744) (lf 990883183661285414) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 7896017195049270280216) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852417093) (lf 8265105215404137693238) (lf 7852417093) (lf 7852417093)) (node (lf 16577781975) (lf 1044957722653294666) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 1008913530458210348) (lf 111056043720764) (lf 10330428900450345582600)) (node (lf 135802102669479) (lf 9150404801462079504412) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555702301) (lf 1117024657037197388) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105583) (lf 990866690986868744) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335443) (lf 3277113) (lf 7748371182666264117268) (lf 1335443)) (node (lf 4362346521) (lf 684626313297985552) (lf 4362346521) (lf 4362346521)) (node (lf 1597507) (lf 123151745384488) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 882786897200971796) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624254603) (lf 3228003) (lf 828752495416639524) (lf 13624254603)) (node (lf 1400875) (lf 8043708236831480463376) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458444) (lf 819754092523339828) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 17248952553) (lf 1098976173398679602) (lf 17248952553) (lf 17248952553))) (node (node (lf 12013723795) (lf 878304192119652376) (lf 945849385739747370) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 1008889885857775640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134423) (lf 8265069188806141919290) (lf 14430134423) (lf 14430134423)) (node (lf 17249018101) (lf 1099000919389798492) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 1080971125167358006) (lf 9002902928456405270596) (lf 6107144219)) (node (lf 66524816023607) (lf 1008892084881031196) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 9298140915524447191126) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 6125057699778824273932) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 7305739396888977145876) (lf 11074084997)) (node (lf 1351843) (lf 9150287701274697891856) (lf 1351843) (lf 1351843)) (node (lf 12027736550504384708614) (lf 1135030259721961512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 1004400584444756004) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017453136398098442) (lf 3408249) (lf 7748515306650433257508) (lf 81000834017453136398098442)) (node (lf 4094009381) (lf 702645107438092312) (lf 4094009381) (lf 4094009381)) (node (lf 53331750412365) (lf 1135006070465888308) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224480056519836713138) (lf 122609640030268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657349) (lf 107212853313564) (lf 891813885987225656) (lf 86321931657349)) (node (lf 64325255864357) (lf 774704900767809564) (lf 64325255864357) (lf 64325255864357)) (node (lf 104575551798932480008470554) (lf 1080977167783411776) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 9002677715489687502856) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 117660831105088) (lf 7748542346939895201862) (lf 51129237020685)) (node (lf 136901614297269) (lf 9298275991627431346204) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564941984) (lf 1004393985495842824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 6789167508031340363788) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 9002893894868871446548) (lf 10134560903)) (node (lf 1026915284114751620) (lf 774698305040252944) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1908873) (lf 9150404810258172526636) (lf 1908873) (lf 1908873)) (node (lf 16846250155) (lf 990882084351082532) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3383707) (lf 9003056033251550101540) (lf 1171471)) (node (lf 15973302414) (lf 1080947480969150488) (lf 15973302414) (lf 15973302414)) (node (lf 6107619411) (lf 8855419039062914973748) (lf 6107619411) (lf 6107619411)) (node (lf 1135043461982863588) (lf 1098986069003329604) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893331) (lf 113262784528424) (lf 1044936275599687736) (lf 10268893331)) (node (lf 828761849185206420) (lf 774704902110019612) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956382669815962) (lf 981897974504865868) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 828737102253850632) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117288054694580748428) (lf 963883583041880142) (lf 990907372917112912) (lf 8117288054694580748428)) (node (lf 138001260109979) (lf 98961147199528) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 738667311078342668) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 909804095509331980) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 990868890010124300) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1117015865977405536) (lf 1269903) (lf 1269903)) (node (lf 35738221912093) (lf 1135009369000722472) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876133) (lf 1044957718492545036) (lf 1876133) (lf 1876133))) (node (node (lf 10268778629) (lf 3473755) (lf 747687703466000420) (lf 10268778629)) (node (lf 57728185999399) (lf 79169937997840) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 1135001672419475500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 1004411579963850794) (lf 1974511) (lf 1974511))) (node (node (lf 720655664502898824) (lf 1008895936393117712) (lf 8560280133385698639910) (lf 720655664502898824)) (node (lf 100617462112403) (lf 819738700165857304) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241689621) (lf 9150666024534118629430) (lf 6241689621) (lf 6241689621)) (node (lf 2039929) (lf 122610311200848) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 107214463828020) (lf 115454224498748) (lf 12416393367)) (node (lf 828762948696850582) (lf 8855274910680699322396) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389369885) (lf 8265105228598277226574) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 9002956938666584981512) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3506491) (lf 7231871355800711905300) (lf 872488965)) (node (lf 6510092321) (lf 702640709391581200) (lf 6510092321) (lf 6510092321)) (node (lf 680003) (lf 963883575726948392) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 909808494965243924) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624369291) (lf 3211625) (lf 8560118002699601379364) (lf 13624369291)) (node (lf 11611234443) (lf 9298086833846011674640) (lf 11611234443) (lf 11611234443)) (node (lf 61028331806795) (lf 837768491032854580) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679219) (lf 1004410481391730744) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161436819) (lf 927848735823216664) (lf 828760193340211250) (lf 14161436819)) (node (lf 31339638579221) (lf 8043708241229526974488) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843415) (lf 9298167921729048674362) (lf 1843415) (lf 1843415)) (node (lf 16712114361) (lf 6051162634893771505672) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550643867) (lf 107214866579514) (lf 9002920942854914785348) (lf 12550643867)) (node (lf 35737953542185) (lf 7896134290838605381660) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 9298276023513268551766) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 7231862344203410636812) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 8117396136133673811988) (lf 13221601413)) (node (lf 1351717) (lf 819734300642836496) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 6862999537914772619308) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 122606552842276) (lf 16712016101) (lf 16712016101))) (node (node (lf 95117487743115) (lf 3539321) (lf 891802891542118436) (lf 95117487743115)) (node (lf 11068316684945203691532) (lf 702645109048705048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750412305) (lf 1008905279020564532) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867061) (lf 134155384815676) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6641530511650192507012) (lf 1008913529384468508) (lf 1044936275599523896) (lf 6641530511650192507012)) (node (lf 64325524299797) (lf 85766202261532) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 1080981565829988416) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 738665109706276872) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 131952334995520) (lf 1044943972181082182) (lf 85837127663781805736280084)) (node (lf 136351858475188) (lf 94562295316520) (lf 136351858475188) (lf 136351858475188)) (node (lf 843843) (lf 1004411577682149384) (lf 843843) (lf 843843)) (node (lf 3178761) (lf 9002776796880513089548) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3178833) (lf 8117477200926966628372) (lf 13355835527)) (node (lf 10847144912192706764834) (lf 8855211853688846254096) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 58829174317131) (lf 8264979109117012951084) (lf 58829174317131) (lf 58829174317131)) (node (lf 16980467885) (lf 1099000915631702052) (lf 16980467885) (lf 16980467885))) (node (node (lf 1187983) (lf 119859854393379) (lf 8560118003799113007142) (lf 1187983)) (node (lf 3020234769) (lf 6715389545532692463640) (lf 3020234769) (lf 3020234769)) (node (lf 133605361377491) (lf 9150666023434607001652) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 122608834707526) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159251) (lf 123158389325864) (lf 8560280143281303289912) (lf 12282159251)) (node (lf 1098979476296204436) (lf 8855211860285916020764) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 68725987057755) (lf 1135020364117164108) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549853) (lf 8117396129536604045320) (lf 16980549853) (lf 16980549853))) (node (node (lf 990879889489035404) (lf 1080977171206242382) (lf 1098999263142838352) (lf 990879889489035404)) (node (lf 137451504287898) (lf 1116991671687872552) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990819) (lf 801717705861644300) (lf 1990819) (lf 1990819)) (node (lf 3490077) (lf 1044912086343712780) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 9002956940865608237068) (lf 1335429)) (node (lf 1826959) (lf 1135043458626453624) (lf 1826959) (lf 1826959)) (node (lf 68723570810925) (lf 119852807749672) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 1004392886789505044) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3408225) (lf 7231889378995314442276) (lf 1006739467)) (node (lf 7046766629) (lf 1134986279256588304) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688581) (lf 9298086849239174463532) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958119) (lf 1098971775352168490) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 1080943082922860560) (lf 891806189405831210) (lf 1204243)) (node (lf 133602810945683) (lf 83567984508952) (lf 133602810945683) (lf 133602810945683)) (node (lf 1531287651155066900) (lf 1008908577555349562) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 13872528070710259417144) (lf 1044950569250971730) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876937) (lf 1080971125033140276) (lf 990907372917112892) (lf 10268876937)) (node (lf 1107986125593821334) (lf 927827290380304412) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766813) (lf 8855446074954330406990) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058960071049438) (lf 6272559594774731063308) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 765693304540315668) (lf 1409392645)) (node (lf 10805780625) (lf 6862891436130552741904) (lf 10805780625) (lf 10805780625)) (node (lf 1728707) (lf 981902372551442472) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 1004418175557320724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 15944059559947) (lf 3285391) (lf 909817289648865316) (lf 15944059559947)) (node (lf 12550758539) (lf 9150548910053085855760) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 9150422829054728552500) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 1004423675531460664) (lf 16846332147) (lf 16846332147))) (node (node (lf 3556941843) (lf 1080971123154092056) (lf 990889780730888242) (lf 3556941843)) (node (lf 64325524299827) (lf 8265105198911463276568) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761433) (lf 117653516156992) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 7231754255613330292744) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 1098986069003206724) (lf 12550627467)) (node (lf 66524279119913) (lf 8265105201110486532124) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 7748371178268217606156) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 81369229656084) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 927820693310341136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15637995717) (lf 8043591158634331406380) (lf 15637995717) (lf 15637995717)) (node (lf 8255266891) (lf 1004411579561197604) (lf 8255266891) (lf 8255266891))) (node (node (lf 95118293082253) (lf 3244411) (lf 945846087204864036) (lf 95118293082253)) (node (lf 11611185293) (lf 774702701744554008) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418129) (lf 8043708256622689763380) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187077582389300) (lf 1004413780731969604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 810733704834072708) (lf 94568939094056) (lf 7748515317645549535288) (lf 810733704834072708)) (node (lf 134702591025331) (lf 981870486713860124) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139035) (lf 1080983764853276736) (lf 138003542139035) (lf 138003542139035)) (node (lf 2072701) (lf 8560027915313891016712) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 113262784528460) (lf 9003002008747719229510) (lf 86322065875085)) (node (lf 1531963) (lf 981879282806915112) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1004418174752014344) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 7453313345080875483148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3342673) (lf 1044916484390387732) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 810727102864588816) (lf 15503646887) (lf 15503646887)) (node (lf 50033081278475) (lf 927836086473326636) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980418733) (lf 122606687060006) (lf 16980418733) (lf 16980418733))) (node (node (lf 1171591) (lf 774708755769425936) (lf 7453367402570055188518) (lf 1171591)) (node (lf 7583670289) (lf 7600833261072361553944) (lf 7583670289) (lf 7583670289)) (node (lf 1089990970954113218) (lf 100060658925622) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 1098987168514957382) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 138551552344104) (lf 909834881834975292) (lf 14429905047)) (node (lf 65424633258023) (lf 810733699129049116) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869853) (lf 1117010363385823308) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 74772159889416) (lf 1007735) (lf 1007735))) (node (node (lf 778273) (lf 981902379597906006) (lf 9003056058540317540434) (lf 778273)) (node (lf 35738222026797) (lf 100060658843688) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852597349) (lf 882782499154460684) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 882782498147827724) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 738671706776043540) (lf 1597575)) (node (lf 2214830097) (lf 6641512492847125954576) (lf 2214830097) (lf 2214830097)) (node (lf 516155) (lf 138546787123240) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 828743701672427540) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033517067) (lf 3514795) (lf 6789203550022498926628) (lf 5033517067)) (node (lf 3825541129) (lf 1008885487811264528) (lf 3825541129) (lf 3825541129)) (node (lf 44535388872717) (lf 9150593961442522431532) (lf 44535388872717) (lf 44535388872717)) (node (lf 8657969257) (lf 1004410480989077554) (lf 8657969257) (lf 8657969257))) (node (node (lf 10134659219) (lf 1135014318145765392) (lf 1098971775351881770) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 1116976278525181976) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104422856248672278) (lf 1008908577555447866) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 1099000918718709842) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416393353) (lf 927848737836482614) (lf 1098999263142838332) (lf 12416393353)) (node (lf 31339772813337) (lf 1134992876326354972) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232520860) (lf 9298239990318203011150) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 666609716033650700) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 8560090972305744085012) (lf 4630683653)) (node (lf 303139) (lf 7895909104260166680592) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 1008926169741606952) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 1044957719029415956) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 42334217805837) (lf 3506545) (lf 1044925280483246116) (lf 42334217805837)) (node (lf 3020251173) (lf 8855446040869469945872) (lf 3020251173) (lf 3020251173)) (node (lf 1071978770998051014) (lf 963869282075672628) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 122608834625596) (lf 16577880243) (lf 16577880243))) (node (node (lf 3557007381) (lf 878296495806578716) (lf 1044932977064804402) (lf 3557007381)) (node (lf 33538930286629) (lf 8265123213309972791320) (lf 33538930286629) (lf 33538930286629)) (node (lf 136354475983000) (lf 136347495530560) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389615675) (lf 6789068426640514777096) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 10939367488) (lf 8560280149878373056580) (lf 1286173)) (node (lf 66524816023577) (lf 9298140883638609985564) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 666607518017028104) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3187075) (lf 747674507984289804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 882786896194338836) (lf 2617319431)) (node (lf 125906229502117) (lf 1080943082922639376) (lf 125906229502117) (lf 125906229502117)) (node (lf 15637995657) (lf 9297969755648862617644) (lf 15637995657) (lf 15637995657)) (node (lf 1925323) (lf 90166329475108) (lf 1925323) (lf 1925323))) (node (node (lf 774698310208405636) (lf 3441021) (lf 8117513238520078680100) (lf 774698310208405636)) (node (lf 16040419471) (lf 83567984312344) (lf 16040419471) (lf 16040419471)) (node (lf 12396716465226540220432) (lf 8043744285419708792884) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 139104933028069) (lf 990899676537126980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 107214866432040) (lf 909828285167910968) (lf 5838675991)) (node (lf 101716973625493) (lf 1134992876326158364) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 1117024657037197376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 747672310303211528) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121506840682645) (lf 123158389325900) (lf 1098989367538090058) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 1135001672419213352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 1098953083654496264) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 8560117989505461846028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9739988966106397196292) (lf 3490133) (lf 9002956945263654748180) (lf 9739988966106397196292)) (node (lf 2751782949) (lf 9150395787665754980368) (lf 2751782949) (lf 2751782949)) (node (lf 99740291179273090748661770) (lf 1116987273641459756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 138554573144236) (lf 1004418176765280294) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1140957193) (lf 107212047908880) (lf 9002893904764476096550) (lf 1140957193)) (node (lf 7583834129) (lf 9297933715856727310360) (lf 7583834129) (lf 7583834129)) (node (lf 8929206034056095482002) (lf 1008906378532192310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1004418179181199434) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 107213927055404) (lf 1044942872669356092) (lf 10330320810210796666888)) (node (lf 101717107957927) (lf 9150395794262824747036) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321741) (lf 1135026961187029068) (lf 6510321741) (lf 6510321741)) (node (lf 974943) (lf 8117450172732132589576) (lf 974943) (lf 974943))) (node (node (lf 188431) (lf 1117010368419266646) (lf 188431) (lf 188431)) (node (lf 33539064504349) (lf 1116992771199516712) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852564517) (lf 909804096918732812) (lf 7852564517) (lf 7852564517)) (node (lf 3260709) (lf 891789697402585100) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 8117477196528920117260) (lf 286725)) (node (lf 1319055) (lf 1135026965952036954) (lf 1319055) (lf 1319055)) (node (lf 35738221977645) (lf 963872580610506792) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241445) (lf 990868890211549196) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731907719) (lf 3359067) (lf 747687702123823140) (lf 9731907719)) (node (lf 2751782921) (lf 837748699823554576) (lf 2751782921) (lf 2751782921)) (node (lf 981897982089117834) (lf 1008900880974053420) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194347) (lf 93464864194602) (lf 16175194347) (lf 16175194347))) (node (node (lf 79724190736521) (lf 963877532305375248) (lf 1044926379995037734) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 8855247886883911794712) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5570600981) (lf 8855401025763917086774) (lf 5570600981) (lf 5570600981)) (node (lf 16577781943) (lf 1098989367538212938) (lf 16577781943) (lf 16577781943))) (node (node (lf 84122774184073) (lf 1116987276527599660) (lf 990902974870536252) (lf 84122774184073)) (node (lf 100617327796375) (lf 837755296893321244) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 1135039055815114828) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 1044909887320621064) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8117306064141126238228) (lf 1597587)) (node (lf 6509830169) (lf 7600743184681767469072) (lf 6509830169) (lf 6509830169)) (node (lf 565315) (lf 131948912148520) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1004410478975811604) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3260771) (lf 7231952429390097743908) (lf 11476787339)) (node (lf 10994736873683535806474) (lf 8265069165716397735952) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12249052440094493409292) (lf 7896026217641687826484) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140753663541480) (lf 1099000916571226162) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161207443) (lf 107212584779800) (lf 990885382684540970) (lf 14161207443)) (node (lf 1482805) (lf 1080947480969445400) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 8043744288718243676218) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283577) (lf 1099005860212703327) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389979) (lf 1116999922186387510) (lf 909834882237677636) (lf 6107389979)) (node (lf 31339772715033) (lf 1080949679992700956) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 8855446079352376918102) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 6272631652368769122316) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 7453313349478921994260) (lf 13221568645)) (node (lf 1368227) (lf 9297861653864642740240) (lf 1368227) (lf 1368227)) (node (lf 14430101703) (lf 1117024657037197352) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 1004403882979688484) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017453136196747268) (lf 3424633) (lf 8117450188125295378468) (lf 81000834017453136196747268)) (node (lf 3020201997) (lf 6346382606463792283672) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434573) (lf 927840484519936052) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007157) (lf 120952655151164) (lf 2007157) (lf 2007157))) (node (node (lf 99516339658901) (lf 927848736091652124) (lf 101160438956088) (lf 99516339658901)) (node (lf 64325255864341) (lf 810733698323644444) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 1135020364117164096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 6125057697579801018376) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 119859854393408) (lf 8560199086184591867974) (lf 51131384569877)) (node (lf 136901614297241) (lf 810742494416699432) (lf 136901614297241) (lf 136901614297241)) (node (lf 843877) (lf 1004403881100640264) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 765688906493804556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 7748524305053594992660) (lf 11208302727)) (node (lf 1026919682161262724) (lf 774698305845559312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 127556637982856) (lf 9297978762848117375020) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 1004423674189283364) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301739535) (lf 3408255) (lf 828753594928267302) (lf 5301739535)) (node (lf 15973269646) (lf 1116976278524985368) (lf 15973269646) (lf 15973269646)) (node (lf 7718232147) (lf 8855446060660679245876) (lf 7718232147) (lf 7718232147)) (node (lf 9298276040563618513076) (lf 1099000917779185732) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10268893319) (lf 117658683621416) (lf 1098979471933440056) (lf 10268893319)) (node (lf 1098979476296319140) (lf 774704902915325980) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 1008919572671742028) (lf 1810525) (lf 1810525)) (node (lf 17249050869) (lf 7231952413996934955016) (lf 17249050869) (lf 17249050869))) (node (node (lf 990879889489084564) (lf 981897981551394894) (lf 1044950569250865232) (lf 990879889489084564)) (node (lf 138001260044443) (lf 963869282075574312) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 1004392886252634124) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 76971183144972) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 1044912086343876620) (lf 1106053)) (node (lf 1826971) (lf 1135030264486920288) (lf 1826971) (lf 1826971)) (node (lf 68723839311917) (lf 5100797992) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443547845) (lf 1098955282677751820) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268844169) (lf 3490139) (lf 8117315080136474017828) (lf 10268844169)) (node (lf 57727112241161) (lf 963849490866372624) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 8043708252224643252268) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 1004413778987139114) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724123619464) (lf 1008913528579162128) (lf 828755793951522858) (lf 79724123619464)) (node (lf 133602945179827) (lf 8855256894083166552088) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852498965) (lf 102259682181178) (lf 7852498965) (lf 7852498965)) (node (lf 66528306077753) (lf 134155384815696) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954912905) (lf 107214463926324) (lf 120952453726268) (lf 88520954912905)) (node (lf 1107986675685277862) (lf 9150422815860589019164) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718491165) (lf 9150548944137946316878) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023663) (lf 8560280116893024223240) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 747678907372978196) (lf 1409359877)) (node (lf 10805813401) (lf 6346382602065745772560) (lf 10805813401) (lf 10805813401)) (node (lf 1614019) (lf 1008919572671741992) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1004413777510744084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3228009) (lf 9002839860469435924516) (lf 13624500363)) (node (lf 15772000427) (lf 8043744265628499492880) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806791) (lf 837768491838160948) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255332435) (lf 1004411580903374904) (lf 8255332435) (lf 8255332435))) (node (node (lf 7748434236364146507923) (lf 963859940656201752) (lf 8117396152626348228658) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 8265069170114444247064) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711950551) (lf 9298239979323086733370) (lf 16711950551) (lf 16711950551)) (node (lf 17249018089) (lf 6124949611188743929864) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698127515) (lf 927848738104918074) (lf 945863679390908484) (lf 14698127515)) (node (lf 35737953542169) (lf 8265069172313467502620) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 8855446081551400173658) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 7305649320498383061004) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 8560117993903508357140) (lf 11074183301)) (node (lf 29140078370853) (lf 837748699420753936) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 810742495222071340) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 882795693293994020) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293049483) (lf 3162491) (lf 909817290051633188) (lf 95118293049483)) (node (lf 95119232770189) (lf 8264843990133075312664) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434513) (lf 1080962874132234292) (lf 62127843434513) (lf 62127843434513)) (node (lf 8121131109) (lf 891820484734795844) (lf 8121131109) (lf 8121131109))) (node (node (lf 702645114753925252) (lf 1080971123422527516) (lf 1098979471933276216) (lf 702645114753925252)) (node (lf 64324987297813) (lf 85767007567900) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439131) (lf 1117010363385823296) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 7231862342004387381256) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 131954482479168) (lf 1098987168514834502) (lf 85837127663781805736280076)) (node (lf 1116994424628740248) (lf 94563100622888) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 843811) (lf 909801897895477256) (lf 843811) (lf 843811)) (node (lf 3211529) (lf 828739301277106188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3211601) (lf 9002920916466635718676) (lf 11208417415)) (node (lf 10847144904496058220550) (lf 9150359758868735950864) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 58829979623499) (lf 8855274919476792344620) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517093) (lf 1004396186532397094) (lf 16980517093) (lf 16980517093))) (node (node (lf 13892722831) (lf 734172510832263184) (lf 882796790993616934) (lf 13892722831)) (node (lf 7583670313) (lf 6862963498122637312024) (lf 7583670313) (lf 7583670313)) (node (lf 120410953375891) (lf 9298239976024551850036) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748852) (lf 1004418178912763974) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429642899) (lf 131952334995496) (lf 9003002001051137835064) (lf 14429642899)) (node (lf 1499191) (lf 9150359765465805717532) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 981902372551442508) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975708) (lf 8560117987306438590472) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270363) (lf 1080977173353726030) (lf 1099005860212703312) (lf 270363)) (node (lf 137451504222362) (lf 1135006070465789992) (lf 137451504222362) (lf 137451504222362)) (node (lf 1597603) (lf 1004403881369075724) (lf 1597603) (lf 1597603)) (node (lf 3522845) (lf 1098955282677465100) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 9003001976861882023948) (lf 1597573)) (node (lf 999887088542466190) (lf 5756068777307456864272) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 68723570810909) (lf 123151745286184) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 1004393986301149204) (lf 7047274567) (lf 7047274567))) (node (node (lf 1812045835) (lf 3440993) (lf 7305676355290286866468) (lf 1812045835)) (node (lf 31338833158153) (lf 927820693310636048) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 8265105209906579554348) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958095) (lf 1004403883919212594) (lf 1958095) (lf 1958095))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 909820588183748650) (lf 3422724115)) (node (lf 102816619585683) (lf 927825091357048856) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 1080966172667019322) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1044957723190165586) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416393365) (lf 878304194132918326) (lf 1044950569250865212) (lf 12416393365)) (node (lf 1515577) (lf 1008892084880932892) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 9150593980134220103758) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 6789068428839538032652) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 6789203541226405904404) (lf 2483134469)) (node (lf 15100813465) (lf 702640711002193936) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 1008923970718318632) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 990873288258060308) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 24740957921293) (lf 3441009) (lf 90165322678308) (lf 24740957921293)) (node (lf 15772115115) (lf 8265123208911926280208) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 9297996781644673400884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 1099000916973879352) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004497941) (lf 1116999920173121560) (lf 1098976173398392882) (lf 29139004497941)) (node (lf 29140480991253) (lf 8855401009271242670104) (lf 29140480991253) (lf 29140480991253)) (node (lf 2040033) (lf 119852807848000) (lf 2040033) (lf 2040033)) (node (lf 9445854497302812360888) (lf 8117197971152999383048) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 1080971125435793466) (lf 8117513256112264724548) (lf 14698111115)) (node (lf 66524279119897) (lf 8855401011470265925660) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695248) (lf 9298240000213807661152) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17248952545) (lf 8560027917512914272268) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3162443) (lf 990873288056471572) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 963849490866176016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277897) (lf 8264952087519248678956) (lf 13356277897) (lf 13356277897)) (node (lf 7181262891) (lf 909817291058266148) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049477) (lf 3375485) (lf 990882084149657636) (lf 95118293049477)) (node (lf 95119165653132) (lf 810731499300388888) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192721) (lf 8265069185507607035956) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 122608700489796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 810733705035423876) (lf 107213926793256) (lf 8117450199120411656248) (lf 810733705035423876)) (node (lf 99517816152213) (lf 1008892084880736284) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003407855819) (lf 1080987063388209216) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 9002749773083725561864) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 117660831105100) (lf 945866977925791818) (lf 121506572230805)) (node (lf 33539064487979) (lf 1008900880973791272) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 990866691188293640) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 828739302619283468) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3162451) (lf 1098959680724140052) (lf 1122313)) (node (lf 15503515783) (lf 7600869285471334072336) (lf 15503515783) (lf 15503515783)) (node (lf 58829174300683) (lf 963864884029161516) (lf 58829174300683) (lf 58829174300683)) (node (lf 138554573144292) (lf 1004410480183771174) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 13892706439) (lf 819744752043212816) (lf 882796791798988838) (lf 13892706439)) (node (lf 4362412049) (lf 8264916047727113371672) (lf 4362412049) (lf 4362412049)) (node (lf 981902380672499858) (lf 1008906378532094006) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 1099000917913403462) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 878301994438541356) (lf 107757508788284) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 810733699934355484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 1135024762163740748) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 990866690986704904) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 1008923975214694486) (lf 9003056064037875679324) (lf 221207)) (node (lf 35738222026781) (lf 963870381587218472) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 1004410478438940684) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 7748515293456293724172) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 7231862348601457147924) (lf 1204363)) (node (lf 4362346525) (lf 6715299469142098378768) (lf 4362346525) (lf 4362346525)) (node (lf 516151) (lf 113254932774952) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 1004403881905946644) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3539297) (lf 801730897652367396) (lf 9597722763)) (node (lf 7046897705) (lf 1080943082922934288) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 9298167914032467279916) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584161873) (lf 1004411580500721714) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403094675) (lf 878287699444989976) (lf 882798990822244394) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 1134990677303099416) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12618104422856248573974) (lf 1080966172667117626) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 1044956066809110620) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6789122479188201341064) (lf 963877534855512118) (lf 1099005860212703292) (lf 6789122479188201341064)) (node (lf 66524279136309) (lf 927827290380402716) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297944732) (lf 8265123247394833252438) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 7748299120674179547148) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 9002812830075578630164) (lf 4630814725)) (node (lf 319523) (lf 8043483056850111528976) (lf 319523) (lf 319523)) (node (lf 12027736550504854511682) (lf 1080983764853276712) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044840) (lf 1098959680724262932) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 80999653353768227677749252) (lf 3277173) (lf 1098968476816998436) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 9298167898639304491024) (lf 4094009387) (lf 4094009387)) (node (lf 1071978770998050958) (lf 1008905279020466228) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 111057050353724) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321931657363) (lf 878301993364799516) (lf 1098976173398556722) (lf 86321931657363)) (node (lf 33538930286613) (lf 8855419023669752184856) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 138546787221568) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 7231790284410349322248) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237069837) (lf 13086851136) (lf 9003002007648207601732) (lf 51129237069837)) (node (lf 66524279021593) (lf 8855446047466539712540) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450596896) (lf 1004384089891045384) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195139) (lf 7231871351402665394188) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 7748515297854340235284) (lf 4764803079)) (node (lf 125906229436549) (lf 1116971880478474256) (lf 125906229436549) (lf 125906229436549)) (node (lf 1908933) (lf 819749694476828716) (lf 1908933) (lf 1908933)) (node (lf 1925291) (lf 122606553006116) (lf 1925291) (lf 1925291))) (node (node (lf 774704907479523466) (lf 3506557) (lf 9002956954059747770404) (lf 774704907479523466)) (node (lf 16040386703) (lf 927825091356852248) (lf 16040386703) (lf 16040386703)) (node (lf 12396716473473078771728) (lf 8265105214304626065460) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028021) (lf 1004423676336767044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838659603) (lf 10939269160) (lf 8117477220718175928376) (lf 5838659603)) (node (lf 134702591025317) (lf 6641602571436743295004) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191345281055680184474) (lf 1135039055815114816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824769596) (lf 8117315064743311228936) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121506840682637) (lf 131954482479180) (lf 8117513259410799607882) (lf 121506840682637)) (node (lf 94905178124558541550600218) (lf 819754091852234792) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1099000913752653832) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 9002839847275296391180) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740061023700435124228) (lf 3359063) (lf 8560280123490093989908) (lf 9740061023700435124228)) (node (lf 31338833174565) (lf 9297969740255699828752) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 1135001672419377196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554170441900) (lf 1004423674323501094) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 44531361882121) (lf 89619861962768) (lf 891803991053746214) (lf 44531361882121)) (node (lf 1369155862324903952) (lf 6715425574329711493144) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 6241804357) (lf 1116992771199696950) (lf 6241804357) (lf 6241804357)) (node (lf 16712130743) (lf 990902975072010314) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 927848737165393964) (lf 1098986069003108412) (lf 10330428900450345598996)) (node (lf 101717107957911) (lf 9297969746852769595420) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389402717) (lf 1080987063388209228) (lf 8389402717) (lf 8389402717)) (node (lf 115457138689183988937637950) (lf 9002893888271801679880) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778263) (lf 1135024766928781398) (lf 778263) (lf 778263)) (node (lf 68723570860085) (lf 1135007169977434152) (lf 68723570860085) (lf 68723570860085)) (node (lf 6778560549) (lf 1004413776973873164) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 8560181039900245147660) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p37379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1472995c7a30b024c5c994c221113e07343f7c83f0fdd4c9e0d3873f09ca151a992c08f264708d40cf53218e920faa690cd21218a407c28190c68b7f16942df531f8d121a1c2f8531d82d20e3298dc2210b0216943d185bb0e224c6644b88c79192231a98bc5a5044216042dd5315a62a4c5c56d83a515b14c5e1de83ab17e54c561df83a907762c2a989d31312420ef44b05313877e0eec49353119826139460a530f8c461942986c0670086024295ac61325692ff684091bf0a0e47ca27cc6c309f12c465fe8b10a2174c044a850fd8356033c0f15033a066442c28390fca617390478e85071dcd4c2682c91990a0e45fa27cc12d09f14c1e3d7926725be17c2982c97313a20ee449b53039fd23e642838fe0a60327441fb89b8a5ff10cc33385f0a5fb012c16a80e2a5f7178400e827aa5f3080c105819e99f70114033809097fb33ec1dc83a317f933ee60d83a719f54bde1048213033d4bd6029843a96232c4457383a116394bce96d822f0416079a978c12309f54bbe96f92e2a5db010c0a792eb80360242974c5b10b5a14f2973c32500520ad4972c1b507dd4b8e033827aa5c316bc2d884f4a5bf18ac3138794a5bb0aac1f5430784860c1a96dc22f033d4b6621a812309f14b5e3a483ec9a43348481284ff204d3486286850721b92ea669e8ba907ee3482933c7af24cd4b5621a84f8a5a7091430680e30cda17c2968c61700be18f404092cf91621f4e44887d2a59b259449683b9138140068009009095640428d2d1a5235a12ac8da52cb8e920fba964c1ad03d14b1e33380af05714b1611880d502214b0e2fb863ca5830b8c95fc6950d2217c295ec49f093a124c8d552bb8202040c7984caba41e4aec95e8ca5077a32aa95ec3a30756330a95dd20f16122bfc1d28b00a573090404e82a8908f224442352b78c26014c133426180960982134c04b04d14ad602980e2a5673e2c7c885051ef9485e3169216a56304f40e652af8c02188c93d44bf8b5a03bc25f52ad81da0442955c79f08454aa62d287a709ae16f28fec0d5019e47f40358028a53b09141b1929ca54f127407f8a9ca54b201c3fb52a3a4f61eb43ca52a1886216cc2d8845084cb08e4132471f8e3e1cc43ca42a7813a0a9a408c8d110214a7e122835d253b013c133529b81de0432432c5f10dae19da3e5d1b10bf647b23e4c5a510fe220c3e587c9112621942de81f3096d4a6609684fc86f3107c1bc407d806610e403e92978f9e210a94ac60701c54a4e0198438a52310c403680f908a14a3e1be9216a51b00a40b3831b07214a2e30382cf2513012c0715287814a121a942c5b102e600a40d48216a507135c2658a96a50316942de81cb24ff225493ec8db0fd549ee3a287430be10996076811281c7091413240df81be00440715279814a122290bc247242d49de301872b0ca149d60d28548a45716cc07c922aa4e7029424552718c02197433d410f81da043a937c83b1137227444d526d809248bc014526b8e7e069c1ee52698ea2499e3438794a4cb16bc3a98794a4c71b0c096832083db1acc2f886fb0dd507ae0f5820303d949861dc83a719e9497e2fc8256a4bb186c0308444a4b70a0492cc25524af01fc92ac7f90f9f234c3e7525380be05e404052518e921e523f0c87f11ca1f82927c29b04a9493614a82bd04a9492e11e834b05860962924c70902ea0e420c7c18f030e085a923c6a50d461e52922c6c10ea60c8a391c5fd069e096238bc7170e461e52921c15d0de649060c18715247f1f9c44e88caa47b1a34173523b883e056c37a837b0e2a206c47288c2a4731d1c2b041578c0e098a0a8c1570026054291bc71d0e5e1e5291ac4330cce02bc2445233a0b20d7c82052318ea20faa917c11f023a085a916c24506ba0982912c619000e18f4401d225100548ae34b84bea45316cc34b84c2a3fb07540ed80cf042e047412380db005207540ed91fca417092c1ad920aa44f05a41e1819e90af16cc25f48539122214a425c8d110ad1ef63de884a800f001c000861904dd489646888aa90c322ec4305223885e488a403c8d1100d21e60b582168f8b1f1443c400980120004456c61708851f063e088ac902f1f1440b484d8f822132402c8d31009488e307843aa44323444014815902a20264608808a43f0914134521d8c3218f23efc8990d0322ec3ef417382de05cc014467d8d02175433e416782e205b4014416582ce0594014521b8e8e06bc2b052198c021a9a90bc07304f5485641388e511ad484e1a9812106411bbe15682e48dd31bbc2eb86e8a42348441d88399075a2ff2908d21119f60e6c60d5211873e0ed45f9520fa41e48441db839f161548469078cfb073a2c72907c3b107320ebc588520d9fb603f47b6520b82421ae41905209840a082c0f4515fa412455c24b915ea41312642509150a403081c10681e8a13b0df41e74255847a0952197d09d065e48028ffd1ff24120ca419e90a0a41344cc19590b6865f0cbc85f832b226d427684e834106520cf4851520793b213944eb52058f02480e0d683ec865f0cbc1a2909ea403480484ed203066a0d2c84e5203a15e0cc48985201a14a44ac19c914ea3ff44b48548331228d47f60378216a3f7013421d4f9380920552795d1fb1e5600b40188f929e5747ec79d80371e5547ee017803500763cb28fcc22d0845) (ReplayFast.packedGroup 6 0x34c0668028a79b058c28f53cb8092036a9e4c0eb02254f1e07693c585560b929cec79b0b1e069439d846b0eba4e742a453c38eba1fbe3f788e0a78308e49dfc0ef02254ef60d38548a7770bac17b8c5b14fa4ee607692c4a76f05a41c953b5811e4d529d9c08f16114ec607784c10d4e117408953af8f3a160c993d32708894eb611985970b894df69be817ca757183413153a9835e158a9d3c1f9274b1a1425a53a3841a04329d0c73b0a914e7e22d8112a73b20c446f539b827207329ccc3df054a0b929cbc83b113616fa9cac64b0be14e4e07682e4a7230114133527fa4fe073a9c7c0ed26d94e369378444a717068c0e753778f564dda9c4c58519a14e1e0209385814a03829c1c1cf24fe11129c0c7470ac54dfe11c85c4a60b0114982537da4fa1f8a9bdc7e710754de60c48216a6ef0ee441f537585ee4ab453e5373834a1cec2728546a6e30be417b8ced14fa4dbe07682ab26db1a34172536b8d2e0b929b4c2f704ca29f29aec49721854cf644b88830a394cb69b293278eba4c5645f8894a62720ec44d933ea60f013c982c60704cd4bbe4538892a5cf1f1c44952af80c6019410b52ab8c021942949c20111514a0634584c0a4eb006404852678c024c3a456c73b1159497e2c39364a4b71a54328524d8d1a0b8a417c82f113d492e09686c3064548ee007801b02a947f61239306a3f3092c9734b11809247f2432c60910c923a6123935c91cf1bcc99648e5848e4bba213c221250101f6213807c91c700c492d48db848e4d1a2ddc7a30b7523661d5923a91ab0bac99e48d38b4e4c9a3a2c74524cd23469899304887710cc21d48cfa62a2c42464c247255d230620d92aa9177109c94942a78cae0a9a456c5a724e9227621488ac8e4700ec39148918bfa492a447c23d24bd16f62fc924c84a308f412842a984820aa223fc42b08fd11162d285bc887f10a421f437b88521112138c41f06f508fe11f827084db08fc136426f847e09ba23ec42b08f90dde20f837684af08f412b4253847a094a12cc23d04b10c261218308907f106c8fc44238836108a21cc427087111062148440888710a422144eb885a13aa2a2c5a70a8915262d38548896b16ac25a47f1907e1fc241ec83f107920be41f882e904720fc4114201913a080243ec89d10f91fb644e87ec90d322744344831913a223a3f3c89d0fcd203e418880e900320c440047dd90621f723eac8310fa90036448800c90e7224443947db91221f6a45cc8bb1171219e45d8866901722ec405487b919221ea441c8c9110522fe46d88d89113236c444485f91b6217a414c8db1051229e47288a68f8f23943e3488791ca221a43fc8e510fd218e4728862904f2394413481b91ca206a45ac8b5117d209645a8824914b23044524871918221c242dc8c110b52036460880c8fb323043ec486f91a621ba3a0c8d10e811fd646887f48f7723443dd487791a221da3bfc8e70efd22a6474877e914f238c3bf4741919e1d02452c8d50e81174645385d0914722942e848a1914617423fac8a10ba11fce45485d084031fcc10047f18fea08023e3c7f1040100363e3800c8f871f0c00647bf8f7e00323ddc7bb00191fae11085a50b7a225446d87eb0346073446c873d0eb6224c472882706760f729b3c05126950f7620e83dc87bf10741ef45478b4e151a28ec5a90a39146e2d4851a8a3f16a428f44b78b5612da23dc42b08f511e62158478a6cb16942dd45b78b4a16da2dcc5a50b714d462179350a69b16bc9a6533f845a4cfa91cc5af24714b8e12392e2a3f710bc8fd52f5885e4bd297fc24925fd4bc621a92f0a51f18b49474269848a09a2130c24504c14aa611592a8a573195c95c528788664a1a94cc6c3253149ce2199272a48b092c922526b883a49aa0abc24502ad49e62199278a4bb10a492e521b8b2a486a916c04f2459099e122826684c7091413144c38b66130a2aec5af0ab94d2e217843a891b10cc24644878866121a242c4330909484e1259212897b16cc25e44c18b66130227ac43509e909ee123827a8573092415c431d84960c72190c24b064113f621a84fc89ef10d427b452b8b6214aa192c24b06490c7e125831e8647092c191445188621142244c4330911122e219848a89f710d427d45658b5e15922b0c5af0ac1157e2d7855e8ac716bc2b145c58b5a17129a1c43126954bf61e39342a5f7183497e52e1886a4b82963c249258d17be2f792faa53b184494e52b7848a4ada931c24b24c5488e0289222829b010c975814ca6c71a34353536182fe4d7e44b87e591921f929aec27b0c4e0b929adc2e101ea03b4048454f8a9e085a442c89d1109207e464881ea6b30aac1f4535781da4d5611a8112a06706b40f1502da05a40ca9a9c62b0c461cda9a8c60b08754d3e334866f0be14d360db923885bf1e5416f8216a69701cc3168450a693092c3a4874306494d1e07a80f100514d1600b85d901c54d0e37f934182d20e4299fc5a50f5616ea941c4d125054cf617682ef152143e63d5858102724c5c93f9334a0631d1c2ca876e89f310d427c502da05a40c428890f8a05b1424282902ca67703b491e5339848a011497185d301c54cde1228623252a003c13d5335843e0fdc999c1a303994cc628491b6a65f144428491b8a65b1e8c2d4932709ca221c44488e511b6224c44085bb03e2)) (q (ReplayFast.packedGroup 6 0xef462f55298c220d8c90f55278bba19faa92c7d32a25548e2ee8676aa43182437285e50ced547e0908324aa3b48fc0bf551b8d3218eaa8cc65d24f1545e30495158eda1b92a60d4c117bd543e01f950f04ad544e02f8080879f05e41e755118d6e4b62a87c7f90f825322a86c05f02f60202a85c099018554263e0863aaa0f1ffc4238438aa0b16642a5852aaa0700c419c888eaa03501431d54ff965253e6a7c8cfea9fb004c9a554fb8a822e8aa7cc3a3075634f2a7bc4ab152d53d62fc9407111d53ce92a8080a9e3495412a4a1f943e0e9451154ef8cba49caa76c01901b5181630293668fb71ffc3ed80c6a9d7185c21f54e98a9649caa73c60f23f553963fe88b50da9538e0cb83d0a9c31adc37254df825a1b0c19254dd8cba19daa6dc003000a0aa440a8308a9b335741d58cf8a9af31f41d18c6484d3183416a8268996f0fdc65b54d58fb21feaa69c6030dd553460f08f92a99f1db437454cd8c16530a5bfcb7516e60fe45bf43cf8e1a0f3aa65c61700be0deaa64c6172585531e29092d8a98b183ca61c04726954cf62868507267a4cfaa60d4c107420e9c58054c195ae0e8c5f154bf832e0f2aa5ec0450c22099aa5dc40b118152e620e873d114d52de40d8832a96b4f7c12a54b38492091c17144f189e214aaa58c4e508d615c48ef46bd8d821af2a57ccb914e6134c65f54ad8e7a1d72a55d04922ce0d3c85446ef80524d1c37754a980760942a53c0b9043a073aa52c7b726fd528e32f86768a3f1bcc0ae851ea943020492a8256a93f18c4233549d83721d4c2b054258f3a5092a4dc0e901d600a2a4cc1a30e7a0f72a4bc56b08d613148ec54958dee058c138549382ba1bcc28e482b903e20aaa48c3bf2919523e40087f299d31014674548da91a0a8414990aca91b3dbc14a8f4aa917225c44c88c711721c543bd86a0904716fca438823113d52260b38029061a0e42936c0a3049249b293fd27f26c951f61d5947ca90f0eac0ad86f504e15216379947f1196226c44285bf03e21472a41c1750a5552061138182a8ff1bcc3894c6182b60574630547d82b651d2a3dc1a903c504ae0958127042d51e62c185850ad62ef2a3bc1e9259206ac15c54758f464f9611393e4a8e7003c00c80e0a8e30894205879f075e108aa37c1ad042d51b62c985c4a86703dc3459432a8d706b41f754638f021d343a892190be136d6a318db4a8d31a5c07c84c0a713058c9c4546786ae5022a32c327063a0cba9dec73f2779518e6c284c51b3551860d692d6a8bf1ae4375545d8b2e08cc964545b834a15d49585459835a506aa2bc2ab07dd515607a827305cd4b9e2d2815d25ce16faa29c05d047d4ece34b93b2a8a30b84a27c211072951363f38820905b20b40e652458f1249141c8543990ce2262935c30524d50c76090831ca84b4d9498a875aa64f1e7499353c3a68e0b9a9ddc4350866157a9d9c0f905cd4e2637b8378a6eb48ac9638c5aa6e31b4c09e908090d71fc4435536b86460e429b4c1b3042d33c63c087850ac633b61068856905b1fb44164ce983461cf49e181ce99b7065c0a84cd18bee10e2661c7ef0eb5036602480d88fd7161c3f54547834a151a65ac2e704220e4a62dc0f926d52fb621c8b7d81861f744244b098f82210a53ecb7d17da50e46768b0919d2509453e8cc305d64da462d81070d1a0b4c1724b7da84a29f45848ce904724dd46614b0999862df45848cc3081a0fdc62d8cb526e22fb2584ccc316122df69dd8b7c9613509453e8cc32712334411a8b09267e227c41e937717d93346a128a7d198608b43d58cf119a2131466d933f01de227c089883d2766108aa12d4251985512e0f5920103d2512c08653ef84664fbaa25c043010e505aa24c4650d4d511e0269350a55f010c9578028a88b065c29e5443888e12f2a20d2af012150fe98a9364a87b0834089540f844204e4a07931699e333c49dd8cc2a84f06bc2c981e899e3330c678942718b533c667894390ce633b2a1dc5d50bca1baaa1bc61104c533c66788c5b1986509e1758bec99e32df46789437198650ec674942705aa42dc5f6829126d2451c0ce83d2a84f509c11c9375a6ea2fb2a1dcb7d19e233442c7918f0b6a1682a1cccc305f22fb2a1bc411198550d64418896a867112c26054319f0e3d441418f5ca85f04e40e5542d845e07a2a15c889112950a63f6883aa7774eec5f65427998629f4a12c2f717d9508e0278266a8431e2c9e2541f90fe224c2df541d84e60c5c014541b85564b2aa0cc0cb250b034494253f183464fc29d9cbed07724ecaa0bc1a9035600a2a0ac1b1042d4fc620293f0a82706b496554118b7e503e9af8184a81b1c043ca540b8e9a0fb435ec6bd0f295026027921ea80f18f4a02c7c10ff1500e3a883eea8030aac9e2820d25954ffe0d183f7039d4ff634088990b714fee3e388930b714fe613983930f1e0ba29fbc5870f3a11129fac2ab0f021e141f7820d27894fce3c583eea7e31cf41ef53ef8f6e17127e5c2c71f9521e62d88878a7db1d749f5c8bf10694fa60a2813f005121a643488a8a75b1ec49d653e781ca07e49cc53e58b7e4d7c0c153e385c20b9c34882b8a7c3068c0e7927d112a16e29efc80110914f76108819ea7b71cfc2358548a7b3108c9bd8182a7af059c1c953d58ea615929e9c13902fd4f4633885f0a79f) (q (ReplayFast.packedGroup 6 0x36fc08695bc8f7f10bc04d842b0b6216bc94c8e1b25c213dc12185df0bae045400d94c3254236fc7158e31005a12ac02f87bf109a557a552c2cb016608542d682090b5e16cc6b295cd2b1e57542298461021a3bdc7858eef1baa12ac07f8aa70ad22a9277bc2cb1aca5734aea85011e1e02cc10a820908a6118477b810d1bbe2a8e25580ff1545575e0cb92e8abab563c77e85011e11574e2d885b30c32185c73d93431dd557366b282cb2b9a563cae9850b1e39574e6b282cb09fe5732ae8d34308cd21ae43584b4ab9f0174147826eab9b563c77385011db5572e2d885b30c32185cae4ce7726863b42ae3c5b10b663a0c9a18ef6aaff16c42d7957eab8704841914d73ab1e3c4a6b2c2cb1e4a563c789959f0a0a3b7a6b1c5b10b66186430b8a3f9cfe4d0c77842cb9c1a28fc91195c32b8e3b7c24b80391c1a17dcaca8f130596572436380b30412083c2d78d631ae635f46b28e6706c6332c0f48ec9082e2e8a6b9c5ad0b620824107854309ca35c46bb879d0eb2237c44d931703d22e826b2c2cb016616c42d78d6f1afa139c104820f0b5e07a47648ba3080a105caa28ccb06b63a8a6b1d5951e2616b42d785b30ce6358c2728d791aca572c6bd4d638b5a16c42d98d711ac635ccae5c4cb1e1957262d885af190a139464142cb857654a473382cb1d91571eae1809b2b2a1264ae385f7007213fc21c88490fba570406382bb2a52398c1658ec4ab8316b42d785752b81571e24c9595016616b4104820f0b5e3b6c2a08d790b0207a45d155c58cbe19e2ae1d5951dfa3c0427f8ed4947f565405982150412083c2d78e391c5e079471a85412b8613fc71394c51b7e38c408680ff147d570e7178e392b2a38d42a084990b5a16bcae0c5811af156fe35c812106b60c8aaddc2d12a5156d61be920aaaaf17fcaab55b38b5e16cc9435587ab0e01faac9d4e70b5a082410785af24465632a93c0610c36110aa7dc4f725c2006c2ef92a0a48703fc54b4aa38b6216bc2d98aa309ca2a92794c2270f464d94790d3190e293c5e38692e89e0b0efc9214ee380d24a8271ec5d32a4d38367068f172b1e565471e95b51e5138367718e0d1e0a3ca4a2395ba9e0b56c4790850309fe564c71e4ee3ab6656c47908f051dc6565427f8f169e0b56c4304958329f63c12adec0ff09562a92a7dcf21093202cc2d88209041e16bc9a59223002638f40f284f7038a53ec78b55b18eda56c2ad9cf292b663c84adc958f1e2e567caddc5051dc556e605995b78b5a082410785af2b1956d62d885af0a2214247718f1726a2004c27b55b39e5256cc794958f0a023c5aad9c50f1c7913f62d885af0b66121c242801f0bca13f2ad8c5ad0b5e1662333c5af0b6602bc333848cab5f1ae41914b3f967e2cf2596c5af0b6613945964a2781fe12ac5134b3f89962cfaad6c5af0b66121c24280110baa4d2a598c4c509962c9a590cb2109a22cc2ad5c771088956a64638714ab4f16c42d7958aab4b04840a955a38f1a1e1c3b785ad0b621b7c29e55a18f1a1e1c3b75529809e54a259bc5ad0b6216cc5958b3509962cdaacfc60b26cd56763c987870d4d564e9118ee2ab0f1f643e85585805a03f416394f1a9e20212abfc12309f9487630694229c0b3814acb8de29c0b55fc70695931c0a00fc94e8de69c0b563c70295872b3a56143ea88b3243a13fc38694cf1c1156762d68209041e16bc0a881e92b371db42cc5593ab1e38142828e10ab1f16c42d79590aaff1e1c3c8957f007e00cc01e8de71b76378cac7819506c61cdc974557f9c1a561cabf83271c1a17dc3c387912b2e378cac992e90e1a1cdc90e83631166379c4008256ab27565c6f185b10b5e564c6f383630282384427b95998a0a3812acbc5110a0e384470295958d6e4b82ac9c3270b62093412b87ff0fa656146f183650a0e13e4702557f864e561c2fb85ad0b62082410785af2b1e379c12b87ff0ff2211c3e08439243a1c34ac1853d2afe065c704958d83c6166aac3c29f1bde5634ac79586ab23048c27b558f86ba0d7c6f185111c21563614a82a11bce56246dd558b886a4a62ac4c60d2721561e14a8de69bd337a46fd55858b6216cc0bc81951b76544c0408dfb00ba37a69a18de8a8131834a0455838b5e16ccac0c65d090948762fb85b10b6653246fd9343243a37a2abfc495094237faabec75303720fba589c411080a2c4aabdc5a50afe1b2c2dd9579a6321c4a928c7af24a155de584863aa747080c9d1557580c209ba414c82907b91f6e2fe834b05961f6c12c55738e8e1572ab8c65f0cf555be38285f0aadb1974244556b8cce122aab4d40504a9559e3a387948337066c0c68216aacb16640d785a0aac716642d09561835e1592aafc61700be110aaaec37d04f5514e30c9452aab7185c31e5559a54a0aa2a41c7092905555e01f8258aaab00dc0188f34aaa70ac40da83e8aa8b046c19883092a8a0962a2fc35b28bd554602481552a9f007c070554d8a964bc2aa5c423119a1c4aaa4c01f01b9551e2fe86ad04ae0c1caa2c8110fed550e29084c0aa831824376553f8cba19faa9ec3f9189d33ce39686e8919b20f44664b83970633d41fb8cf2aa77006406e55398026007c06d54a180ba0a04a5055378e6a0f42a9ac421183154ce30b95318d3e18eaa97c6170c7554b635b92d4aa0f541c12b552b8756) (ReplayFast.packedGroup 6 0x14147774e7b8f0e1e443188737104a39be2d685b102624bdc29e48258782569c30b845b1dde20947378d649ce718441ac93909cdf185c30c85070a12572ca6295c6904b06541b843c18c32185c30a82130f220e447378d65104a39e41e0802f25c637321e0ce6f1aca0f0477b8e73104a1e1c3c8863125d21cdc73ac6172b2a3bbc2838dc58c26572a412c6190c2a16c42d785b326864a84229801b2b96141c27b8e7c878339bc6b286190c2e173c2e386150b6216cc14c82570ffe1f4c1e0934308b637140bd8e428783186430b85cf0532171c12b87f90f821ff441287ff108e1f4c7378e731aca39d4450817b25d21c3432083c105fa021273ac6170b8e1e4c10a82e50cce574c23095cb1dda123c21c4e7384261e441c886170c32185497b845b25c639e2737c2130f220e4430c86170b9e171c30a863102621f6c77b829906e205e40ca88a10062095c3ff87d31c8639e4040805704f5390e9508057010122862d885b31b9a4d0c6e243718c6204c43ed8ef706e218c43c385ad0b621e44448c7370a791fce2d885b3268639d22e7c5b10b663abc9a18e728b9b16bca7782a9297e546c3c6820f29b63834ae385f52b9a16c42d985cd268639547758e9f1d1a08f421586ad0cae22843e095e11dd9173670695cd2b8e17d47218e7b1cf239c4737823d08561ab432b87f31002173422d8dc48b9b0a6ca8142a9a97e546c2de95cd059638342d786150b9e173430c86171dee571c6f494ef2ba60aa473c8e712542015c00c80692bca371401895030fee2244737809d0f76046cac78e7c91231e34107865f05a62242154ce0d0f1a16c410785b326860aa4a6dc65f05a6028c448c3ed05710aa630b8e9f067216bca7795d30b961724746809d1d7a0f5c16182a929b6201c3fb88909bd316c42d98de8a97f5774a5f85bcabcf48843e655e585060a6c6e255e38bca175c33f54bf86a60df4a5f4ef78b6216cc77b551b8b7a5734ac7951b1cc6488cad88e5109fe399aaeec793042a0b9aaddc72d2bad546ea8d83710b7a0b2cadd8049064e5774396853b02a60484aedd5db06560cf474c55dd8b7a1824109879128be575c1c892112bb73aa41988e969ac71f5442a43718b7a38341b88d630e1a17e491195cb052a18f4459880104a638161628eba9ac70dc438682cb1c1a16bc70294ef052a00fc2fc82570ffe1fe442387c1087218f4ae995b1092a358a1b8ce0d0bf216f4ac782cb0b5e33541b8803f1c0a095ca7787ff108e10e4ad895db09fe2016780848f1e190dc6aee8cd50b7a383491185f92b1e084c3c895cb1db639dcaeb83931d5a482c74e86b102360dc41838813102e20143fe823f0002095aaeec5b30b624d0c2de922325d2065423355db9e26125477e55bb9c0a37daa8dd2230b79335614a8e0c8b7b57341658e0d1bc63854add85f9288e389c01f8cd510861f0442488010c12546c2de8e1899ab16bca778e2f08721254ad88e3888db16bc2d9846f08da3352addce412b7616bc1658de329de38bc2158e0d2b9a38542fc823d1aca38c4aed8e270c16577445087c12bc317e414a9530aa3717e46b2865f05a60a54a8d867aabbb16bc1658de329de38bc3c987870ca6195c70c82d30d4e19eaaedc5af29de38bc2fc803f091e10e44248801052a095c1a58e22abb316bc2d980a50919573697d8b08ab7716c42d786ab0d5a38d4ac58e1a8fb71f6c584937b83c216b42d7859a991f0854104811296130b2c5848de296fb06549744b099c0a567c6fb4aa5a6f6108a3edc7db05964bec6f147db8c1a1e4c3c687870fb6197c16895bb0ede1a9c33c48e396124b0a3edc793042a0b923dfc05d11c50b2eac182cb0f7e2df4acf80371c1a17e4ac78e8b0ffe211c3ed8aa52b9a3b6a552d58f2b622a923edce0d1d161ffc423959f006e17e4ac785ad0b5e56c42cd8599037a19cc3ed8aa5954a3bf42828f088fb73a2c3fb82c7006e17e411e85af0b663b5476d95cb1dce3aec215809b0d561fd43ed846f08da323a745c0370bf20b1c14a825496fb0b2c3df8b7d0072567c74595d92b3e5784aed55d9ab1e567c76d8e0d2b9b02cc10a82091dae044434f81012b99184e30992f4ab9b16c42d795cc96fb1efc5be95d905923932aecc2bb28cf013c747c60d01c53a2e1648eba96fb1efcacf8e0d16fa17d4ac78e8f1daa3b6c72895cb08561aacaee82d11d1620261208657114620241534e8f9d1e127424b8ef89d1f38343c6820f2bce1834af2946707da3a3caec95e29d1f024cadc8e8eabcf563c2828e62abcb1e4c10a82d105c9578e70685f52b1e02cc10a82090a0a3bf46ea8aa5032a116c0888f0b108233ec77787bd1cfa12aca934e8f8136026474755e1ab3e16b42d78e512bba577e3398598abbb3aec3638e0d0f0e1e44a04835d0e6e3ab4210870f18f92df616587bf2bba2df4ad88f08abbb0aec1648ecd2a5239325bed5dd092e2df2aeed59f2bb756c47734b7d813638342fb95b11e1e10e40808b7cabb317dc5f6c0fd17d9575602192eb02a5573e30c95ceab9b2ae42728ab2a49f17e492755bd8dea229aadcc65f05713bde30c86171c2f390c9a18e54954b125c21c47bfab720b2e1658aa51c7238bc3df8e411c72142c7134d658b6216cc30c86171c2e4d0c71547bf9c1a1efc71a85411c6202cc10a82090b5e16cc22984611c56)))) (q (q (ReplayFast.packedGroup 6 0x114033837088573acc0988dd525ee10aa239d5950a1a11cc7894513826a141c28185091dce139ead88ede88e70d7c39694ce88574ba4151817b0e1a4b421b8ce7301c60e4409785ef0ddd04d630594c3065616c42d792f506e247ec09a94fd09ed04d609a8dd50a12564c6ef413582623cacad68437042a082409a8de71cb2398c0868aa31cbd04d602f856708520aa411e85f9053610aca8992d10f9a1f543e787bd11661fe4aaf837b0c7637ec37987a1069e0d241a181350e261eec465887d0a26139c3fa84771d8110ae14d85f9055205e409d82570ff21f0478b863c86e311cc2e683710a06398c6ea8f0b053600c402f842b010205e40bd85cb1d6510ae3e687bd2abe12acad68efc86e3173415485ad0b5e399c7898dd91e1a17e414d803100be0dc43e687d50f7a22ccaaf837b0c76139426584c71af10dc66ec805f08560dc404045cd8b9a3c942848f128b9b143c2818f1c88e710bc2d885af0b664a64aca84f725c2007c2f2848d0b9a143c7368ddf1d4e3c2478785f9053600c419b84ab08e6095a2e6ce671e4a37647868f011d460a6c255950308e7557c216c8530ffd10ae75a8dd9005e54321e0c7870b5a16c43c892f711210cae31883c108565734195842d0b9a536c23945cdab9a39e409888a10f0e16b42d887910b5e3bb4ace85cd0b9e4bdc0bd853d166e1cdcaca8e7b09ca2cfc59645cda56e0d7cae385091cf64b842ef95dc885b18c41e0842b2b9a13a473d8507085913a62d885af29f510b62298472885716c42d98e1687830f0473d842d2b8e1424215442d88560f0473d85070a0611cc229842c87830f04aca95c6878316c42d7843525320f0419588a100620aa419c84f725c2006c2ef92a10fe511ce2d885b32b9110ae31882cb1bd216f42d685b10b5e16ccac78e7b08564d0c2398ed109fe209477844738c620b2c6f485bd2b1e39ec2d985b108564d0c91195c70a0a511c768442b8c6216f4ac78e7b1cf211ccae38505085511ce31885bd2b1e39ec1658de90b5a16bca738e7709fe209473f442d9da2564c778442b88a639da1b8c1790b950cae22d8eed08b60dc43c987870c621a9c34f8ebd0656395473885cf053e54d2195c32b064e116c75e869f055217e414a82c52a02094a195c45b1d7a1a7c3c386310f261a9c73c83710656177415494bd1caa17e42168295058a37a4aec8eeb085616f401d83490b9910ae215823d0b6216bc2d9958f1cf6195c66c8ce119ca094c23984e9291d195e198833d078256d42e745cd85521732216c45b06e218c416595951cf6141c77b437186561784ae3842d08b60dc2216c5b10b5e1aac3568e7b25320f021b8c3711caa08f473c80672b8e17d419585e30bc2177c2ee82a90c62390c6b282cb0b7a0a546f480432afe3a7caec8e7b1dd610b43fa86571d1a028c01481211b8a0f026b2c3711caa571c1a7803b1ac9390e72187f71cf217d419585df0c6216f414a8e9f04ae00fc77b4e9f86720d141e085cf06fa484a1b8d5c70c62390cae6432b8c623b8c1b883c12b4e39ec1958e552b9a39cc28495c686570dc41e0832b0b9e3b8c74f8ee31dde3bde2308ed09ddf0dc41e0832b0b9e0a642fc95a71cf618c401f82570ffe211c7778de90a0e0b2a777c03f1dc616bc2d98cd1250e3bac2478eec86e33b8c73c806704261e441818371072209ea6e2c3030486028c3338eeb08561e341078ebd07da0b1412987f70fea194c16982b886e33b8c1b88dc51caa39c472195c69ce30d7ca5e4e4388c214447684dc586e200ec19b8d6585521fce77685cd8bf20a54af0940504ad0dc631882cb0b9a37a2195cee31c850aa61b886170c3218c419595c70552573477b834b0fe63af2154c6170c320cacae382a90a22572a1e0c5b10b660f02195c6170c320cacadd94bf1ac90cae30b861906e2084c2d887910b6618c42e78dc52b8e5794ae685bd1dee0cac77793430726482c73855e58c2e18642e786170c323714ae394bf8552572caca85071cf50aa61b886170c32114c15485cf1b8a571c3078eef06864bd477b4eef86e2185c31895cd1dee3a7e19e8ebc9b8b0dc43188345068e3bba154c2a908a60dc419386170c323714ae3872d0c1e1bac35c8e9f06663af26e2c3710c2e0d3475e45cb8b5a16c4396853c855318c415443718c2e186431894bf2b96118445083710596511c6f443718c2e18641b895c7297e572c229842f0b8e172c3c982150b6216bc0178dc51dee0a6c6fd87f70ff6204440685091cf64a6427b92e11d3e045400f85e506120f541728eed0d3e040c15c82bb05fd577695b85ad0b6216bc27b801b2ba709ec1e183c50a793716a5f8dc49ceb0d7c95b4dfb8536095a1b8c617297e572c30c83710e5a114c77692e902f253144508e751bf60a6c77b54bf8c2e1864a5f94db8a22141cae395951cf552fe30b861906e218c42de958f2b7639ec28295c69ddf573477b4e439cf2019caae482583c2166a1e0ce9f268639c21b8c6190c2e173c1e095a7104a228415183711c8605ec73d85072b96114c7768dfb88a6186430b88a1005e171c73a8ef729ce095c6fd87ff01fe1f4c0424e7b8b6216cc73e93431ddd390e1b886312a350dc630c86170b9e209445082a30782569c2e386150c62571c73d82cb2b9a16f46f48ef706e200c40bc82570ffe1f4ca238e432b96) (ReplayFast.packedGroup 6 0x4a44170562f811e233a5fdcc19074a2fea9ecc15b27b158b614f8285212109be910826eac57297452a96298996296ab13cc110996305ab12cc312c223102b11d61f05d658861df8b1aac3f2b941de8c18ac3b01bc13d561bac363dbc1448f58ac370a8414390ecac330a741428f46ab0b561417582ef1ab94f6611293d8ab93029406e48d5ab92235417982f514a1585e2728656ac2b34ec6ab84c51a89584e0dc83f0ac231314613560f9e8e0a247aa5297a52e0212afcc06f2bf157b607895ecab9f1864ae788030c7552de3d28225296d2af65548abd098a2a7a683c15d02b6341ab06c6f528a5582611386f502b61e8cb04560b98824e5c60c55c9ab92235452e56098b7e225c3f2881f118e0de40bf833b0e25581e8318e43210558163cc86cd0e25580e0338065072957bea3780d12bdd580626295f4abff2f1c17c8c4eabfb0ebc5e655fb82b64f92afcc38304f552dea4394b7084557de1d28aecab53108cad48836abeb08949cb55f395aa0be457855f1877a0efc5e655ef84220594af6c0a305c157ae9b085beabd308b49cb55e782420c82af2c80704815776108810aa4df4cfc937883ea72f1eac9cb883ea59f4b3c03f52ef98fa0be45ed48a58e7e4bba451c8a51145576632b8c52aba703b408540c98dea1c52062c0c900060312ae0c0332b81572617882ed18312996ae48a6505f22922ae5cc7305f22f3aae4c2fb05fa2f32ae0c07f252e22eaadad3190b7d22de3508715118e22daacec0ed05c122e644c88b90d41566636683b1229d561662382f3183554d6a9a958508160fcc638558598d20ffc63f557f979a2f741fc8bcaaaf70374070955581da55461188112aa8f028c06e554583c25542a9ec125064154d662e953d1899543e019805d2b9e579c03f550d80820372a81c23103c554061758d3aa9fb05749f240078c3218ec45588b12442211c0038438a9f753ec1758d5f08322e62a7dcc49081e3062a73d5770871536e60e8419169952fe0768231021552f617b8c7aa933229c46187129623091c588548f8d625512377d4b30ddd50461139410a8c71e2ca3152e7844e4b9aa0ec24b28394a362f5928ca8db0a4cac254538f3255eaa25c5f72a1d4dc62c693708fd70ffc3f54e798c3a39e2498c221126120662b788189bf717e46fd53db834e4f6a9b9c57526e516ee2d285ba91b31e8c46c52d18bfe4b42927c031249d50e62c595c0a84f0a3ca29541f807e5552278c70109e14ffe2029498a7ef08cca3653998466509a153c22127ed090612082a68e4708f4391483f8f5620fa9b4c04525291f6e09887daa5eb03bc940521b8b5e486a968c03f08714a96101820d02214a8630b861921fd4a6616282bd2231494e00a8017263d484e2fb88baa2835234148829f1ea940f660f84cd184940ee2a5848a9e2f15a499f4efd8462512a77bc043032a054a777c61d0c3e1e52771c6b906aa1baa1bcc6f506f13af6155957c9d3f164c9f74e8d8146027c17244b7888a50e425b4e83835e158273ec78f0f161b1498f4e798cb218042f84e7780da085a739c29d291903ae11880eb042d390e285851120fd09be30c826e9c2f385c19b834f227d385e83b8339207537a66f49141069e40f26f4c339066e420a6e2c5b301de085a6b2c22502fd339612384310c5a49ea498c56f26c924be49789310be133862d285a91b512cfe59f813d02722c0259fcacd02762dd259bc4e50aea41e2347c68f0be12cb635c86e4954702b42a9848a9143028c15c48918b5e4da243ec2390221214e0d0820d273120660d28221039d205e10f93fe8feb56646fb47f38f4651fa32bc7a3044e507ca4945d1869e0cec72245cf8a8212645d145cd85a60372289c61106be098a273c1150b79123643f88c288ef18c408a951a88570a5412b437186e239141a48e9886e30cdc1998e4c826b08f439192a5054d045609a8371022a10ac1a48ebb2b2a11b62838ec488570454aca8371026a0cac236842b1db6140c273442bab2a00ec2fc85ad0b62141c6ea842b053637ec39687ff0a7a1f4c929446d822a56541b8803b0bf20cac15485ad0b6216cc2368507049a3acc14c82572a1e1ffc3fc870d108e1f0429e84390c76023c785928308e7131c617446d822a56541b8803b0bf204d410987911cee3b6c2818edf049a3ab414c825708e61c3423683910d72545a239c7f90f8217e4154863c88db019c13d85df2a2d09362d685b10e5a067429e411586e200ec09a832b055216c42d785b3049a39dc773834f0a123b6c21a929909ee4b8474e8115003e177c35485e5091a3b542398dcb25c60dbc14a9546849b0dc401d85f9049a08f409a8131065610a415485b10b5e16cc288930b1d0610d494c84f725c23a9c08a801f0036177c35485e5066e1234784846d060e0dbc13d44738bf208f4214805f1bf61fdc3de87bb0fea11dcaaf446d9032205c42385d108720dac2364371826a18c4289837108e639442e5c5111cd911ce09885ad0b6216bc23985cd0a224c2c2e58e828b9b16b42d885af1cee3b6c2e5c4f725c2004c00d85df0bae574c13344738262084c2d887910b5e172c73b84731db5172e09882130b621e442d7851126163a0c239c43525324b841e083910bbe4b8a1b8c513026a04c419587930426083c3c895951db6398c73e85f7007a091430884730856)) (q (ReplayFast.packedGroup 6 0x5062a7ec15d03a651d2a0ccc75281e2db26aac18514ca022c0bc869701da22dc2ea85d30f0a31ec6a29419244a08e45cc81110b8a19f469d853724f20384af680a10b22561400f94bd1aaa04e4b11814f08d6411aa0cc0770c0218243c2878f1aae089ca0c87370a660e5c6a6815d29021f9444b961529f957c63ce857f26c953f62dc857d1a7550666ab817900ee5614b1187a3283235340ae961527c950663d1808700ee31d4a078b989a1b0ef41d18d0ca6231f840c152ef8b0e104493748b7830a01dc30086090f0a1e3c5328697116e0bcc17c87a917a2023caf9931125de1cdc29b8533072e2f5c5e984cb29f94c4645b82f3030a299404795f30d2e0be45e887a901da57c4a0c931117ad50660c28a65011622dc179869705f22f4407685d70ba61e1411c92250b8a044433e95cb0a5a164407095ed0142131c5e98bd509ea52f42729160a623023caf995f1010e01dc265947502ba2f4c63a940f168922de53280ed0d2e061403b86010c121e143c788b705de023c56d9311182e589ca0c87a70e6e14cc1cb94fd18254c4660885d70baa08e42e281110cfa303c296859124f2131c60a931109ea525623591d6a8330bbc60d87a1011e2b6c3418c172c4e089ca4a965d112e21ec03b8c1b011e2b6c60b947d17e6021c22d853d2906138c63a8b4d281e04e42c0870f0a2931d61189419022122de30086090f0a1a0c3c78c75011e57cc45b92ef0e6e14dc299839718f2132cb2f48b7979a0efc31b86832bde31e4ae5852d098e31dc37988b6abdf132ca4ac2272c9148969d6867c9f0f0e94064418594ca09947c3818514ca03b434b922505d630c41758c41045a18043049355022608c45ac840d272e5844b0553978f0a1e3c1cb961f0e6e5612912c1850d2e324c64d922517b14e2e18592d6a44b183430081d3096d3e1e5328265030a1a5cb0a81851832183430084b69acb0c2ca4a92d6896f3e1c15082951ea106165328265030a0bcc34b82f917a21ea425b8a650c1a180430487850f1e2f5c11684cb2b964e2caf992250e6e14cc1cb8bd32cba057444b87e5103e3594098813b2bfe0dac1e2830327122f229c5c6972b3a48d45e880ed0bb617642ea8793046a574caf688a12bde02cc2eb878b168a03842c28013088a225442f84a508d64e2c5ea5225830a0bcc9778a650c121a5c17c8bd117ae572c33e84cb045a12dc306878b0f0a57ccaf8965d272e225c44a881f10be1dbc2b39225168a08c481895d317aa02cc23584a4a44b0bcc97795f32be20be43c5878f08120fdcaff8bcb244a0d9c1f683d1292b082c1ca522586060c2c5e486a182b60de20c2ca6504ca1a841778a65096e567407d86970c0218242f987850d061e3cb138c170f4e19f491a8c0f2caa2b6c0c282270e1a1cdc299839718265254b24815d0c3248949f2863d00ba4b3ab2ac6972b3a48d460880ed0bb617642ea8793046a574caf688a12bde02cc60785d70f162d3407082210b0a004c222889510be12942358c15271706e42b2887925a9061660d87a70d2e3044ace80ed0bb617642ea878b0f261a0c56d82272c92597444b88950fca207c43d927d10be4e2c5a682312ba657b445080d128de06b40c292d702b22fcc467830306f14e2e11380bd0b0a12949c5846b180230540dc856509c604e4213851503ee1c3c0bf46a194ca099430086090f1e1e143508737072e1a5c63a868318f2132c299853b2cbd12de34b860b0c02595425b5495872e597c1778c1718262b6c60787a702ba15f41138445112e1f9440f817f292a04ec5f983c517c5597e5e68c7918ee57cc3d3815d044e4f941509648896f299413282db0d2e18242ed85d90f161e4c3c2878f096e0bcc17c87a925de2f445eb84cb0cfa572cb2f95f3046a574c0599661168a034406581650ede076416f5661845a1614222889524fa217c40b84a5179611acabe8bd4acbf132c116878b0f0a57c4afa965d0ede22542b3885f2cbe574c05984a508d62f54abe90312cc1597e10182312cbd59865a283f71795597e5a283f707de2f2a25bca6504ca1a5c35082ef2b0a589c34186010c161a5c0768265182e1e8425b538b844210049c548bd8ac615740d992d4896f304408793550226119c0598adb043208c421e8b4d0272160425b46a194ca099434b86090d062f349778c7518f218dc3d084cb0d4222f444d867d0d2e31d4265878b0f0a59642b3876e9f0f43641498f86a71b1eac9c6883e9047089c411565d8f4e16fab2dc5711aa559663d385b6916f1e8445b44b7884e07e425b56578b22158aa0cc5db0bb25062b2ac4670a664d0a633cb610822319ab29c5970edd594602f92cf2a5d593e9178176ac9b0f8410b564b8dea0eac38a56498f4e22e42df475f8b121d7ab23c0ef26a953c601894f0ac8b1eac9f24aa5844a04dc2048aa50301590e0948216a4831bd40ad9240ac8306e40d884faabcb579412a563f830648fc389563d82ea0e4ab1dc03f04ad44962829124a96b00fca5a55e5abca1fda3efc7df020955d630d9574ac7308d404795d2a96b52d49685637a9aa0952b13c2f32c4d074e2628c8883a307440f781d2830b1e4c0b3946f042e4f8c0d48273005106060c281f1030158d60fb81ccac6702e45e754bd8f161e4c3c2878f2bf20b7a532c8d514ca2f64a5e8a6c8fd71e743f55631a686) (q (ReplayFast.packedGroup 6 0x5d0e366879904520ec4a5d88cd28fd5d061a49076ae7f089410d8a36ae7b230cb02573b8cb219dab00c3bd2c015ce6820912b066e4292b9bc6592e6b19d42f85733917e1d62b98d71700511f7e3ef84449e431e8c790572f825a13eab96d72d2e5e2a4c1db8a22ae5f0ebc1d88a2aae5b29f453983bd14395cae0a392daae53051c1b65727902e50a4b8a56e58f161e3c542c30b2dca0fb2540c6f5074a56a250fca85143e0ef41d58a80950b2a4c51583a315095c96b92840b082228c2b92ca47081229fab91c2030b892a463d287a1152107463f681d0ae43005401080daa9db003ca76571f8286078a564cacd074a2b22491d6cf074a248a4d3c9d10746269aa1fc587287d5c761859552ae37182433b57198db60c3c1b357178f260494b2157158f4a108ab89cb971a2a10146ad57118ade34dab86d70d17565c3e1fc8b88ae1b4bbc1fb8d22a27f44fc19890daae1742dc899833923255c263c585650ac613e43b6836b2e0f048c0a757058c16119ab81c52108cd5c063128450adff03bc9144b7b96f6330468b83fd17315bf63d187a51aad5bee7c290d70f7e4412ad4c7a52b51536658783a51635343668694d8adf300c492b8250adef08b411082271599354e2ba8d52adeb08c406a810aabbb0814aee56f39abe2e642028d16ade3453c820833b22552e461f9840908162e42b55c2052d55585658c821b172d5666b0a95991a86131c69c5599899613446994cb3881656625bdd6f116f60fdc65956f188120fcc5c656ef8cc21222b76c7932dd7028404f8216a07b40f452a84c514a55a160509684add3119c29a8450ad870594b618028a87b080ca1e56e786164b5cb72c20b07215b8e4e589bf098a2702b70c04901c25b7e00f814ea5334a6485b82bf21355b764c3836aadb70ef42c2926ead3f04e42c6879d2d3d5aa610296a8a42b4854a5648a58b4a229449853838b0a4e0ab6cc22b2c195b5e00c80f527c55a2e0ae86f3076e5a2aa8ed51d0e295b5635b812306d54cae98b81f72655480e1899202ada71b6c362532b82724caab68c5812d3d5b3e49383ab133153f626289de9e4353f43798f20ad9b0bbc1798960a8a30924123824b28a120861bc88211036226c3f388c30b7605fc2878712ad9714f4b64c78f02ea5b24a418431257e091c1258394ad931a4434a878f086a261c95f82470729516e204945aa89b09c4a269480ad8f087c2048422ad8b1db433f56c38282067a9b0c3c326c15b0627686c4ad7f55f42cd56478afe591ab5ec21f082223044669692ad771194087569b8b564f6c39f969aac6b086cb1a8422ad7304e411284110b1a2304b1ac83710761f943f69634ad6f056c37a9584ad6b0ebc53e56b3a8be0e42b58c78b0f0a1dbab57d28901c601140874c4dad5e2d7c1fb8c4cad5f10241f98b62ad5b492429e56ab8422044ab54c211022159862c69660a563068c1fe92b0a6bf4d7c9b256a7844e514ab52c1392b095a8e0d6830b07d95a86123824b071d5a7e10d9365112e22543f2927d2c6b58d40bf569d91ae1d6ab4dc8890efd5a662c693ff080a068c41646938062495c927468f8d261a3ab4bc6d120a15a5618983ecad271e64365871282fb160409c85b926be05f2b48c01700460382b47c7932d1b48bc0a7568b82761b44ac256898092053ab43c57f15f954ae187838ea9af54aca6b426f84de1f324c3c24b086a1b0c2f84985930e26242f84983930626142f8568583b20382b41c30f07215a0607693b4acff14ec5ed5361861e4d0298bc22702724d8498b567d878a1cdab3dc68d2cd959e6348867aacef057432b947f0a1257aab3ac2db072959ce12482472b3959c66508aeb027a2b1ab37c6f30e2959b63489141830a19ea739ce732281599e3ce9666acd70fe439e96698d961d6aabcc7a30da215f4abc56678b0616da40cc2210b72225405e927d1031599696a85649b1336243688cd2a97b089c2be85112979598e113815b297959863ad87ef8fde0732b2fc6d314f9595611880e0a87f50fca5655f5877a57d2b23c40b24dd589e14a827d1ec1588e0ae879d27c9587eb0f83bd07622baab0fcaf1076e313ab08c41116d555e6abc85b6ac17582c86c827d220d582e14a8289211957fe1508287052642423afc7990d961d7aaf9c59527515616a8e8712a9fb1e8c2df4c83990e14b464153fda7fa0412a5ed3610b7106163468184a83305d41ca503d8b6a134c81e5397a3de0a5486d5329811e591a912c5850172403270bc1630a39358eaf693e29aab04e409d8b7a994304e409d8b5e8193056c3f288c703060a840644c99a652111263ac15d17ed2f66113822314b52be670b90db20460cec85048b780be532c6b1807e83a7403c3879010830b061445b8a6503a6023c5728af905d62c6a0e9ca6501da22dc0c2860d0c12174c3c587930f0a1e3c0bc808b1aaa074c912823902220384af680a1003e239416f94bd029e0e1c1b6832f17d60bac62c41d39aaa1a5c45b818500ee180430487850f1e2f6439b8533072e074c1758c31188230e43d5815d2c224f920e9cc93193632643d5815d03a64f925eccd5514ca06140bc869701da22dc03b86010c122f64175958518624e5c62087a51942057461c808700ee31d2650d61128e931d663a940f16b12f6603b8bd91926326c65083b90f5653f464c808700ee) (ReplayFast.packedGroup 6 0x14446b2828320f540966b297832055359628285112049307e848819d0f1e307c6b286df2f4135966b28533183e42442a792a50116067432c878b0f0a4d6c34a869701da0444118968f0cea0b443b792352db95a3e34b935b0f161e14747876f246a5c242cd4d65983e42442a796a9254a11940ce878f07a20e541a883532a060c3c125878f1aca1a0c34a86972cf65cdcb4796052eea582cb12c2f913de13145054c1fa122153cb5492a508b6022c0ce878b0f261e143c788e506fa0f1416f96cb0462307c33a96250edd581649084732c095a3e4ef896305f226fab12c53d2f32166c27696c8983f3a3c1b597072f3111ceb128c1f09a211ca2a7d09125f604240838041033a1e142a785370b8a4eb42c883d10eda5a3cb8b836b06fe5bb22a7d091010e4bec0ce854f0dbe14cc1e2979502ee0474bb65795a122041c084979f00820674bca97a385a64d6abcad0910212041c2a786df2f3e4bec0ce90910212041c3c9821700824d6c6b183e12f29153e84881070212116cbcf819d07a2153c0ba853c8a9f1e3c1e897a10f161e141ca830f0a9e1dbabcfd2fb008206743c587930f0a239431395f906fa0f1410b96ed2f3e17149d685910eda5c5abcfc3c525f65b2cbcac36b03aa5a3ab65c6e30db65b2a3ebc86f0fad4d3645e956d003e4b549a6510d84724a6a685c4e520d533de67b83a10776342a870c3f71a393d5e7ab90e105360a04886572faf3e1a0c3c7839125a60d5cbba950305f25cbc505577593a25dd431b89ceae5f0be4af489b707ee253a2a7c3d10f1e5e54bcc853d0a9e5cbabd0c3552f294b4e3c792d2af3f1e3c46788d125a75a0c1c9862725a558164b989612c0a25b25f8cbf107ee2d22b02c93b2c0a2572bced2f12e5e0d92bcdc30b264122e63d388b908895e661e89797a90614f2bcac3d1283214f2bb3d76718313ce62fc805f24ad3cbe79c828d1e5d2fd656e8c0f07462fd2b1ac1392c695e4e5e68bdb074a2f22b13cc29181e0e945fa5615979a2b541de8bda983f30942658c1e9ab314840974b8b9716585267bcd59075233da5fccc1717f20e9462153df845a08845a64c7ba7be555a637cc6f18f5523e1eb948e9f1f4d34ab64f8d8a1613fc7c64f579ebe3d4c1418f8e9e773d5c7a785111e754246848810eac1f182cb3c50e1a1c20a3c84755ffa1ba409c28490e2a1231a348485155abfe589cb075091acda19d41699155288e4244ace5155acda4bec8aa836d06ce048406a80d326ae053abc8d25504a15e3e2fd90e4a2ab511c8aa56f985265be28aad66d05a619d4ace862722aa1cd4328578d95ba30a41de8c0eaf17410c828850520955e261dd83a918bd5b4eaab93df25a1424636f925b0db6091c31397370862119a7aac36d18da0d9a7a3c36d06fa0daa13fd09104fe3d547a3828d1e9509feb69829904fe3d82b69d6d31edd4246bc482a305160a5c8485155a2aa119abc4d789210a0a3c856578985360a04876578792e6256c1d28960af0b0a0c01f94f4ada70a0c7ac550f8c3245ae14194f4a2ab1a5c31382470f161e3c2189631242e4afc290830f2da53d16147950e9e833d04288850722d53d068ad850922a93cfebc28f3f1e8214147a25785af0a14442838f8caf0b3dfc2848f7aaf07141c86f573185025cc2bc0c52b0a795dfe0249706aa9f004caa75021a042434e862901f0a12432a810c48f20421444869576798160fdc5ac56dd8eda166cbb38565029e5b72bb3c76d0b361594091812d06d55c5e3c9968f06d60db4b8b83d106160dfcbb3577d8f4e4c5a5fdcbfb188d302660b8b5707ee3022a18d16521d60a3c7b45107a862441c147829b2119441e86c8281220d5cc602e92578062495c12b5297917600cc94b56f784965cc2b5bc6c32e5d5856b5b8b96a1ff017c02e90fe959f2b3cb0a54d7a9ae2bc2b5bcd15080231e2afbd4d72bee2bea569c3ab2d6d2b265648ad2ac2b5bdcb0a4c6b87ee1034635454f8f2605d42a79482aef7100468757798f26354e09584f698df31bc5b683f517192b261de8ac8934f248c4d34b19972e2c646a98bfd02725dde83c850520c15dd64e08927139e57bc4e557738f161e3cb695771892e5dbe2ff94b4ad9f0e941de8b0c9247248c1de96ceaedb04941b54c6d8242053a5c5cc6d17160fd45b5576b8f0a1e3cbb4c6df0e6d31be20683f718dd31b620683f718d95d9e0dd8216a2eb5d9c24d849122e95d9e8c3848f22f52b3eb7b8225043e2b3abb2d76507f210445c557659a5a0fdc5e047ef8e7a068c3f7576385560c4c99047ef8fde1d72569cb8507462b4abb0c32506d55d7e34a86db2e6d34c609186c4905f0a9c41793f0978b0aaca3549a7934e24da5c7cbc507f210445c74bc5978a0fdc69854bb892e4572466c8cd29755d76ab08598ab6b1e8cada87f2903b20a454a43dd82023f7a1bcc81d06f107de1bc81f707b94e0e1159382aeb71b2c2bf9424a70702e49c1560587ee57d2466c8cd2c095d6605c8ce8a5774aec7eb80fd1ed15d5e2359002aeab092412282d6aea72a5420b8a72aea3492ca41423f80c208faba3c5d72e754e6e2c6939aa4bf1e6492f4829ae8e28dc2028a86903b20a440e5215a42a4fc2ba7c4470a555d3636d836aae970ff41ff8b9c946b10241f98a34a753164c9d457498ae25a6aba3c3f9082228d2ba2c4c91b29))))) (q (q (q (ReplayFast.packedGroup 6 0x1471f88551dca127424d848f1c1e3c8c783865d29d2141c78d485588be11846ee8f2708a63a9477a88550c16017c3ea934b0c2601347358e0f053603fcbf348af8cba40ea21fc43f115e3a04793443f915e3c9c43687bd29d63bd421f84531dc93b2e03f87d510e922be7658ddd0b561694457884f10e25fa608184da915f3b2c6ee843f1dca16ac2d488ae9d9710fc7728ecb08c63c9a765cecb10da1ef421f8ee529d6115c77a54eb8b5616a4a754ecb9d0211947934e818b4a16ac765443f800a38fc01e85ab0b52169474092d1087239ac2e385f71e4e11642328ef51bba4bec21f8e0f109e03fc43884da9d0316ac2d485a51082210c3de886f09b21a7c793845908ca3a02be4c4391086532e4378ecaa4b3026c23d48af88aa22ba765c69f09b13a962d4846108a63774a658ef49d2b048c0144e819bba22be77a805f08811efe400924e800b0014acf8ee4831f21c445740058b5616a40028e6b0bfe063c6ee87bf1dea017c22087bd108222ec24e849b091e383c7918f0700920784052829324b11efe0028e6b031e37743df81032d191efe0028e6b031e37743df8e8100e610c4123803f0bfe127424d848f1c1e3c8c783804903c20294a7793850052152c15d82d302423c6c7658e95291e3a92b46c5ab0b4a5a320c7c0051cd616ac2d2818f1c1e1274080968da5a2211426d418f800a39ac2ff85ab0b4a063c96887d1108621bc26d82f505f652d20c7c0430b46126c2478f231e0e0784a77865d014a49e42a980db01de04240c7968cae63137c43bc8710ff51f462d585a52f9100162d585a70b521694122804f2fd2383cb9897eb1e4e17dc3e88ddd0d3e1364436886f0f7a212c43b88430872000c002800908f63bd4783843100d20294014812302423c6c75286b109d51f46bf58f2705421f42bf5d7e91c1e013c16a9294afd3013c0808039093a16ac2d284db10ea1f7474782bb05a2542c74a47d1809e00cc2d585a502061f4403f800b25f6383c24e84db10ea21bc3ee88430186484c15d92951e4d5cc6027849b091e5cc23e8c04f0b5616943e8887109b6127424d848f1c1e5cc67918f0705aa07849c247bf8bfe0a0402e81032e621efcae0832705760b1c24d8e0f2a8a3c8a183c6b1060d5f9e016807ea4b300c407080db057603ec92c57e58f4e11129c6c22d27195f8e36b86dd0d1d5f8637f8794afbf09ac17353d18cd64f42782c22300f23c12969c7b7271e5b74bde921904ca3a3496997dd8cbe19faab5c0af2ad55f6e37e8736afb3061490c554980265522be5c68d247a5f2c171482d834620b49f857d781ea09eabeac01901e209ec91e565f8d96597abe6d2352f9a1222be9c6bf0d761e52be8c7010f2a1afc29550c58a02431286ec50521b95f3eab692352f9b03c417257cb81e20ae2be4d2d1108a1362be3c62304f521164388844af8b1ad43598794af87050c0a59346af8336ac1fc8d28af7f0fb409787530e9a13d2bded38f05a65b723f0c13902fe1f8428e46f98df61be42f857358cda5cd2bddc7b3269e1be436b8736878f0f1c9db4d1f98060be468f57b98c8e193493d53b1888e51a23a2c7af0e8a1e543a3927289e71a2c3d78231276102162798564810702140008082954b0ebc55257b78c521e528fac4ff0a1647d2bdac145027e4d1c10b81ab27d15ecea598029268e019c17357b1a1064cbcb0357af9836297c17e8c46a1db09f414890ecaf5b091c17457ab828e07aabd4c6b709e9420e84191c0a937174c2ee867886f315cc3658bfc83e3081c10680d52a065c7c0a5949a83df07c40f78378af4f1914325927aaf4b4eb455b84d115355e8e324864324f55e7e0b483d2af3b0f4c1c8579188ee3832bc6c7b30d4d01ee07e82c72f2201ea38fc6010bba196c38f865096970fe45a5577faaca540c2d0576b8c1619da956c431255934465ca8d11080a351ab9fcb4d183a1014600572f87f22f0ab89d7652e254b963d3879d1abd239e2b488e685630ac497256fd83c25dfab65c2232e7d5a0e3d096fcacaf1d1cb2b563d8e065a0a350c3ab0d4137ee0188dfaa6c31c0c9b052038e9a480aaf9c7472be513c6384963c82df05bc278486b8b5621aab13d6272e5e5b2c69e572f87420eec67f56cb875233d2969c04125a558163b6836ca5a74eb407052ad8c4a17c2848d78d21225e7c69e509187760efc58a454fa122023c95687850eda4dfcb65808b2cf6153c168935a8a9f424404792ad0a9e5dac3c2876d26fe14f4b65845b0db659ec33a878b0f1e4b4c16b9755254a5aa429584352f3a1a3c91a8562a5a759ec848808b011e5e8a956d67b2f4a0b44848808b011e4d6c2a790910116023cbb592fb2d521e2cb3d82d1254a0fbc33987930f0a239495692d30d2e4ee411c96052c4a5cbabd2c54f2cf60db41b381212122022c04793b9029d5dae232976aaf43128424d8fd6af3f0ee45945795808a3a3a2a7c68d0a9d5e0eacc82eb08e55dd66408c8709963222bb1d763169d5db669d8d1f07ee2e9abb1cc0307ee303ab9bc9fb09ca280a635cc7318d62d9ab65c6df0f161e4c3c296cb11c95c5ebb192beac4b5664239962505f2277ab12d62508e55c26300867aad1f5a3c84156ed892a400aa83c5ff007e541a60fc5091fed153e2a78c1f2dbb08e495656c99f66123c7d85083a3ea141c841568f8a0a) (ReplayFast.packedGroup 6 0x3ec391447b9cca1a7c641946908b6375a21fc003031e197470386530a9640ec008801f015202b42d184f70a2214946f0821703223772216c0050006063c32e85ab0b4a10b4019803f007210fc16a869f09b221b43de94eb1b9d10fe2d585a51bca1a7c26c886f10861f4428294e91cc110b600285f50b561694be440038bea16ac2d2848f2f92123c2d585a70b4a000c23d94cb10b1063e2fa842d1bfa127401c818f108a10e2216c50b057602cc16a8e570d3e320c2828511087d005600285f500d2168c216849d0936123c23c80151dfe34942f2865b0cb214143148efb0a221dac71687950a464b62314c5e50a0a3bec2888e2d03c25bf496c85310b4111fe31886a6802b168c219865d24f219ec33f868b0f5e393c00a80490a0a1d1423f97d30be218a4a34447f8a2238ca23cc5a31bfa381c32e867b0cfe1ebc3b28df108fe11e44268b9f8d1a1e52426c6bb0ca511fe3d785a30d121e54314870508fe1304054903b0ca71414701447f8b5616a42d284850b22363223cc43325fe17c46f58021048a092c81d8de51bda380c01f82c3291d10b603480050b5616a42d2842d08fe389426d84d901f61a6433d96790ca6179432e884d01be11e405b8b9f28862e82426c5a70b4a4eb4af98d7888f316ac2d38dfd08f221644268e0e9c4b17d42d585a710da21bc3de884b108653ac21c88bb0a2200ac00180390a16141423d8e250cf610fc6e78e4fa70a029493c84f301b9373e6fc845b1b7110fe6fe8eff1df6373c21f8e2c9c4b179432e8efb1dd2531c716447f800a01a42d585a70b4a19fc33e86530bca197434c84d910da1ef442594eb08f214447748e2d0a0a531c77d40998c6201a423f8df50132389421682c91d7138962498ed30cba388633d88778cfe137e3d784bfacf61a9a04cc47f1bea026476794eb109e21c40c7c5ab0b4a1a7c08084de813311fc6fa80050bea01a422d8dc90d3e223c0c78e4f0e1e0264755929f1c4911fe00285f508fe0aec16a8e4f1d720d2c34f82951906094c43b8dc888ff01a425f847f1a4b19ec33f87af0c624d8a23fc5ab0b4e1694329865b0cba197c7698e89013a11fc42c884d10de53ac7678d251c42037a692ce6b2be63492735c5ab0b4e16a42d28d9f088e364a692c5ab0b4a3ae4a358e6b088e32446cc84031a4939ae2d485a51a52325c2018daa897f01a400285ab0b4e16a473586530bba196c32c865d0cbe3b4c744809d08fe216442694eb1d9e12fc9d693a90a5a14dc6d286cb1b4512fe06f9473097e3a4e29684509cd716ac2d385a90cf619fc9d680df294a14b42c88d8b29de1a2c25f47d78cf619fc34587af0e8e1e54380956e813300d42d585a505760b447448eb90d3e040404c81c309be1f5c05f4e3f8bba19ea0c7c5ab0b4a040c15084df031e1902641c5ab0b4a040cb98924e90e7006c0a740698c1600140348872911f16ac2d2869f1d160404b98487390e63ae2391c5ab0b4a1a7c14a82c50e46137a439c60d1c9e0d2c4398dc90c023b842f98295058a094c43bc7f70f7a53ac22d8ece90e7040c3008ee10c1a393c6fd87ff10e616ac2d2888e8e4721dc129442d8b521694641442b885a53aa034c00500d210ac2eb85d50e46127424d848f1dfe381c93c85051e2251a4a6385111c6d1c8e30687d110821ef4a7587228fa34b442858e648e47183439187d11ca51c8e2f985ab0b4a1c8c45d884310de5fa242dc34f1bf51c8e22d850b1bad10ae03480050bae17cc215885b093a00e4282843910821ef442594eb0e4618347308e531cae152c29084f490b70014282800500d210ac71f85d70baa17cc2d585a70c1a3984a748e57091e39ac72994eb109e1ef442d884108f6000c21c4e6ba98e14447094e3f8c1a3792707d4eb0a221414707442b80d200142eb85d50a0a39ac3e8848f08560d2c1a78e3f10eb3afca748ec2885710ac33a82bb0fa2123c28285d70baa16ac2d295570fee1ffc28887bd10e653ac7078e6903c216842e188751c4303ec447c69f09bd21d602485a301b654e404f80a126f2053a215c7d1091e14142ea888f0cfa10ac43a80df03c2144473448758a0a175c2ea8e031bfa40ec2a5801f09f510ae34c85050bae16ac2d280fb09be21b443a87bd100253ac2888e0f0be600fc215832706965514710488f8fa2123c01f85f30b56169474980fb0d3e0a5426f887510e62004458888f0da21902749c5050bae3a4c6fe8efb01be55242ca84fa9d2714142eb85d51d26380c2a592f10a223782749d4e924e6486c06f47d18d3e1f42740c5a70b4a16549d68d789cd71274080968c8e4716ac2d3925880d3001403486010e4538fe7018e3f1bc139a671694e91c6538feaa68dfc9c1f380c6f094c71bf11c8e6ed8e690be6141478a85d701264bc42888e3a812716ac2d385a50a963c0c24788bb1082210c425886f08f6136c26c809b013a03ec34c8e0b1d260b4c06f85950cf901a60028e0f0a0a38fcb4687d10c02383c96888410f7a212440085ab0b521c8c71d809300ae01a42208ef28127141478a92d11082212c0498e698a163c7a391c2f50e45024e2ed85d90bae16ac2d3804302464bc4014854b012611ec7814e3f893638fa707c6011c1d38fe24e848f0baa18047058f1f1e0653a478a4e0f8c1a39a26eec1dd2e0d21560918ef6887f0654b7e4005887e)) (q (ReplayFast.packedGroup 6 0x36ac3a397e30dbe337c0a883af1c3a1c6c3ca47c5a7621f1400147d79986529a3e8c6c70e46105c20884050832271465e89c31a2631dc37086d92afa1a3c159c2b30df249923e2c5390b4e16a429b8da316724fdc6ba8bb90b1604e43e285910b8a38dc101951124711f162d48bb916721b1c3bc81fb03ea1dcc6d687230822353a3abc4110e451d3e10281e28e8b296c26a8c408e471634661939a89db180c37240998866182404c44d98c12000a23dc1b30051072e10684bb0ac902969f68422812750a421140038b56169c2d280a50396000c9158d9280d312f4914878f000b08442954003814a000c00284d900d211ec25e92290f1608342b2406989b2029404984bd014a136404996ff086a072c03485a50d161c8c276868f1412243426a89da8e4716a42d287231b4d024e001800508b2114c22d8ee11bb617ec28580931e3d1c8e2d485a52dfe2ac426a8d708e031d1c2b2465382725a62277c55d0abe1e2c67644d9839600142d585a90b4a363426c8d990d9614cc6cb44eb83724f5226cc1cb000602942d285ab2be62ebc2d48d8d0a6a16a42d285ab1b1a2cbc09c85331b2e10b426c41cb8a6e14b400180050b4e16a429c81cb1b462ccc3658da5275a2ecc09c84d9077a35220e5c52d014a00142d484db039613ba26dc7b109d5072e05281cb09b6154c314ced309363bfa2a9c48f09223b7226dc0a5000601a431441cb8a7214b4052800300d2001426d85910396154c314d1fb08be382c2498f028aa7029400180691dc2116425e85258d165cea277cd750d9635da275c5912e46595a0e5c49b0a0a127424785111dfe37f471696fd1df5063e3a5874f0be105ae3458856814b072c296816b000600140528f1f031e142c770418f82d6000c0528f1f00d200149a5850f00a238ea052c45f00d210cc0e580a502d60014292818f0aa616ac2d28d670b4e35e424189db039605ac2198069000a168c29084ef0ab213b434784eb0a16130471b8e07040e03bc95392af1bad063e2d585a51ace169c6bc89db0aa6148427784ed031e13ac28580491c6d154e282850b1e2114960028069086605ac0e580a50b5616946b385a71af2120476e85a513b616ac6b385a71af2168c75c87571b061d1c3b787d70f0a14946fa81c9174a3a0c90095428a4b16ac2d28d6705a6316a052c1cb000a154c24d849f0c52029422f956d0a4a140476c462988be37d22a9c45f02d6001476e849d1c0e14140b581cb1e22197493c85258a4251a20e5c16b000616a42d28629039635c4a34845908a63c7c24d8ee0839705ac00180050b5214dc29c81cb1a6a35d459183bd0ca613620e5c5390a6e05ac314800300d200142d385a903961edc3d886530a4a154c6d145258b521b2c59d85251aa1154e2408676839705ac2e2823326fe14e429b8003000a16a43298553156a2ee42c581ca8aa7169c2d486cb0e022ccc2a98b3a8e0316a426c83bf077a304a329c50f09d6117c78f462982d600142d585a70b5216946c58d8d0a96363c3658d910f62154e3a3876e8a9716a42d285ab0a6e3632292c3bd09b113ae288850f1db913663be81f503fe1dcca8e447981de13020b5c16b000a11e426c84da839707ec0fa81ff0b522ee459c8c3b027202e40e5807926f9136e2d585a90b4a363429b85911b1e1b2c6c844d9800a000c23c854b28d211ee22984591dc2141478a447982d6000c00285ab0b4e168c2d485a51ade362c6cf85c30a6e14e46d18b330d961b446d28cdd275a2ecc09c84791b42135455780ef0a9e130422d8459221a38ec917968888f305ac2d485a7000a16946cf85371b461b2c6d286cf1ade159c234800300d211ec22984591dc219cca77849d08f111ee2d485a70b56362c94080a908771974245416b800a19740b58485091602a42d385a50a5a14cc22392810b3635e42cc8db1098236bc36884d52f4a153c67140ad815a122a215c3ab249234220b5c52d0856120c00280690006197421d85530aa2152c28885051c663c5421985a30b4a11ec701849d13b610fc92386770ed63a0477787950be212e40b7852b040a05ac95781510a9e4a9c6e9447b83c201242d080db01de14d422381510a9e1302215c0050cba10ec2a5927908561274329443b8a5a10ea220c0112dbd10ee2a5800508f6110421d842a888311ec00280690006152c26c865d0866110226cd36708be3c542848e3a8883111c299800300d200142d585a70b523b8476c8ecf08ca1aac6e4805f088221443e284eb02363a6c125843f0a56084492d84c088771974219800300d216ac2d2848924f227a46ca801109aa10ec5538ee108ca116421f95dd0a5511ee2a8865d2762000c0348489002210ec77084330b56168c2d289e9248e10fe30f87010be110b61de8d42885716ac2d28d670b2214bc6b686cb1ad5005602780e280070054001418f8d1e12f426080a501ee00a204cc65d0be1005603480052696184ca23959f298600ac229818f013214242878014831f37846dc8df91bca10ac42d401588a601a49a580112986511c30985ab0b4a00544478dc11ca603fca7584db10e2213a04cc5a91b7a384c714829b01fe22da00ac88f1bca39847328493115e395a001c099000a0054216849d093610fc28885f50006063c16a80a50a0a197493c82bb08f653a443a8e691cc201240f0834b01b6) (q (ReplayFast.packedGroup 6 0x464786855301f61d5c780848f095610e4a5a884910860a4413e880110de3ad473f955709ba019c31186992aba49dc11e4757ab6600322a9c5b3001a16bc2a98667a50e3c022a9cf0d08ba3bc400680410bfe00fc08c848f095610e4a5a884110921ef440095272aae39fc033862301220a4475a81932aba154c71c400d9c121d5c6ec800d0ef23b7a11ecf2506723a8a030c0c32a16026c74886671e0100363ab8dd9001a118c66a400d8efa1d5c6ec87d11dbe00342fe94c51e490036704809b0eae37643e88edf08ae3bc42148037023208f412a87ff108a045c0068061022a118c706484588c60b2a3e8c7571bb21de4704477dab063c023bcc7731e4a5654789850708ca0b2a3b9c5110a0a35cc71c47579c1200dc08c829301fa560c780809b0ee61d5c06147738c52561a3abc4931e1918a62d885b300ba017c51f4553866e3a8a08cc2c51d91045e08c81171d46569c789454b8eda3faa2a3c4d12fc914be30594dc89df06cc09744d98bf20a6c92794052ab50e7e5728b59026e2faa0fbc39f060a1bd439e81f72e7907be1cf830503dd07de40d882703ed13062b48f172856234a240c1af0466164c0f3447b8ae6234a224d461035a4b240f380492b4910b62ba854683ff222444041fb8d2a1e520fad31f0d4d0016110927e800716ac00180050b4e07fc2d4852d1b1507c60f892c48007112423d81ff000a000c0fa93ad27ee06bc3e887810ac61b942ea9279273107d622481ff000a000c0fa87b10e8e171410185610d6e14b49a641f583fe001400186c70ef216ac0fd81f50ee616a4216447b83fe0014297854a889307fc00280030d8e1de42d581fb03ea1dcc2d485930b2210b629685391b222eb459587571a8110ae2c8923883ff16942d5800508562ebc0ff8002836f06dc23d41ff8b5216942d58d8d0d8e1df40fa81ff0ee614cc29a8d97165e04e42169584885716ac2d280050b4e364c21585951b32159c26c85a91b1a000c363877d0ef21dcc29985351b2e2cb4597875911ba231c389839707564924680442b885613648fd80030856488c0f5442b800600142d585a70b4a364c3e881af09b227ac4f485a91b1a168c2248d6708561c140f48231154e13546ca8533263e0094ab386e48893000c00285ab0b4e16946c987d1035e13642d585a5000a27ac4f485a71b26000c6b385530856177493c86288857063c04c8562804b1ecc3d786e4800b000c0128725089200143d78558800b000c0128725085600143b487b885670acc29e4005800a00940018cf10c121d9ca6e442b800a009400187b70f62170467884812e350016422802509de13042d385a50b52367c1cb87850f06111c29a8005167a5adc21544c189de00943c280030d8e1df42d381f503fe1dcc2d485a5108a367c223853509822cf4077963f02062ada422c4ef004a1ec438684490ab2000a277c02509de169c2d485a51b3e1ed46d144ef8a5a009400185a70b4a1c946d84449804a1e143c180030d8e1ae435b844909de1ed43d882b30f061df42d381f50ee616a46d28d491b462114aa585a90b4e35241cb8875074a4d0468148458b4e16a420883f91766481469347c58eb64facb8a44ef8b4a11242d380250f061e1400186b70b520acc6cf44498f8a13bc01287810f0a000c35b8449293a3a0c2b08203041a13040fa87730b5216943b38447273e36ac5da8d291562162cbac47c589de00943c0878500061adc2248561041a13042d485a5088e35c2277c0250f021e1400186b70396175c3db87b129b9112601280030ed21de40fa87730b52169422484ef0b421f1439287b88f8b36ac36387b31b521ba46a592032f822134470883d2e2a0ef41d28b3526c23412277c5c10049072e25e81cb10ad112601280030d6e1e143c182b3888e001600284c0804b000c2d385a9276213bc42293ad004a2ecc3e2859126fe28f426a8bb70d161122012d3b1056613bc00186c710da1e2c42d85c5040608dc44793bb0ac21adc96a802509b21a3a447c77d0b4e07d40ff87730b5221d4b528b3290eb169c2d48d49077a2cca436c0030893182400184ef0b46216c2e2820710ae130422497c525fe316a42dc8450eda000a42cd66b10a30e9446e88c72d25213e1d296bc908b000c159870d09b21b9435986b50b4621143458794908b548400147c58b522e82277c2b30e1a000c27787c48fa31ad435b8e828f8b168ca90868b2f8a156630486e489df4ec4001876d0b4e16942d48d9f0e8e27dc4fc85a309de12046b887c5176a162c7638559293a1f422accec70b4e16942d48d9f0e8e13e42ac83ed0fa334a41fb8d4a8f8b1d1c30481af24361adca8885f10d1e079c10397b7098113be45e86b709dd14960dc875307d90ace3e285a5276216a41598b350a763382159d3b10f8a33842d385a50b52367c00187d1176a0acc66f813b0a4a36ac90d9511108914963aa87c52762000c67082b309b21bb429285a32f890ace2d485a513ee27e4363877903ea1dcc37086df0db236ac3478d4b05662134470883d11820ee461b484d8eb616246b842b38b5216946d589f713f2169c6cf97c1081e325c159957c8fa316a42d287d11a9521162d485a513ee27e42d38d9f0b461d1cbf197e10f2a341438d839d1c391f4609c81bd02f216a42d289f713f2169c6cf87790b4607ec0fa87730fa2) (ReplayFast.packedGroup 6 0xbf45254dc185b25054adc4dbd979e0bc46074db9881a291a6d8d26f14b536be36d95209b5b0aac16b4daba57e17c432f82e494df2a4c52f82eb14dd0e1e1c3964c960f182435b802495a33554568813d160d28a65148ae49b530be4acc4da786c20f4a6d2d4170462085c08880cb02cd368e32c865f272534be5eb8bcd168a4bbc5ee4b8dade6368c5c684111a5d368e1fb972e9b430a546f44d5da7665bbc6ae4d4f85f20bdc54f4a8d951a353c6074d9f986213346204d9782860daa6aed23505c52c3e5878d5d07460e746604d93875e591a514ca2905ee2c6a6c8ca1915b60bf457246dd8dae1b742f84d8f99ce134c53d4d5d960e0e6458d4beb85ee2faa68dd7af1a360bec17c8a929a372b0417b8d5c99f34ecc91a4ca9882e346a587cca9161e0ebc67c4d8d857603726c5c49d007210e26c4d5e1280a3a2a6bbc7b303e935d604d80c29ae735cc8448289219135ce14a827d21f535be6b7829504fa440a6b7d0d10512422a5d0c5e5174135b61448fb69aa3273417d88fa9a9f0bec69d4d4b9d1a03726a4c4c9185d350e07780e9091135063568308800f17dc0034d29a2ca12747ee4d279f5212748544d258072344e2fb861929cd34266809085051242b2682c7af0d4d340e5e78c7305ee299a680c29521d933c674680e099db033c2204ce394a20e945264ce18f061e3c3534cdfab72029c1734c7baa0e4b441778c7a99bb3a34bd94cd58cbe0b4c33c4cc3a42e316c924934299771db4b8d4c9782ba4c4428f4c838d165c0263bc0ed05cd262e077816a82fb05f40478b0117c629f41df898b198218dc1e9845b08ca45944c58cc128d232ec2638cb882fb262c6608537197e31dc4c58cc1011e2c0429b8cbf044e2f8c03b8533197a05740be8b7527720bbc6274c7789a232e24c5d33b0d1a2edc969826b14fa32fc4c58077011e2f8c58083bf18ee32940ad86f5289931de5db8a7d1316023c5808be3077e0f4c045807708b629f434692d3197e2c0499d938f131a11e465d8c77197a0574a3a84c5197131de5548b2f056a50724c5cc770f5e33143c1868d25a632fc5db8a7d267609ac9c782a501da26344c5811326aa5aac087821904622c041348b7524be225c449881f104e521c9f88ca5195a09d415b8be307a60e44a488319272931de34692d3197e2edc53e933b04d64e3c076898d13164d8c90c86310c8a197c2f88c770e06329497188d926aa2c0263bd3630c8a1a3490c938f0cbe17c45db933b01da31dc10481130222022c047808725c6028c1e9928c98ef191490c865f0be2491c35e94631772043cb5496392f3a4b8a5dcc65f05a622825dbc7b30c9e4d8a5dac3a919492ece384941891c7238c9094bad888e11e25d0c2af258120ae1ff830524d620ac9c44b9f86be0d649244b7fa80e3a2a5a1c61101c5122e331855109152cf613d806b05c92ceea9287fe96730ce41a5834f20712cd659a8337069244da59ad059066240fa599d19d0a2245ea1e3c6ff078d2cc60d18405039d2cbeba892488ddb17542f286ec96572cac53082fd18392cae17c82fb15292ca65bf8b912e962e1a591c30522552c862d8940c95731af41924ab58b164ac2558c5d70ced2abe33a971683e711ac39f81a727b6152444681f310ce12d2554c3d3249128fe11881e6947b34345a149f780863a523f8c41f02b61fc24e1c9c316822c942638b2e93872cc459049bd8ad611ac2a4492b8e060e4c1ca830f07a51526222942b0a9124a6234922a922b0a2c147871492231d34b4a48e189a64e0a460c79b295922ee70a85d11cd907de1ff81f6916f3d04bc548afacbe3622447d6b7290522261a983d2910326fc4de802890eb24ac494802890db21b4b5a8b2890db0ec41de8b02860f046c183485b90b64d74867485b89261274860484d8f120fb2422d64f042d20164028fd11fae123c7ea4805900a454c2499150900b1274a5d47d1abee535a3bec5f72f1d02fe01b825929aa02fa3bcc6010cce19da3b9c3bb2c411d5e5a183b91ab9199e2ee85d50ca118a62f485db0ced154e2f385d90ced11d612497ac88ab1edc5cf423d82da590c08bc6ff0721031e3c583ec80c3505c0f14035806a070c063400d880a343a000c00d0002399c03097951bb100360008e67001a1f6cae68e0d1e1a1e4c10a87870412083c353869f05aa044470481e51d9204040e18a4280c30004733800d2b9a00bc3148077022e38347868793042a1e1c10485af0b661a9c089869f0542040c5548911122a01fc55c87cd0f7611d43be400d801a11946ec400d9e1a199c704810108aa3b7c01c8553001a21243ee806105923b22006c4551dbe154c0008e670c0e22ec2fd823d1e4a5654a11800c8ccf000497d8e668aa73c3424e85531c11118e027929488ab560c780944708aa3bc478684ab042a08242d98e090926044423192431bb1115e3c982152fbd0d8e1688e8e847b000473387731e4a0d8caca800d9c72141c7894001801a38342fc8cd500021a7c786411989a23242006c23d08be3b7a000c00d047a3b7cad98f0102320aa431d88ab11661ef44008255249e00046ec84571de222742558f0c847b003411e85531e1908f611e8dd90bfe046414994b48aa716bc2d9848f0ccd08f62ff803f001a04642d785b3047a335412a87ff108e10e49438804847b117477885ff007e)))) (q (q (ReplayFast.packedGroup 6 0x742ec85e70bc2005c34c85470cf6225493e8ab5131a153c173939305a20b4cae9808f04f62ce60a78f46938b249c75f89c10446005c21989bf2dc611ac4e289cf271e19cc1b1918512f60b1486749c59d7e27044df846b124e5b8c3e38943139615bc11082230bb2179c00b86990d0a1e9c2a3867b03e622544d5885f278e0aac252854f0166099c16b49279d7e27044df8961138e11ac3e38943004e005c21984350a7214b4493814f138a04e468549618b221dea3e3c223277217642f3867f0bb2179c33d822301da1f1c21995f3138e2ce44bd8ebf138208c401185e726764e3c15c89bf12c24d14b51946108d626341c3824f1cb12ce61118e910bde4cea59acb39166927461c2827a93331e3c1714933926613ac49248fd9346520c4fc48b9a906266a446c7a30b6d219e4338a0d0f4e2842433c7a10f46282a430c43313e6281c507949713c5214e4298a0e90bb24fca41894890a715bc50347c78046179c3c5874905720b923bdc433086a55ca3b8c4d3099227aa3aec75d0af6161c500475d929a15b44a546fd8b1a15fc4a644b1a02e03f47c8422384461a3445c42239d7e270447e85d9002e10cc21a89bf099212c44e58223135613ac4e3846b0eba1bf405c80bb128625ec11981ad055640cc1f482d706ae099a3aecebf1382088c4d589bf086a10cc27589c708d623f42648023002e10c406e80db278a2f1410887890a56271427291d68dfb10cc80144a3a7de036a111c4b1139623f475f89c1137e13241118ecf13a5088e11184b1139623f475f89c1137e22e4011801708661cf49f7894301b6087405c858f080a1d7480387e908d6209c42993bb138d088e25889cb11fa3afc4e089bf0dfa274c11184a28dfb23f44df84c91d9d128e2b3841d1d7e270407385ab086210cc21a873d0946250c0d184050eba1fa441388870f8e4f6c0ac89c710a615943c4852b138a057476444a38e7a159c75f89c10992039c2c989c708d64f6c446888710c2219c46b84b50ee2128a258c8fd1d7e27044df84c9086610d41158edd0ace3b7c4e384eb13561bf44e9879d0e7a111444a88bf0962274436587588ebb02e459844b19172193c45c885d1d7e270477284b10ef63b742b388fd137e132411586fd13a61e742228895117e225c441843508663b7c4e384eb13561d744cc93cd0a6627123aec6ff0eb93b9676e856711fa3afc4e089bf099208ac37e89d30f3a111444a88bf112610d42198edf138e13ac4d588b90b5652e43788dfd13a23b944e286f71332193c3aec7b30e7a1d743ac83ff0d8e59f44c64ee59bfa14cc4e84dfd886210d437a86f31332520c4e246fd886a10cc76f89c709d626ac20e85af1dba159c47e822b1d7e27044df84c91172039c2d587af24361d1c4a1879503461bf44e887a31bfa19cc4bd46fdafc21bf44cc89c502c64fea42ec8fd1d7e27044df84c91dba159c073822b10ba129475f89c111fa039c4df84c904563b742b3885d1dbe271c21984350172250caf9956113a61ce43ce8445112a22fc251c433086a128c3ac8ee18a0a475a76fcedd0ace23f411585b51d7e27044df84c91172039c29f846b10ba129405d95df12f5217642e886110c62264ad584b49dbb3afc4e088fd137e132401180170866525c4e38ea31286036c91246d3827a1b4cb304ed3a32e466c27f917c9173273c47e82f512f63afc4e08685099e26fc76989cb0f4e22e42a98ebf138210d490d9459138e26ac76cc56b03e522e63d388fd045626fc34284cf01ce10bc21889430b0a02e43ef8077293e22e2769c8fd1382273c26785531d9f26fc47e8023002e10cc9d684db1286036c4e380b92ead088e1118ec98a72249a2c9c5931d453b1e29b89d09d7f1a5c75f4ec385a2493275fc431086612f275cc42f086a3ad68ab91690a0a45ba102c20b040a079a755c64f08cd3a9634584bc9ccf4fbca5288f10f6e14e448f85c51286080c29b852d277625444a4894b0f4a139473382f10d9624f433989529d4706bc9dd4e9b8b1215c45034e95a75a154a748c5d90bce19ea745d2d70e920d6c3b74e8981f248a2740c22f028e079a73fc30b022d39ae39d93730f321b2c443969c9cd31afc27a4e678de60ef4a49848d0e253996b0a8d2e9c07380c6124e61a42e4eca72bcbcd17ba2f6c729ccb3178d393e65192ef16dd38ee117946e945f2d9417b8a2e996f10445944b9196522e4465b4e39953a0bdc69c4e378b1a2e92719c3f92eb538b68b390db067a464a714cc27181e0bcc5e74dd39ba6309a712ca5b05fa305a70ece1d06962cd270ece1d20560cd480c4e1d86660d348514e138ed61d943ca4e0f8c1236aa705c405242938262aa81ba9c0f42f414490869c072d3c9778c2a9bfb068c2c28401017a00126fcc19d1a0137d68da90770a0e47a26f8c3f9295937b607781109a13161c11093269a033404b168d089adf35cc6b784971adb37b413e8d6c9bdb3f0c14a8fa49bd72cac624439d875e0e745f94ab394ae304c17e8ab29bd3196432d87949bcb056c1d594809bc315fc6154ddda5de28b26edc3b717c537662e995229baf004c0484dd38d322a3417e8a529b9f29946a6d67b18ed2ace6a68c3905ee2aca682c68d1a0937266278a6305ee2f1a5f5cdc917d536466c882fb05f2288a5f5ccc117d629ea6e4cdc914e60bec5f14dc985f2) (q (ReplayFast.packedGroup 6 0x1ddc1ea867313010f561ea8eff12150f561ea80230bce0aec15c938e8eef07cc3bb82230ad24cfc449888712324f6c20b88c0923315a429f8431086a239c4eb948313360e94937867307ea25f2460c53f11ce35041d2867324de0fd44bf477783e6088c1ea85eb0bb2008c2f385e10ce6260c15c82f1271e243a30dc4e51c2d07ce433841d0a7e10c421a88c103e627744ef87eb13b2240447385a50ad21cfc954891913ad07ce0f98ebf0c3507ce11188670eee07cc50182fd121524de21884350de61bd44e948c18da6186c2d58867083a14fc2188435044623044ee89df0fd62764473822d0ad21cfc4eb85bb1233520c44995bd1335230611186d30c36219c3bb81f3115b280c11182f912d507ce456856b098a07ca456c41d0a7e23f4ba447778eee1a145058a03045a13140d389bc8c37219c20e853f13d627bc4f389d50b4a239c26885690e7e35042db86f5112e226c45488c704461a6c7c3453f8866186c50689e10afa2464456853f14221344b2c8893112a221c45f8989137226144608936931314fc2a9853f142222b4a09822305560bcc4c449858c3628344f0853f142213442be96591126221c45689190866270449bca152be628149ed86d313e114fe45689190c3628344f0857d086210cc21a92f513e2131429f8a0509d6486c4dc8a150f3a599c44a88bf1be2088a29fc61b123222b4118853f126e16640768d0512a3119408949378862246497a89f113c2186c5068433292d22b648c89e10c36283421884331662166c50288ad25ea525c4f848ad92a22cc450281a5126e22b430d8a0d123227842be85eb0bb2179c2f08a1110ce13440028427027a29f42a7822322160bcc9e38984966324dc45689510c3628344f0857d086610d427585ef03422cc4433930100092cc64dc89370c3628344a88221123227842be843125ea27c4262930127c124de456861b141a254448c89e10afa10cc21a8223267e225493e8b310b3613ac2f789b92216082c87c933524de24dc098839726492cc630d8a0d13c215f445689190bce17642f585e112a202f44c28223267e225493e8893110e08843bd8a0528b629f42a789cb13e24f6ca0089b8915b186c5068951044224644f0857d086210cc21a8a150b4257c42a98893112a4bd4443927d13e222b450284eb277626e4101820d166202cc08849739ff2404c28290169233088c48c82f712e53bfe17882229df710cc21a85652aca157277ac42f086a46bc28891e89de341dc282905c8c37186c4f04ee9886210cc21a906b20e212ac83349fd8a2240140f0906a8c3727f430d4ee58a62053a4fecd0b1dc9186e772841713e224642648023002e10cc21a8ee913fa475c2358497140a186c8054ee99dca105c4f889190992008c21780170866469c2358a050b26254406d80b91fe927f677285eb004e176400b85050a0e14e429689fd09ca28144b08e9f0dca053c83b4ee58bd6008c2178017086a284477289e11dd228549d689511de2246406d84d50172402c7fa95171de714148084ef19dd228544b08a0513c228442188433086a5bfc4f884c708d6475c272852d13f93ba63aa85529dcb2844011801713c2154c3d88961275a4dfc502895101b624642b880b909aa403276fc433086a52c276ec54f18ed3b3e11395ea9033103440c49cb886210cc4e54ec9881a088a498c7a312613b1e11880d52ba51c0621884350de61c02752c3b3077e29f247ec431086a1bcc37a88fc926710cc21a89329bfb10149994d41886210d44ce948313c9342637a86a11a821c4a65bc4eb13751fce3d18431086a1c4c3f987018dea1c025c8c431086a1bcc37a885c93eb4cfc11149d393ea520c4d049cfae662252358c3bd04450c263588308939703bc26149c7882e19da4e2c497231527061fc8222937f009c00e8023002e21d2456c46b115926ae1078794902b17fcb1d43d78dfe0e3a184c11b07ae0c2440a92b8931b0bf4111497b89a608ac9fe494389d6167a493ccb7172122062a7939290a71084111482f8bfe09523f5c6851d7e275230dc59301b508fe30d823e8f8f54a40f547019352520c4ff46d3886210ccb7f45ef886610d43804417886210cc75242239d7e1f1c49389c11286274c2d586d3139e1a143cd8223082e26ac39e89bf0b1e230426388d71a1252e44e58dfd1d8d105e11189270f8e274c36989cf1d7e27044a18027003a008c00b8433086a13ac42989c68447088c3e38927082e26344e9894301da101420c89ab12f64f1c15582e10f160fac18585ee8da7249c11187c713a6250c3698405083226ac9b7897a8da71f1c11189271286342c4e58221271e0a944e98027003a008c00b8433086a1b4c41789ab09d6271c39d93af11011b4e1118d0b1d7e5b8a20bc7c7124e250c21a84330fd613ac4e381a513a61cec4e289cb0f3a105c11086d2938b088c4e28d0b8d1a4b4a4e2c7c7124e10d421987eb09d6271c4a189d3082e3afc4e08027003a008c00b89cf10a74e7444047eb8446249c2ec80230bce1fac42982b9271e19e2429c92704465ef42a947eb8f8e249c4d589d312863afc4e596e30fd51d763ae885312a5249e11180230bce10cc21a89c5138e13ac49389cf271e19cc15c4927938a271c3bd89bf0e8e10cc21a856504061db42b384eb13561f1c4a189271396088411180ed004e) (ReplayFast.packedGroup 6 0x169a2f0c5890d961e6423d89e527b6221c2d3c8d70e4511ee2c4873d08f50de629f81cd0f321cf421884350b4e17842c989d90d9615cc1bc948313ae11ee23d8759910e235c3ac4379839a169c2f0853f0b2627644cd86f506f2275c29885730f3226fc1d59693118a22fc391d66b04451c06365879908461f1441b8573118e24dcb4945e1834625122d5c1a30a7e07342aa894c8b4f14fc0e689dd0aab11fc11144c387565a9a23fc73d045a38ca1bcc61b03fe11ea0e6c00513c600142188435039a520c4ff81a312a614fc0e88379140e239c46984e5141e222c441949309850de600281a312a607442188435039a520c4ff853f0b5e164c0d78ebf141e27cc3d184c50b6e225c463822306f224e41178169042e25d407682f712390de611687a3077a59da0e8c5671d463a6a0e6c1a3000a254c0e68a0f0b26278c74d80050346254c0e68a0f0b26281c29f89a91d7e27cc4f1870127b6222c4418554839b00140d18953039a14fc380841d086210cc2d287a308fe281c2b488e713fe074444988a70d060de425e89f286f315a447389ff03a20de4449447f8a7e1e8c2d280051352068c4a981cd0e02107421984352ac23a8c75f87810f16159c4f989e3098a16dc44b8893118e229c3428a13044611fc7c345558c3612ba1bcc88727b6278a0e8c5bb044e14d449c41cd886610d439c873f2ac2281a0d1c1bd0bd6176400286e50a7e009c2178017086a08740d1859f0aaa1cf420281d113b207341bc8e6b029e14c44eb41d18aaa101439e8005037a068c2cf821d0bd61764372853f0f3210bc21984350d96478c8f991bf0eb6125c28381d111bd155600281bd0346167c10e841d0a7e1c044f18a070e7e155450787a3126222944498683110e4f6c4f989cb0bc1155650381bd004e005c21a8539029e24e409c8b37095f14b44ff41a383461cf411187d70b4e001410e853f095e130e29c8938843b162c2c689e283471f5c29f8431086610d42aa821d0f121e3c2b2855d041a159c0d185a7098616ac9524555886610d43c085c10ab908763eb8433086a15549dd85650f16068c2b385a71396001429f821d0b5702cc68585ab0f321c8c3f688df2cd116ae002841d0a7e1c044f98a130b561e84342877f24fa1c8e40b8222843b154ca24810e834706f42f585d9000a1b9429f8023085e005c218843301b608742a984170346247448286cb2002469424b849d23b9068e0028553082e02e42b381a30bd6176400286e50a7e169ca5387ed11be10cc2178431086a1d7c4f984c92002402c2828ff4843b068c002853f004e0074011801713c624043cc84050d960874391853910e915563eb82030b8a1f5c2d780050aaa11542a947d7837a00142d08efb27761e2439c85e10862082c21a852b10ba14f22f0c5a70346001429f81cd0bc2283c487858b0f321b2c3eb45e183461e8c11088e1287e24720e6c53f13ba278c110975a800b14fc0e6877b0ace1fc400288b91152178245cc0b30446087c1fb83bb2e4d00163f881cd0ef6159c2f781a112c214fc45c80b304461e941fb800512d922e62f081cd11534a942f747f18bc207343bd85670bde083421a921b12c2107429f894d128a22a43f8893a915310c421984c52452251a3f8c7a30b6e225c44f88c70f462e440d0885d123e089c3f883bf03fa1c4caf586c70a123bd242ec20d276920c617b82228fe31694218843525ce1fc442e45e18bc210d40e6921b11e2088c17b893a8bc31784480822305ee258a2f0c1cd0bde08344b084310866178491487778ee2243c26289048bc314fc45c81cd0ef6159c2f781a112c2088c10f83f70bc204c464c890f05ee25b22f0c3f70046073400b84352436036c3bd856712c214fc2f0890f24de0eec47945e1885e10d405c93028b4f0fdc111442d8a5a275a1eac52d13c908de2178433086a46ac8db846b09ca27920f9c42f086610d48d591df0a0e41b20e6c3d503e61ec42188433275a10b42e2937f0446081c11b92290b4e07344a388f10ae211ac26491d8839b088c1fb85790a7e17ac2ec85e70bc20734257892f1dbe24b2257c7a5095d169e29f87a5004e00740118017128a21d42ba83f7095f0ef4b1a442d83e61ddc21689df0446342c339890105e225f2216c7770ace07cc9d683d50e7e169c20e853f086210cc21a8ebf04461e94216894f13de073423593db13f65cdc41886f3238a475c25788a8885b088c2b381f3275a0f542f58d0b0ce6545c21688f105e224f2216c53f0446087c1fb842d10765c541dd895705e223ca0e6c22307ee087c29f87a5034e10c421a94830a62269c211883b0fda20c40e693db027224b245cc7a504451dde29f87a10ace07cc9d683d50e7e169c20e8431086610d43bb8945172222b4454969b1062251c4698069129122b621884330d061a1425e89468eef1ddc11148359fea3bcc80547eb8f4210c421a87eb11521bcc37a88b913ad1dde3bb82fd0fd30be4479442d87ee1cfc217843508591dde3bb82f912c51dde21884332dfe0fdc10f856707aa14fc3bb80b3102e1fa493e8887106a4f6c4699715074a35023bbd6dd03e510b63f68831266a10b4098850926110f561ea88ac8a9746348bb850523250f560f986731302105c4f3843108664eb44a5840113b25a442c580bd0a96400421784351fc214147f441f383e6))) (q (ReplayFast.packedGroup 6 0x225442f81a30ce606920d1c435086613ac4a08979017a129a099c53f000a10d4219810509d626d43d185eb0bb210bc3728efb13761ce436581a3236904160d2841702660694002853f0bd617641bc87a30b6e225c44188c7020a26bc4f3847f0b36166411187490b521b1c37596a3133a1bd41d287128b531d2411781ad0046005c33985a90da226440a396a303c6267406e86f50c3603b443c89e48b5310d429a89e50a8b13948f4447f8a7e1e8c2f585d9085e11fc37289f30d961cec0d191be88ff00144d781a50bd617643a487af08fe1bac3b7447f844619cc4bf8819128e06b474041058a7e1e8c2db8897118e207c09981a5000a11ac49b89b3020a26842a2847f129616a43a487af0ede1b1c3898633874a088a2d4c53f126e281c427822288ff00144d9847f0a7d15164d08005136614fc49b87a30b361664a30822306063e1c1d28377051225aa082c00508d626cc099853f0a8a18cc082859b0b521662082c53f0f4616dc44c868112163bfc4c080e7045600144d981a50bd61764011842f002e11fc4a580db017204147fc867300ee141437284b088ff24dc0d68e8108fd18ce00289b30a7e17ac2ec86330b521b942cc8a070d9647b2319c53f126e10bc218859b1296023c23391b10c62141498d45a98e9224dcb51847f844611fc4c9454588d610c421a853f126e1e8c2db8897118e04cc21785451216023c8f284670b3618c42d487148a8b11ac11182f712d504ce0d28005082e04cc496846b126504ce29f81a5082e0de4099854508d6585c6a04545886210d4bcb89a086f3280423589ea826714fc1d586f5034a1a64002842f086210d43d185b728fa208cb049663112e04cc40f88c71a12592c3898915102617d428485110f8254bc8d141a5800a14fc219843506f226dc2758a030a8a219c50581a52e6e15c42178431086610d403489ef098a11ac8d385b7263218ca0d2c3790a8a282c21a8433000a26dc2758a03086206944fd806913de1314a4a4633886210d4a4189a50dea14d449a815b075652f438941a58a7e0de400289b7086a10cc2758a030ae206942a28a0b0c6610bc31a91b72b3646ea31ac53f06f200144db8435086613ac5018571034a151450586330de606b42f585d90bc21bac37292d727163b8ca2f89a502c6088c99e83a5209518ce3798435086613ac50186cb0da2284c4ca87492d46269430d887f112627d22f0c433086a478424791e88a8b3a540d2c379086a10cc00289b709d6280c2b8853f129e06942f08a0b0c6627bc235852d2e6e27ec2a2888b110614e4a4989348c670de421a8433000a26dc27586d3129e008c2178017086610d406d8917017218ccb9b8ff7200a123c8054633886210cc21a80688bc30de421a8433000a26dc27585b50b3610d421984eb14063afca4b89ee8b53088c29f839707620eec468978712b205a4b954553892e46d210ec42f086a20d20e8c21d0b1207444a94543a2be3f6a23dc42f086610d48ef91b7092e404a20ec539029d0de62a9853f083a10d421980050de61bd423d84eb126e1dd4378843106f216a4b66854312ee267c295820b2835150e29f87a109a215f42db889310c610c421a9483131a241c36982231a8208b423593a7137911ee21884351362520c4cb441d800a10cc21a847b09d61074111447bad9a088c17c847b12ad11fe1d8957888f714fc3d0847b0aa600142d484d10aaa16dc44b88c704460be420d88930b4a1d542128433086a178438887130c6a1a6c3198421114e11fc8ca91870a861abc32a88ed1145178623d855304460be42f0847f8b36516423f45e18a7e1e8423d85532d9a16a426885550b6e088c2d287550d9e10842f046cf885e10d4364d17b0a0a46522f0c53f0d921b3c363822305f20bf420d88930f420014212842f086210d4a458eb90d3618cc45385e102f2065c0ce81f32566202432a94f1010657fc3e682d10f7a1d04891846b2abd178621884352f3116ae3c4876e8b53088c2d3c2f912d915562be8571140111fe002895c88f7154c1bcc3790446001420ec2f912b90de6748837928260b4ca2e437984460be417e83792dba23ca1bcc7b10046005c06d937f04463a4416993210046005c06d82f90a7e17ac013842f086a545ca00959d0a9e0554190837d116e0ec44ac41cd9be24c5499f41a38b06123c4e79666800b14fc0e683790b121074002822308fe23f43cc847f2cd621444d140058a7e00140d181cd06f210742aa85930b4e11ec11145a78b121b2c3cc873d0de61bd449b81a70e0111ee2c486cb0f3259ac46e88c72d260e9449189a10a6211ec4cf45558b121e645c8893f10b2088a20ec379039a162429f86cb0bd6176400286e5004e10bc00b84350bc210747518bfd029e14e42d5441d8aaa1784218843529060de40e685890a7e1e6439e81a3083a1c8c2c989490b52169c45386830b8222b44a78d0b0d4e14e44788631123e3c1449d4723886210d4a418379039a162429f86cb0f32088c23f966b13f22374463947f077625b22aac5e1039a14fc0d18b910b26155447e47018e021d649d047018bb2179c23589c71a8117861bc81cd0b1214fc36585eb0bb20014372842f086617848f191bf091e47b22f0c431086a520c0e6853f06f200142cc85530e7a105c2f082231a160fe448582290e020eec4b545a78f32) (q (ReplayFast.packedGroup 6 0x27740d2887509d615a429a89d702661bcc03e8901045616ec44b888310f607cc28e89450b36036c0af8161236e404c01c80b7016a1f0c3dd87d91082465421c80350bf6145203ec01d002e0414013802310ea14d409989d7034627740d2856900fa07cc44b89f483e7041400289ad035a01a429f86f3034627740d285690f4617ac2ec8435110621ec463861b13364e2c375898f0da24664389833f0a2901f600e8017020a009c0118875011e03ec29f853513ae1bcc09981a313ba06942b487a3086a10cc00289ad09d610bc21889450b3624c48e891b71f16225c02f807d118e17ec2fb8710834714b40d141d1a8be079a0d1c069020a4eb40998ebf13aa14e40828945004e0074011801710ea053c09c8ee882670414099406980d204144ee852d0345073e08289dc80d3073c034873b034901a629f81cf00d215fc44687a303a2273a0e7c1d10a7e01a421a8433000a26ec2758a070ad2223444b88c70fe617ac2ec86e5086218cc4d494830a8a27fa0d2c105000a10cc21a89ad09d627620d1c1050a7e073c03485eb0bb21b94082843523d204ce0d2920680d301a410e81050a7e073c03481330bd61764372837903e610d40d191f283e7001421984350eba1bf465b41a3826601a40d185eb0bb21b9411b84ab06f2001429f8433086a3afc4d784eb03e50de62f585d90dca009c2178017086a0de41ea84ff083a2ff21eac027002e10d48f9850d083a41f21bcc027002e10d428585050a22107483c4237886210d411b850b0a0a474211bc431086a0f52034c133034617ac2ec86e5086210cc21a823703a201a411985c50f0a12f41bc84ab07ab474c27f91d486f304144ea4069820a2774082823713c6074475181a30bd61764372853f086210cc21a857f23aa47cc25581f3082e5bfc034973709ae24020f9c1f309ca279a11bc1a5046d07ce4f989eb1a8227940f98535125908de0d180030bd6176437281050a7e10c4219843513c616644ec87990d961cec11b84e513ae520c0348531133627544df841f0dea0eac2569498846f000c082853f086210cc21a91d31e3212ac4ea841700d214e44ef89d7137e1fac4429492826704140028433086a04cc082853f039e17ac2ec86e5020a10bc2188433086a46948dd823709ca275403489d6846f04144ec421d820a00142198435128626b20d1c5eb0bb21b94082853f085e10cc0d181cf2359068e0828005086610d409985eb0bb21b9421a843303a2478408281a313b2139421641a38bd61764372843303a210d48f084ff0b32068a0f9c6f509850746082853f039f1b2c4f141a5820a00142198435026713ac4d64105800a14fc2f580270bb210bc00b8431086610d40d28105082e04cc37281f3039e13ac2c989bb135e1b2c8d2848f0bc214e4283814f20dd073e0d281050bd6176409986e503a207cc11b853f086610d42cf81cf06f212741ea91e1043a40221eac433086a14144fe4379885e10cc21a91a9235a1b2c50384e5095d073e09981a5020a17ac2ec86e503a207cc11b859f082e001429f85e7085e10c42198435091e124c0e786cb1ff6469433f82d503c2279c15d80d505a640848bf822320ca11c4237890522420bdc2059559295108de011842f002e10cc95e81a3294a4fbc24780db1ff107ce09981d10bd6176437281a5020a105c002853f085e10cc21a823709d6166443081a30d96123c8df4133834a041420b8005086610d43d7813303e608dc275859b0eee08c49b180ed12a108de4da84c5135d07ce09981050bd610cc21a81f3046e12741bc90052a2e14148044379a75a11ea11bc433085e07cc21a91a9275a04cc2f58027002e545c8d68509083a416a0f9c105275a258409981a5082e17ac013842f002e10c421a848f092611fc7f88ff72a2e12ac7fd89e70a1213947cd8ee513c904ce0998105034a008c217801708664af40f993ad294a036c803848f1ff107ce3bd8105085e10cc95e8133034a1ebc20b80050ee20de426289af13ce24140f9848f1ff208dc29a86732d2206b411884491d1628fa0f9c77b034a041420b8379098a279c00289af0266009c2ec8017086610d48ef81f303461394a2f83d513c90de60d284170ef604cc00280270bb2005c4da8a0113d60de476f81f3034627e4a2f83d58a6a51840a741338ace15f42b881330ef6280210ec50703c241ba0d1c42f086610d48d591df0a0a478a082c1050bd617642178433086a469c8eb81a309fe4774a8a91d8834710bc21984351dc2469a082c0050a7e17ac01385d9085e005c2198435020a068c27589610b261b944dd86cb236a47a4283841d20ed068e08281a5082e14fc2f585d903461b940e786cb043a008c00b83d5294a128a1eac42f086a167c0f08df4843b10bc2a9821c839f281c23589f28347069408285eb0346165c23f83d50ce6545c235894b039e260223fc59708f7069401180170ce603821eac1a5082e165c4a385eb0ce6545c4bf81cf817a08720d1c1330046005c0d294a527de036c23d84171cce068c23584e507a9068e0d286731216260405c8ec91fd504ce0d285670b16399a082c1050ace15543bd81d0820b001429f8433086a041427589b50f4616dc44a927d0266486c2f78941034208840d18497285e073c21389250a0e144429a89b110a652120d1c435000a486c29f87a30b6e) (ReplayFast.packedGroup 6 0xbcc61c479997a61dfe1788a568efb133cb1445cd814617323bdc05f02064b3ca9947778b1a360a320c7870f0a085c74681648c7f1e3c3c2873681071a7c08180830faa22cc2e3c6410b8e18fa0ffc6252f6d04160ff81048eeb0ec44664005800a35da3b8c0051b551d7e0028da48ebb001470746dd800a1b723adc00527851d66002975e8e8300145d0473d800a27da39dc0052e69063e002818e887f001421f41b7800a06da030c00500c107d600281f48e470014bd94715800a4a12388c005282d1c0600297b88dfb0014bd146f9800a5eea377c0050df11b4e00297c28d9f0014bda46b1800a4f5a357c0052f4d1a4e00293d08d1f0014b7b4683800a5b0a340c0050d1d19560028e7c8c6b001477e4633800a39e230dc0050ddd17c600294888bdf00149f445ed800a49b22f5c005257d17a600294628bcf0014a0e45e3800a4aba2f0c005279d176e00288da8bb300149a745a9800a4c7a2d3c00523f9169600291f88b2700149604555800a2c422a9c0051191152600292a28a8b001443241ed800a07b229fc00524f5059e002816682cb00140b24173800a05ca014c005005114c600285f08a3f147c15e8fca8a3f426c1608fb28a3b356c5cb882d1a29146e002808b19ba044228ac15d2c890f5e1258247078a0f5a261cbb307a113063c586a688f71e7c0e64221844211ea25ac79f1be111262f68448896700fc41744af878a39fa22ac5ff0ef906ce2d68454810b06cc04244ad8f564b92001c0031cb9128e0028373268d03261d380c8891b10143f7447f84561f7a23dc79d287d11d63d1932a88e30a6c349446f8d0a57ba224c703251910d614d8f388867086c92f443187e65d2a0d4c1a92e3d10be1d194b6885b1e947c3441f98b658c21edc72b0dcd03be077885687b3178c29b92aa86eb0fcc1cc8b2286e70dd41b9967308620f64266844912250dce1ba83db085e092c12382492ce652cc92682e10f1e1a0c3c5891301ca0834a2883f10f4e23ec1b982f311e90dce47d822d11f223dc2d2842d083e092c1238249226644641b990f0885b23ec47c890308660fe4baa891b2a3223fcaf98ed912110f6e1ed843512bd0f6e21a82fd089225ba1ecc42f048e092492689ec86eb10b42248a092ce6243417e89c886e70f641ed837306ea4a4a224c2470492493221ac24704924934b39843512260bdc4e64435ace60be46a84431885a10bc21a8431121910d6216842f09ae133c4f4443391f623e41fb88ee8863132c481442f81f21a5c23a41ff83fe234a216d673048e0924926842d2e4209142ed85e904920b5c33d442da75a18a2212cfab0582424a20ec2bd058e3f1a20bc33b213d0f56125824926410de60028aae850733e4ace41f1800a07c2138c6972ddd08de6c08d6b099636d2111c62325c50876b37848d0a3d07f638c87250f2907e630c85f9050618f20f9c4d709a2299a0e7c207041a079a0c1c4051989058e7f3918f038a41520afc2210b0a134c05c87de80fb15942af87470b4100d65468d4f1ba5008e6c88a28803b180433b40058446008c03e800505f2255a002c22300460bf43f4815f0046088c3d480050a7600d400e86d302c624844b28969099605749f2931700ee3b1c49d416384460be4011415f8446001429b85a7004501f6b66802280f309ec8834069a78a08349ac402382be0074002806900f2008c4d28917006a01f4369853713f624d45058163044e060c3f2889704461eacb1285be834b09ec99d41a38f664d8a03cc83103460012034c0050a7601dc0af801d000a00d429b81a500f21b4c03489ef126a26944fd8a0b1a0e1bdc11389df098a15f42dc8897103e0a1c1384079839e24d403c8916839f01dc03441a5800a10bc2188eab12e1068e5db897082c340b46b982892d1d057e21884352906008c4fd807d126a05744b88223003a001429b8a0b0f560bdc98b8917129e1b4c4f780ed2aa201dca7e93e482670b449b641058dee186a05ac58303990076111800500fa2edc00e407d8a76001200ec01d12420be449a4069800a10bc2188eaa806b14cc00240278f5a5da200ec01d04460ee411180050a6e14cc21a895d12d225b487c84c10f5624ec4b58ea32436159c0e68974803b088c1d18027000a00d411183a3004e10d421984eb13423afc4ce801d004626943428225099659744498863096a11ac4cd40358a6e268a013c223075e0ee44ac8223077208940028397061639fc10586ff2dce10d421984eb12d625d439d802712da15b49ac934512ae0d9c20786c72849009e29b8004803b088c1d183b9003a256a011cbb7000900760bc8223044a0ee475f8397000a1bfc00e96e7259a25d43cf8bb7086210d4a41800512d210cc275896b0dfe5b9c4ba89710d0a1cec0fe81f9000a14dc4b6856d0996152427284b30f92146a00ec22307720ebc4ac40178f3a4d92002c53f003a1ac400b8105128a0014034946106060074011853f006a01f400e8179034617ac0138431086a5e5c190407d800a01a43a481052d46266a01ac2270f461bd40ad8820800b041400289ac802f041400289ad004e00740bc8017037a053c01182270a7e1e8c0d18105085e10c4219843509d6166c09c858120f2418429e850529062b4c4cd40238346073a00ec1a3020a001429f8027003a008c212842f002e10cc21a89ad11d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b43bf824f060b3334179c567041e15cc3ea8e810fd5093e2d6877f1026321c17985670412083c3f6824f0faa1b1c68e83fb060a1adc0f3959f0fd10c1619385ad13b60f6c1828cfc8d8f1e3410783ec87b718243c682130f0e1e441c8839504d61b1cbc885d907b50c162d68c871a3a0fec1828e98849f16bc2d99581064e16b43bf88131af2321c2d8958b0f765024410824f18491eee2d785b12b16159c104820f03ce16bc2d995810b5a1dfc4098c87174a104c71187bb1d81208672c85411cc51fb63f685728fb31f6470a481390261f5240cd71117250ede4368d3d162a0edc65c48138ae6204c2b3878d0f0e0824107876f03ce1fbc97448138ace083c3ea8e810b5e1dfc3f987d50ace206440988210fe216c42d7958f2b4e5ea445d48218412083c0ab82610fb60792409c7d50ace204a40cc569190a093c611481782620b2a409c209041e511cacf81e4901338f413d47f38ad2332a3f4cebb09fe3b123ecc1971c8d15ce3bf85ad0b5e1fa46bc85731b050bce3bf87d905e51fc673184ff1ca11f663bf85af0ad235ec3ec8c848fdf04c4394951a8fdb159cad047eb8ace568a179c5ad1afe34e42d682f3190d1fa62bf85691af91f7e0ae8ece8af71dfc2d685af0ade360c6bc857b174915be2b78bab0ada2e8a3ecc2f31a6d15be2b785871af91f5e78e834f1cc517462e88e411c2a0ce470d45d18ba23a9c19b8e6c8fab1dfc2d787130f9316042b48ba28f8b17942eb867a8f771dfc2d685af1af22e942a081c71d891dfeac1877f0922125476b95830efe126424894471c011dfe3bf8ef9093e511c6ff47998c1619ea195c05d00be0caa3bfced509363be2356c00f2a751aae35586ad1db6569c74e47138b5a16bca1c8ba50ae22eea37bc4fb0d6e1d0c3b746e187260e541e183228c9b2c4c56583f9159918f637b8e168b770fe493745a7991634f41798d848ad7160c9c645478dc21b6429844e7844a1e9492043cf8c0e4a7a1bbd79f07290ade92780310fee1ffc3fc92210fa61f04a13836f0c7a0f3c040427780e239da12fc64d0c8e14c20acc1b90ea6527427c83ec8217304c2b385970b2a30dc61a8c21045a042c61c85471126221c0ac945904be0ddc603425f82b2304c2cb8c37045a30842b3810b1872151c44988870b2a30d4a2c8c0712524ef20accc13021630e41798bd28217097c6098597186e08b43d58c210b2a30d42b38159056e295c2798c2d098a1114449888727b6301c9c7933b28c206b49b782b5021609dc5f385e707322fda1e3c22f25f2078a1bbd3db1859097e2cb8c371826159c2d38be706ee301c3a481ad28ae097a1bbc595186a304c2cb8c371e2e224c4438c210ace4f6c9de8c2d08d20ddc559854f01dd0dde27982b714ad0566609813106ee2b84112856b1842139c1e385970b2a075c0ee8c37186a1eac9b2889711261f9444384210b4e05fc5f3815902b62fdc9c58c0727b630b46e28a57056e2aca1e3c4e70b762f4c1bb8ae1078e304c4b386750e261dbc3c487490a7e301c1f98be702961dfc1cb83bd074630ec5fb935307261ac406792088eff0f1c38990310ede39a4acf856b1d6a1dfc2738c13078e16ec5e987130ede1d2460383f317ce19cc61c87a918420ddc5708131078a2fdc0ad8799186e134476747998a6e1dfe1bb93ad0a791c4e1bb87ad0f6214f2273c4e70b762f4c2b58c1306ee2b841e3896724de0e5c1d783bd07462f9c61d8bf70f5a1bfc39b864f03e22aca2ddcc13275a0ddc29e82f3176e30e22b5c5bb09cd0dde29d814717ce304c61d83b10ad6159c2cb8377186d15ae61d81970ad516ee2be8c208ad7051c5f38c1307621b441e3916f0ad6486c61a8571184115ae0a38be718260ec436883c725b213e435d9461268244c4603830517ed0f1e1e384e7a75a30da1e3d511243630d460984e70dbe2f9c1e38ae1075e15ac78b43c789ce1b7c5f38c13045e051409f85bb07322fdc0b483c725fa09acadf81ad0bb6085c39497908d8f09ac96f86232f2116eea88921b186a139c2b486df17ce169e6098377a6260dda273cc13045a544490d8c351876139c0a38be70ad20ec42dd856b913e20f41bb44e79876304c11687ab2a22486c61a86c702622b841de8ad317ee369c610856b0b76225c44f87e5118e20f40bf871302b21bc41c8835b06ee2f9a20bc417217d03de07b802886ef20fc20383f317a6516460342b798260bc43398bd284bf2f4c08582f105e6295c99d8c388217304c085874904d6097c5a996a328c251ac901827b06ee0c443118c3b0b4a1eb40a592df09ce383212fc10b17a61d24206825f07da4e2c965827b06ee30ec3d686df26a64b7c1e483531c4604e4570425f8216083412f979b11d1097e12381b5021606c4014820f17a61d2416d825f04f60ddc96f87ad1875097e10584af18760f8412382b704ea169c1cb83bd2c7a2b84298814904be0d922d3c20b095e30ec0dc8c35081a087c3a482472e2a20ec44d85a72c7a1f122d3cc3b070a26ac3d88931186d0dde0858bd30e9209ac13d8bf7056a174c2ef862b074a1bd43bf8b53043e1034b8a8837103e0ddc18192d7041e169c3dd477f82162f4c12381ad28c20c44014814b0efe09de06895028217304c03580670032003c13b8203035a0384085879884ef304c5e98247122209dc3e2c5d90f77) (ReplayFast.packedGroup 6 0x31ec17684dc88af00bc6478103091e11642d9845729ee395222bc48f013a0a4ca8343db8bae194219dce632b1e3852196c09d2b8e3b9c2ff846c841f083c6e3802f1c8e0cb4756833b065a3ab409881ef0a223ada19dc1311c1a0cec1e0432d813a117c22994471c1a3abc7588def01fe10d2107c02f1c8e371c01885ad0b62387c196853d02f2115c75683db1d6e083c22c8eaf08ee0a4ca894477813a1f3c3fc8293102911b601894a0841f02747069791041e37ea22bc45f288e0b2c6f743dbab1e1414759432d9c3e563c759870d065a1ca422f8eb70a0a3ab2196c031013a0ca670682a9053653d2122ca2b0776288a017c02f06524c1c3ed402f865a084c2d685b1041200bc122826f833e14f2122c02f032600042d685af04de4ba2017c32906ae1e1c19681930002563c3c8802f0f1a1b1439b804f048a16b42d78647252a1cec2cc43719bbe37542828dca84df051c2cd402f805e3834196929d03dd00be19686312b9a1f6c19d8193000200bcac98eac805f0dc431895cd02f611dc147832b005e09ba1b8c32d0c6257343ed833b03261744000433b88ee565419d85071ba90cee01e82090426067c15485ad0b620cac147853d0e1a4b0c45887d3010205ec2838eb2865b1504194d2fb05e7064cadb8000841f4954140409d86520bcc1b8833b013a56ec2de409d85e602741078371065a0c9c1a48ec50e5a168c30785071d750cee179809d041e0dc41968e451cc60cec3968ee30c1e141c728432985e602741b8832d0e56180c1948ee31c890ca6179860306e21cac19683270b463b8c1a495bb1c350bce04e82f31cda3b341a4832d1d4e39040908371064e064c000819729a24ba4708873505950bce04e83710b5a16c41798e4d069e388c194873528890a06018805d05020202194c09d1c9a0d3c7118371064e064c00082cb1be6078466d42f3813a064c000834b069a385417982cb1bce07841ed42f3813a0d2c1a68371065216b42d887d90e6a14f2107c4e32b2a563c179409d865a027410795952b4e3a9a107c09d065a064c000820f1d4e3a8422b95931d39115e1b88541065a141c70d420f8f1a083c22b83ef013a184c1b8854126160c9c308846c88af02742b684570af51746ac98dca88af115cbc8457b86e2150419392b7261515b619382d102ad11b62e895ae813b16bc2d883710a8215b4ac5809d2b9a0d34193846d256e3aea236c5af0b620dc42a0856d2b160274ae6834d08d915b61968e99069a386a04ec09d069a1424762409d864e181c1b882670096055c15d93050a824adc2b985af0b6636fc7138de30bf656041688e2f1c32027424b8bec86e30ca419383711d6e3aa41a5834d0e250dc6194832d1d2e084c3c883712f2209ac1c9920b0ada0ca41968e970d720c9c3c8821306e25e4413583930642004c18f8611243e1e3410782d107dd0dc60f7860306520cb42bd8e96865b0c9c196833306620ca419a86c706e21c4e72395cd260e387a363ce411cda1b1c3ed43718326000419d872b299d0cee0c980010b5a16bcae685bd059620946f3432d86060c9c196833b06e21c4c766426f84de0202389c1930002184409885ad0412083c2d7826700965632196c30306591b1e75b83cf1cd90f6e19483270fb20542196c3291d52388c19683db1c9a0f3cae6432d9c460ca4add8ea8865308241cb86c706520c9c196930504261e44389819f0eea0e4439f47758d8e0ca41968607064e1e4c10a826304ce004c9e295ae8e7f1ca490747138d8e4a74194439995b20e6456d46c786520c9c19686c7068e0d049838e228d8f0ca41968327260e1b1c720432d865257341a3833f065a5e44766432d865257341a3832d0d8f0cfc766432d86525734196833f064e09ac1cb8e990c221e4410983930d720c842e8c01304cd168e37586b91d3115ee394945e865315ec2d1839704261e44bc886030e5207bcb5983288b47168c1cb856c8b470e5c3c8821304d60e4c194857b8af639b41a08e4c8af70d1419e8ecc86530e5c90595db1c8a0ca472645738ae600f40198dbe8ae7389c0178dca8adb15b42b98e1f067a388a2b9c34306923aa22b6ce471c2a0cfc72643db87b63b341988ea68a830f3c3ed441b8bf2017415b43df8e6a538a1edc33906963a62182cc5518ae15b462e42f38b5e16c42e8958b0fae38d2127c03b22d507be10982090e524ba4232819e83cb08b43798774834f15fc55d41938faa159c104820f03ce1e343c385730ede093c0f482d3259656fc91185b12a220bcc13485af03261dfcadd87f32bb61fc20c9c7130b5a1dfc69c82f3199a069c68e83f3032616bc6bc85670412083c2d981e91d8a4a1c2a08ec0834f093c3c6820f178a0aac965857a832716b43bf8d390b5a16bc3bf8d792b4e1b1c68e873f05e633342d88d71049e159c10a82130412083c3c8841b060a0fcc1ed8d810de61e940d388332d8e108c5d28229044a07bc54e8b2519fa0354b7a8391032607920d3c5ad0b5e35e40d3873f0b66359c10a85a3104e229c1ef8685054a4db46bf43dbab4e0c143bf85ad0d8e34741798ccd0ace1e343c385b10b5e0f6c6c197a90edd0f6e1f9841b0b5a16bc6bc81a70e7e16c46b887930b4620ac67e92fd164a05741129471107620cc100882727cd0c163bf82130b5a1e441cb839119fa0e64182424f9026)) (q (ReplayFast.packedGroup 6 0x1ecc3a4866f0dde04540f786890df11e5612b85308f271c44086479184ee5ca4467413d8f22287409e8a168f2304e409d8a308f1b1bbc2a782128f0f063c2ae477f824a05da3bac343068e436a3afcd0d29b228f2395c2c7020200dcb1b872a8e7f32f458283a3194d1cae01b8d748e530d3c82a471f85be0c821f3c3e705711c5e0d880288e2705ec14e92968dab1804a6e46cf87460ef467f40eb81d651ca363c16d025d1af65f496d917bd1aae10393dc8c1f05a408645ed828205242514417966a105c80e45e387865caa2e8c13b075e1eac20496d0836b0ad40da93f305c9172e305877080df01bc035810c87c30f8408645bd808a2d0a08cc4c7023116ce00f81528b6316c42d9907d0a16417a2d9c4ff0a0241922d8d777210116be31182230d4a16b62f485310e0604522d1c0f9250116763d1964b247e379213bd21117be29f41d28be28003000413b457b800251020ffc00103fd07f600081fc8ae700046e0456f800237a22b6c0011c7515560008e12870f00041c3454980021d7a2a0c001108913f60009236833700040cd44e980022ae20fdc00103f508f6000823c88ef00046a9445d80025f4222bc0010d9d0f0600096ea86e30004be9433b80025f12196c0010e3d0cae00097e081d70004075432980023bba179c00124a10b7e00086bc85970004a3742a9800217b2095c001025509be00085e284af0004a05424f80020b7a126c00125bd085e00088e4842b00042aa421380021522107c0010e2d07be0009246835f00049344193800248ba08ac0010f2904360008216813b06bc2ca942c8127087c1fb8093266900f6255805f1d961372017d4790add000601e8001021a0b2a000c03d03de10dc017809d0002378cac787f51c222df4086870d1c1a5734bc882a92f0a379a000c03d041e07bc017809d2b66000422e85d11c5e38ac24784ab022a541c23b92d0822b00f408a4001807a064c00085ad0b5e20942de4115a5f6385201ec10d1c1a00f414481151c1900f60f7803d041e064c00085ad0b5e084c0868e0d0bee33446c5848f2b2e14442cc95b30eda3c22109c10d10861f0410781ef1c1a0aa42fb9530841f07bc1078f0b2b2a563c78785111c61083e107870d005e1194706845b1dda07bc04e82131e1e0934bc88eb1051a512c72f85072b99084e28281ee841f07bc0178b7d0a8107be0f78461005d082626b8c2e83df07bc017845b1da23b5cac18ed5095616b42d98209041e3652104ced7005e116c76895831daa12ac0f782091bee084c2d984d108ca30c497d8e0d052a3942109c5b3005e35a4107c69f08ca3832104c02f0326000405984650ae62c220f7c02f0f261e1ca24410d88ca00be0868213005e083c148810d0412372c0f7802f013a541c24b837109fa3742104c215021a083c1cb944725d236ec22f881725ed07be10481ee842b08543f781ee842b043410783970f0e1e446ef873708be372c10a958f0a2236fa10ac10d06e1084e22b8dba821b043410783970426117cacf83c084270434107802f052e00c41cb809d042620543ff87d3042a093c0bc95130659093e3c385ad0f2216cc97487370c9e11cc7874215813a083c0178297102a1ff445a85ff0b5e16b40c980010b321d5408683970f0e1e442d985050a2208540bc92e90e1a1cdc32786d508e61aa49708f0a842b027440a87ff0fa617fc018846d2a2639ecac784e91c55084e2d785ad032600042cc8755021a083c0178297006202742d88ee70d5617f412b87ff0ffa1f4c45a86d50e1a1c3c29e8e0d02f21164a898ed0841304c410783970326000410985ad0b6216bca8d876d0e521674374972b0a7907be1048213041e0e5c0cf802f013a07bc9748e0d2f2216f438682a9049d04360c995b1000100be0178dc3041e0e5c10a8213041216cc137813102f6067c2d18453288e56b472a8de7021a39645138e5e84df09bc0178e1506760bcc706872908be39b42828e5084df00bc10783970326000410985ad0b5e09bc706832906764ba422f8e510a0a39b43b694cf2e561672194c20f072e39ba137c20f072e084c2d685b1041209bc179c02f0c6204c416585d11bcd083e0178329041e394422f832b1bce0bcc165420f865600bc1948de7041e15b439a872d0b960b2a2b6c02f0652083caeb857b1c290ca6195820f032600042b683292bae56da194c031013a1c3439a832885e704c417945fb989e49bc62b456d8656064c000856d0ae704c4adb456d865636ec1078dbf0596065c39a92e886570cac22bd4471b9617446df85110a0e377caca8dd4865700bc10784570ada38341549447013a16b42d8832b0ba215cc2de85fb053614f438694f48bf739442d685b10a7a1cb42e545d183264dec000432b9c1a0cac107802f013a05e40cb85730b7a168c14d94f31bf5168e728857b8a0e398caca85ca8adb511c76b87352bae150671885071e1656542888f0e88af56cca23802f013a115c6e88ed51cb217fc2a08e0d05520cac14d8dfb2a0e495c3fc84d52a11150622b95b31ba200bc72c809d08b23bac02f81032df20b147604457a88e00bc3c987870b5a16c42d984570d4e119c9a1915508e5115ea23802f08b2115c6e58e511da2017c04e81031c0a5be222bc459005e027424784571b8637342ff803f095610e4a8384779092210c400886f2aae) (q (ReplayFast.packedGroup 6 0x3eac7d98faf0d3e53ec02d840d05d62d6202dcfab06e635145cc84ab0802104c7d88d17198202bc96b8311005100b601e87ef084a197c15d82c9090e00f4004810f08b60b248598617216e1a7c24e95010fd5002601e802d0592002402d845f1f59016e01e802d0592002430084250cbe0dcc02d868d0d4a1914298833b06e23ee42828fb480b700f44098009807a00b41648fb300123cb40818fb705421a7c52e8d0514c2103c5284009807a00b4164845b1f5e3edc7d984250cbe0aec1db8fad0bee00247d28d6d2aea200ca994009807a109416d802d05923edc22d8faf28d23ecc2fb88d51a0a1a9c3c087b300120b2417582ed053e2a547d48403083206741e983d1150e5a8c51b4009aa6622ac45887bd108e002491a8fb0805b00f402d8601084a197c15d802d0cf6017e30083730d1a48f435297cb0c8a08343ca402d807a03047a6805b040200f485b8fab005a03f421290b328d2017c08d807f0f9a1ef442581bf0b9248d485a87fd0136124c23e41bfa1660b1c221411b807a42cc02f84291f5600b407e84250cbe18041b986230a620b6c177829d214a06fc16f8371213e42e491a8243023642d43fe809b0926137443887c28403116402d41bf8c021cc4352930e8183119402dc03d084a3eac32f82bb05ea121c7a690bd1c96392485b80598bee00b407e82a10d3e12746c592972b822124421800b00b601643ee880f0f8221bc06083010b8e138410f83bd2e2a49bc41d81bf04010bd601e84250cbe0aec17a8487a1620ede3058e2085eb00f485e84251f5642dc2fb869f020212746c5884310de1374254845b058f48d43fe42c58d1e0fb215ec7ed05ea3d1201ec37305760af432f87d50d1a0b1c5dc803d0c021a94162923d041a2052162c6a50c022ee4346865f06e6188c2d7853104ae50f40d680de83731824b62403d857a0b1c0518bb90faa1a3432f82bb1a0a1a9c3db803d267648f49d98823041a081ca8c867f01be551c2eb804903ce551c02095490b3213acb8192d4807b1f5434686a70f6e1ecc3c08d05057a0b1c0518bb90d32197c16282bb05b2200433f86090c16121c30287151ef245f48c8919f020600f4a8c94ef095206e41f683b70936466ca748505232d00f67bc8031232245f48c4870f091e00f48c147159a0a197c33f860b17721a3435382d91002181405184870c12175c2f987b70f661f648bb8f7322fe00c43bd91731042215c38a94ee904354649a1852109d645e42cc850122f51f66682865f0cfe182c5dc868d0d4e0b6430284671a0a197c33f860b17721a3435382d91002181405184870c12175c3db87b30e1e5464a7782d90e2b4ec438a93550a791e468a7834f20811c5606f95492a8e01240dc81590a7a4b540ef819b0c1e1e4445b43b7a5a2541c421832710de1c5407d935509ba0edc84e91468e2b36f4529470fa4564d0c29084eb0b321904a838327115e466427f919c8c8345d4412460581460dcc02080672a8e00a4070810903621c542a49205059619043bf448785220a54410914d0082019caae920501c10b1e3ea868d057a197c16382c506e60aec302933b2f9648f49d98fbd056a083413e870f0c021a9412b85310c3e188493284870fb229541788c108c0b1f5434682bd0cbe0b1c16283730e1e180435286230a620cec1b88fef1fd214142848fe10c0a3e62387c70f021e0b141638fe70faa34147f685f9052a0af432f82bb08b651a47f19533115622c43de88470cfe48d43058fe500123f82387c7d51a0a0b141638fed052a1f5434682bd0cbe0aec3538fe70f661edc4158f33020629845288a5f14b619fc52986090b063fbc387926e90570b141638fe7052a0af422d9469207a48d43ec8c2e8fab235407682bd0cbe0aec3ea914105cd1f5615e865f05765c2415e87d511aa0b1415d80a317720b6c076865f276a205ca1e81130462208433e92d7105619ec07094730ba6182430580492aba45f48bb836d20a61a7c1cf482ba87a4b5c3a4882101da09949da843708ce485c1c48555022a1eb4714882b175a14f2394c729232520aea8c8473104b463c24a918490430a541498f78902f028c5dc82db01da0dcc02081090a3606c42b98167024a587496b949a8fab235416382c51fda0a540768fe710fa043c22d946908e5084e3778212883b1d9c19d42bd857a0b1420e8c5b2a32445c15d881710421a64346864f271e3a3494c8823222617fc24792d11092203ca868f630526040c3ea830114de4a5c19383bd02f20f4c8874821902e180415d88d51b4619ea40bc2c5083a316ca8c82bd0576205c346938f1d1a208c88982bd058a208494c4823809a0372410c68d0d4e1ecc3c08d0526da4934035820d271e1a6488d8295222e316c21b803f0faa123c19392d10fea212442186150c2e203c43791152686116c7b196e90206148418084e12e5a159493781a78ad2069a40bc2bb11aa368c8a09392902b095c298861f05e619fa409c601057655c421248018ba6177443b47fda16a12ac85947f58bee539a212c425057e0b247d347f389563ec23f8d0b1057e42523f7d0bd05923eda3f6c2a10bee573a003c48f000d1fae2fb95771b151fa63b0876702291f6e0c5819902191f667f28fe309563f9a1a3c347217d1f5e3878fee8fab123ca8347cf87820372004c5f7091e12ac00484388f77) (ReplayFast.packedGroup 6 0x17a02cc2bb000e5e5401e82bb000e0bac0c288d5249a48f4053820d256a0dcc3068e8f02f656e432f804f122214c402c835106161aac33f87bb119e0af416482ed229a439c7b28f4522850af67988fbb1fba0af47e8418586e603b417381850bd6038c008804527c64e8c48842eb800e0aec0259289007a061417380ed05d50b1e2b785550cfd0b16294846685834e8ca8142bf88ce098e290853c843308647f34059a5ae38f201ec00700b2188c15d860701c6013c0ab9337007a0dcc46a86a30c9e1a94166826306d20cec2ec86e484c7001c02c8607057600f446a86a501c6003c10081ef0ade154c33f4059800e0aec02c82ef007a1834747817b04c6003c008804f03d623549b682bf1a0a56e43c496a310110afe346936d0aaa5f7210cc10101fa3dd20bdc373041a081c0f186d32811020e30695c480b30afc01e88d5000e0aec95a82ef06e61834747979504c6003c009804f1a0a0864404827501060b04176805906d219fc2f2865f0eba0b1c162911b0d560a7c50c405986e60c3c02c853081073ccc7f08f990a0e3fa40418b9f2a59020e7e78f9902f63fb4150838701063f9a15fc007057648b401e88d50d1a4ad4177860d1d1e5e54131800f00220d7c10082bf07120b0402c867f05e656e488e91130a2240d202cc65f22263d8c742911b1d0e016488c42ed85e20bb405b8b4c87133f847cc85111fdd0afe46a82bb057e0b2410c82f32b723e547e685111f91080631589d080ff080403f43878fae3fb2180c2130cf10bd62338533083d0b1e16382bf05923f12177c03d000e0aec025928905d706146a542cd85be0e24060c56f0a6100f600382bb018200f2163cfcf0582443a162cf6302f640d2130c521040701f42cd40dda2ea19048bb403d800e0aec01e800705765e54087403d81ba012c0768373256a5abc13085d5030a3a349c988a104064ce4084872302ce00f2101c373287a119c03992170be20c2c42640dd809603b4b5785d30baa0614afc8e8d2726228406e8203287a06c428d40dd81da595408640c18c0e5aba01ec1b1021900b600d872280131e243c08736800f002415d80c10d1a3a3406e933b1046037401682bb0182493432f805f22aa002491e868d1d1a00f468286a708ce1e043db8007013655ec4008049058d001e00390bc81bb0304016800905760374121c04d0d1a3a34abd41df83be0764086421981360bac176807e81bb0024060802d007a0aec06e86010c461a9410c80df048603e416c951925321fc422c803d058a0afc84c8f49212e123c08194f6858b3d3485a87fd0206123c54b42438d1a0dcc9b68771177206b412b421986e603b410c877081bb0aec00482c501be03043468e8d01ba012401688011a0a1a9c23387810f6e090c163c20d040e03e494881e72a321484bae424381821a3435387b70f6600b423382bb1002002416280df1d1a0374024803d26da2ee40d692050486077c08683872c39090e102856d04850b16060802d01da342c5db93b5022608c40608d050b42002415d80c10d1a3a340708049005a119c01e82438a7a148469042198d1a4e3ca1e8257177108062078db88183030415d8dce81830aec46a80c11b461e620dfc45928d1030646a80ed01f600b400480b3007a0aec6d1966d0cfa19ec74682e50ba617cc3008609054a2ee43a480c11e9a42c485e82cd00660a844058839037e5944859939f287a42dc10c823125ae0384024901d04021dbc85d87ad0936169c69d87132e2906fe01e869f216d05ce07680d1035a518416585e700de05cc0b2877e8183002446a80ed057659b41728bb91b4619ec30085d30cfa00b401e943d0226119c96b8231018206fc10082431ea63d3c24d8f5084870aec004966d0cfa23546d1867b0ba61804016846701da0b945dc943d25ae044c1188e8d01c2012410080c1007a090c86390c9203e0a841624243857623546d1867b0c120024076966d005a044c11881bf1d1a03840248601007a090c24d84b720460b160e38b588487438c2889026840301cc2aa838904f506fe5d3840d1a75030600482bb2cda3a3446a802d01da044c11880e10092368c33d86010c1200f406090c30d3e4322060c0c12046144486d40c18d3e40a428890e480ff28dc20c8a9480b714849a1402d80120aec020805b005a493499d9546805b00b49c781090d1a3a34020872306e62ee42b981b102ce049411183ed0f021a9a02dc00900820dcc15d805b2bda0304004805b2bda01fa02dc0090576235440b88d508b651a415d92992726368c02d81851c41046e3ba9022818303b408480871ac60b9c01481b10f160b1203fc0411b19016e30086230ca214dcbc1402d8d1a3a34a864007a16e1a7c31893b31c0e421caf69519216a001c858860b1046368c7104009805a5aec004402d807a1fbc00480ed022208c4016868d1a0a1a9c99d8bb70f02016c7d5807f0137536c206840f16b901fe01e8009021e116c7d78fb31f5651a40768111046a08c4952842505760bac14f8fa907a20df41f692c70fe6344202dc02d0d1a1a9c3c08009176e4cec34c810f08b600f43f780ed022208d495280fb084a197c15d82c9216e121c85986170bee12743f58d8b053e210c852886f07a213741be87fd07da4b1a016c009021e116ca348087011600f43f780ed022208c49528425005a)))) (q (q (ReplayFast.packedGroup 6 0x1ecc35389550d0d13ae2758114885f5a0499d8d0b0bce091c3258803085e54da325cbb707a5179e99d8bb7048e0e5c055800707a234bc11887d701da1676aaa808b0a9113ceb3d843288eb023c11a87d72c7211d43d784c1288e212a23ac98b1bda4efc2799386887f02ac0038bcf0c6219a430089550a724ca43578bd717a207bc11684c5087e3c845e944338f5e2022217c54f0f5e191440442c7858e31fc5b28c690443101411042c79c9e0b1c6468b71192a31c41fb9600858f4bbc5b38b6916c60fe4b0040e18222152407042bd95e22bdc445888c8533428486a90cf21360c2485b428784fa3d2c1439084825f1adc09740ab85324d5c055427d84fa0a4c1488f588533023c055426b848e1e2420c821681930ed444d8c7c815702ac064868d0f5e1a9c3228373101102ae34680aa83a7315c53e95d915d503ae3f58f5f04fa3d4a055c0ab0c02074a055c0ab021e4bec8aa88a5000e21c4a4680c906fa50f4260938f1d1a0fb4adc40ab89820324045933b271e368c05585e717724e3c06484c10116368c05585e706e6021c0768549114a38842eb86092d523384adc801f01d60f4c9b540eb81165e5459c40c9914a59ec06488cf0c9603aca5287b70a5a117c232810f058e205435d86b32bc6165cb7083d1116d03ae0648631114a03ac0038af118be31f463c88d9050e1672064c8a52cf603ac00384ab0d4e31e45788c5f18fa1e5c3d7822718fe0324453889708662d920d2c7b3097d03ae1358d050c8a1194087943d2d5603ac0d2426b9a1610bc4538acf000e2294451933b04d60af4318888308ea0a6446c8c6688eb220c937886d08ea5a1a15ec007114622941e8933b057a523440092e2885f22944538007110e10ba453ce3d04624e3c076933b2faa587416595b8914b1ecc32784be91470ee41d08aec885f001c57b8c9d18c610bc135933a911b5a1c446938c91430ceca69489b875a0eec53e489998c205fa446caf3098a2bd2445cafd07f22bba443d611193d22160a1814b00510a6657e8411158d0a5e4428299217a0a5c7bc429985320a8c7a64885a29a429414d8f64851b0a347bc828b21e50a36151828d1eb5220e63e8afb16de5ae4651487f989e31749778b5e90f75e2463e83a118c921d6384853c90e321c463e83b915f521c61dd83bf15e10e8e5e68ad507462f22437c01309d102d65eb8bcd179e2f2c3ce80b48df71be437d80268d0f1a1c34485470c7d21b65b78a8116c1219e8d892bd1ff1179e1f682b50bcd219685d8f770536466a42bc857182d150610580b102cd10363888540880310045ba43f587ea10345c448538196034442e458f8b06163a38dc71b10a5218e1f28129064910d68a28f65214a10d48a6486187ea10345b9485d82ce00a4086812907290216014956d010902b60db80ac90b7007cab6485987a20c941b2483f90b620fc7d64857983a1e7499640058f66338400286090e6d214e2b785468f2b4e8c94d879490a330442628c168923127c248849b1fe5190618586408aeb1f246bc857517491f262be87c8909f21342bc8c24909b16042be8b4e9097119c0ff96e88af330f42bc8b56908b0064228458f8b1e2d5a382cea50e0a0eb41da8b1c8e0b211453e44e18e0a1382422c3bf07762c0241fc85b2d9120eebd09163093a3f6a41cce03181d09de908827690670004387483196b62d241d28b4c905f0e4c1ca835107a520b60b3816507a120ae2e985df0dc90f8e1f182c8904b1c240ba839306a22eca411cad715b60ec457343e182ea0f84924427784ee29f41dd8bb490432ffc60e83a51895205e0ba870906160e5240ac61f0e15204e11a8683264502ae05582b903621a34391480f86760b7c1b5480b8d820d9a404c6690cde14fc39848038f5e153c353477587221ff43c1878f24311096a7f84252d9e2c52212c42529f1046e08d8775068a41da3fec41907211fce20c93408fe3180433f46bd8d7a2fba3f7d44f24791fb605582b88fd70a4c143908e8fb30ca493b47d7810e4f223eac60725111f36301833b0dcd1a0e0a486828a5315bc33d41af822a06bc294463da86a18f23e1c50f0b611eee24790068ea71d4cb0940e1878203823cac00108a11dfe1b892d489831e04260477b840e17b491347318832045238ac3c50a8e1cda389c2e305ca01ac2ec402d803200b209bcadd169e04dc5f2470f88ce14ccb8047078dfe0f1401346cf8f5a0caa347c373022a0b9c20c862b04f518163028a188cf31a341b987b30dde0452320c3c3268118161d18a4c8bef2d7460e8ae918963114b6d8c2a8bb3093413d45c9822a093420c827a8b8f1cf4bc045af8a1a16c22d3c5b10a222ff22b6c65b0a531d34298402d801e00b2275cb210e0a14c2270c44d0c5d13769ba934289571edc353402f805e49ba254c41f08cd121e0ff929088fb063cb6044438a0e144480a44299f363e8c2828f9e884b1b3c1d58cf488331c1c38185308807149c9a142f3a5060bca1dbc7ad06e61c6c0fd86dc8713198c08a42f389a62af2178ccdf05c50bbe32f853085db5f3c40242eb841a08442518d5925210b26390873302290af630681d39b4619fa0cfc207042217b40cf4185845e078a0bdc67f0e8614c202fc6ef0e6d01660c48191021900f60e98fd6800f001c15d93ab000e0aec02c803d05d6061446a924d0cbe) (ReplayFast.packedGroup 6 0x6d63a6831281070b4404140f181e206d22f1c1690bc518d636088628be319bc33483730a610cb60d897be858f05743f0407b806201ea15ec6590659068e1b9863481335a842f8402f805e009443f950d08c211940d1802f2cf6026445483d107a61194670802f0fde0c2c1784099813222a41e88465098200bcbca8025261a1a341be84ab0d4e1ebcaf18e3d245622b49b6820d040e0fc44538397000e0af40f185a1058e0374bb28c78915f02d45ee48ad87a20f4c1b982d90eba3d1a04cc025005e21fcab688a908ca1a2c35387af1c7a0dccaf1809927660094a19809100860f441e9802f2f2a3d1a454c461115122ae81e8c2491531a3401784650d4e1ecc012887f08b6168cab6888b114f001c681488da1ee43d42498fbe91172014443c00710e100be012802f00820b4c048806326d9220e33883730d2616a4317402f805e2166327882f8ce219ac2608678836743dc8848511205d00be23284c119c206cc012802f08ca338441783d107a600942328ce108b61a34353802d0122010c42c482f87a221fc1b9804519f620b441748598a7a19c43359483160e3d1c1b5862f130d00be2308025005e1a1e02282d119f64d6a1dfcd2922b107361df8a92805f009423284c119c2116c338866b0ce606cc33c868d0b461a9c01687970122010c017923d05c63404106820704220aac0f18393039a1a1a017c2d7004a1a3401680910086004c232866b08b6168cbe684c10ce219e467081b30ce60aac017853c86930d241a59050805f116c44192e3119e177c30a880510b21b9c40a88af005e45c414a90ae91072cbc9248b2d06d921fe008927490e321c4b0a411b823652aa329d19322ee144482a45e7a2a641242889166804b342c012412f8d7204ba23ad2610bcd02ae56f8c0516a2194c6194025976e02ac23a80248ffb356c2c48d388fd73e1414990d68d0734fc2c38b928bdf0e44b5081668b4f0dcc2f78184804b0094087438d8ffa091c1c640258b4e02ac338866b004a1fac3418247033a4c72341c19d0fe5169e05585a70d05127e24f849b1fc11dd685b8295232112460f291d9201a125c8d841e589220792341d6bb0fd600940559673271e4cec341868d04ea0ab404592a52d52338426087750d261c8c1e996d50d8a369c363486d90da21fc1d8889b185121fe60783b51a7921b65f2889b19710a26144902c90cf0d5cae185d704cd16be28185af237521467b482932151206e84888388fd702ac23a87ea839b085c2fb90910b1e07342d0918e902b451c852914d1b123f3a3f5c7eb015619c4012824b0cd61064b54810f07261a34033808b0c3603b413a831b0ee107364288815098a0734602481598860ef45714813852a413a404cd27214d200e14a91648fd700941be933a85130a24bd847e79eee0a848cd47bba5b21592358d6a10d611a8641d86a1093e3f423cec58b0b122f02012c0250ce602aa012c0ab26de00945dc938e8df342941498f64885b10b4b89431386260faa012c025021d1a0e05582af271d179e58a83a11619158e61295e9181d0ea622e8692804b119401243a59eda0a848b6431f8f661cda012c02526de02aa0fbcb9b07522e020bed14d05423d92012c0ab08ea0094087402f83ee2f942058c2a804b2edc0128277004a562405583a50bce0b5c3388bb708c2116c26092a525ea48d434385a1100a34042b192e30bbe0c7c373832f02fa3334493802e83ef306c5f98c01183a07dc5f145e7a77202aa012c0ab004a169e168938e885b5c342164025804a043a10bc5e70b4d009634180ab0ce22edc1d2963908c2116c043962f19c21304b5492f50d0e340412392e3042e4e3c15685df0b8e00941b646878d0e2014379d23505ad1a8641d91568d0f589c41c468381560dcc0f845e7ae7e10441fb8c0c8b4f2d745a58b4c8b3b2b149ec8b4889e731145718c172d722d5a273cd832d722e92052c79f014911d6169938e8307060c6564431886232a221fc33324dd10be1138b14885b343c5c984051a7d0f865fe85a7266216c2199c57d06650e96b408bb707a10cce2bf858117550b06a6f836a846b160c2c28b9c83cb219c95e87ba82b7351c58b8b950f3a503a055c00701562f340f282c1114a2f6c1d88bc702b605a44aa815b046a10bcb1c808f0fae4c941e086828583001c0558bcd03ca056c5e483a52cfd07960f280ab114a001c5ed8bcd058210fc0ad41e582b602ac003853903c90b060ad84750b3907965eb80ab000e2f744528bdb085e2f344aa815b046a023c29a93b50fae5aac5e980e90d56079440985ef10fd05fe2058bdc82b702ac00385e72c2a02ac003815b1792255434383e10c8a13ca0adc00701562b542f38bdb085e2f3411286870c62056c273842d150201dc46588c30fce206c0bf86a102620c0c1998bc706ca1f5416093d316891aeeb0f8afb2d6a31f2343c4df07c1179e327842f07c21ebc353868906e61be21f0c0ab000e179cb0a85e701da342c9c7842f0156001c2ce86310d0e2f3456a8bdd17b62f3c5eb8d2f0b0608c42dd8f2917961bcc1f046878b3a4cec1118d0b0156001caaa8d2e87c30f845e9459da67603b468596730156001caf18e3d0b961a1c139859d1a5d1a1e99d921725c6119a325c5a90229179e21780ab000e193c2f380ab000e14dc5e68ad517ba2f1c6c98bd68bcf)) (q (ReplayFast.packedGroup 6 0x5dcc0ee977884db00bc052802d04460dcc1e2870d0e6a1ccc29985370a8e0dac16b84f909264a940f8826d0fc302ac91a426d80fa166c248857d0b1615e41368b1889270b5c1b5845b000e0294193802f28d20aac91a87e1107e0b6c6b7902d08e6124caab803704a1124e3fb87f924421f04aba81f9239902ae7309468805b00b41e8835101551236b3d9392815700bc022848d01565e5211fd30f18ed00b61b9802d047e07c4045845b07a2124c42b96dd0a79215eb839482892700bc1b9802d047e0f4416b865f10c20dac7a38381055a2342136c2f9177d08fe22d802f28d20f4442b8d1b004621fc232802d06e60e5c05280772ada0b5c32f88c10a5a161441f800706de0c9c1b58f47115a13e46b785f3205a094c3fb9221047e09b430c91c7239a124c7ff48c185ae197ca34956d1182182445a87670ec21d04275853c918320fc003836f064e3d1c4568d6f0be611cc5ec82530fee1ef4910888d047e325c46c488d9182223246cd25d04da18648e648c19f82125c88048bba35e14048da48a38a9e1552430c609116a1d9c3b084190a9e045242bc04306a612322c2c609116a1d9c3b087410e6100b6017837308b6001c1e88397014a01dcb3d8a651b9e00b40769393011608041be827508f24a9443e8549246a1f1433e87590aaa4e2c1b5849103ca03745c58c6f026216143d39411158d205616d81148ee716540f54757855e2302391c6ff01310e8e39183a28b8f1d5c57285c718311d5e3b987568f87270cacc83b908e51c9ea3492348e47228c62f83a715e100ee5938b1505f22b7201bc03700763e6a342c61710c1193654e8d67099e35fa2cecc8903e6321a246c8b110fe0244391878f2c050f6e2ef83da84471b7c45a40a5844600bc05287190dbe1232052c727014a00bc1b988c903e2022c0558f548a3b18fc1b6804302b513ce38c848d8e4a15bcb8d44758cbe5c6a144c47517e90296111802f11761184052415b90fe22c439140a588b6088c1e283970e4e00bc03b85370a66119439087331192021c04592a501560294098835306e60b5c0f882a52e0e0a2416b82a506e607c4952839728d231dc9ac854f02b620e2144c45b00ee4b8c31385d928d24d6439c82890aaa48e42ba848d181e5d8c9378c24891b1234256cd7f05f234e2246c48d2eda0be43d3959928222c52246c77524de5662144cacf02b613cc10b84ad05122d342c08856851349bc2c0859c82b72b3c0ad971305120be46ad8b970b1a1472144cd57177e2d04b5c8db682b712b40ad8b8d05f2344426594110c9a2c7a0adc77502b6159c2bf85811da61a7c5e140ab8c1a0b442eb40a5a54a088c1e283970e4e00bc05283970e4e4ee463b854f06d613e4bbf82891071029622d8077048e230c97186270bb207c4a3482a505561ce4567836b060613e424680a5042e13cc40a80ab0996194a246c555247215d41f040a5959e02945c6971305f234442658685272e592414a8d65218502963299309014a159c3e140a5959e056c05282f90d3e4cbc28e40a59aae02946db415b895a49bc0ad84cb09191df601182090efa2cac3cd8e2527ca57ec63a48d78a9e5cea45dc6df11751c9e23288d6857b0af4b84471b8e4e1c6a46bc2230a8f59ec2a38c7711a700bc532454791a6151c36f87070f5a4d4c971454780ce091c469802f29362994b54808b0a8d234eb3d802f078a299463b92e329361eb4033820125c615bc2e98e208a8f5e5497181171b4603b418685470a922ce2465cbb1148613345df481596b23124620822118150826b1582091b3d1df661c8c491882588c5724209ac561df4104473d8bd60b9a1b1cc2714a6135c6124223844618340228363119200bc2ebcda32726153c33b422384465b7446445c7877a311a111c8cb0b8e2324017873d119e0dcc16b845b0bae153c63b82ab04464b8c30a881503e251a445497632eda36a48b245d78b8e232c39e802f05ae197c45a867706ce0db42eb82ab2a3d1cf646585c711920dcc16b865f11a619d4b8c84190e7609d439e48d39192171c46582d711a600bc45a836706da0c3402188d5a8aa186a469c78f05b61cf6b5483928b8f232c16b865f06e60f4446480ed055a171c2a7867518ee515420c837d04ea1d6c29f86db2e9a1cf436245c791960b5c156837307a223242e38c770f1e2346043808b2d5200a418683948b8f0f441c283830b8d23368e0850f2379123658d8b991abe345c10d81390b1a1232465c02f10c5171e22d82d700ce0dcc01788b51e8e03b4156887d0b8d14a630487670a5123260178034918f2ecc29e488984ea2222462c5d31c7d230e03380ed11d1230613a8530917739c445a48b9974e361c2088d3a916b19f4b8d865f05ad17962f28ab09163004c97548ad86e610647a3836b061e14c434a862e91532ea4bb686372ec5222616c875890cf18b420f4863800e572c6444861852a53d23f7c2df071d1cae986872a8fc313a40168dd68ee332e46648ccd0a2a2c0a3aec30b07d51cae43f804301221ac444496028b970dcc2e5449389261caa370c1690dc11d6e1b987708eb30dcc3ae406186e6018222bc22f08ad0b1e10d82c680f70a4c03d43d587aa3132135c78304d50f56203886086f30f541bc474da9661d6a3a0c3730eb11b062ea87408b270dcc2c942ff800e0bfa189c04f10cd) (q (ReplayFast.packedGroup 6 0xc343c78365059e4e4a070c247070603821a7c3690b7a0d92141c4e10a7d056e0c7811480cb000c020809100ce01940ad839280c7000c020809100c6019c11b82d305c108de91e8a6483030f842d8850f0b5d04a65f195e917d104965f0882317d103a6b3d82c907ce0b92062d15f0a86124c24a8fd481870ecc1ce403b830200ea04bc8c32b3902566278aeb07722f1a01dcb03077232e2017c129024a0432016c3b3075a2bc2010c3b3075a0e6c585400388c2000c01695888007119401d865d005a000c3828397005e116c0038021254a5aa4a348d43091248d4242887d022214cc00f8231012a0b5c1d140958dfe045c92284f90ac232ec2d080398f5a1cda001c4650005008643f86612ad9000e010803b005a00bc32e800300720f4c39680e91a86044411880952186436c66d851120450256017802d0042116c01d865d000600e41e9872d01d2350c088823110fa01dc1e9872d0e1a14cc66d8037012a46cc8d091b520ba0d3c3424095812a47bc2889074812b0f4c38683cb000e0a5425985150ff22be43e0837d25424b0a01cd153107632ec8b385110a0a412442a91608007116c0038021007611a4016802f10260f4c1e5870d0e661cb407480fb046e430c86c8e5b1f66000c86684550072185c21c88411092210c3de87dd0f82030c062950b299218e40058097012a06f484d960b0d3a1a6c44e837b0cc62b3c333886b274a1ce428c8868846f116c0108237236646847fa85f9052a185c5bf4237800e5dbcb69960b052a4e5c1be8339227903a629995d50ef900862308465005a0084141845b28d2008401787c2804303a411b8021007600b401780770d42159cac4865d1012350c43e811104620efc34f829515ca3064620839f0f561caa074c66101d10a0e29b8704846f116ca3482368447581c11188cc846f00bc464802d046e14dc3f04237919200ec32e828300761974464802d005e01dc2398d4303f2270cacc8863046e4b1417c87a50ee10a0e6a1887c83030ecc1d68b1481d300ec43f956c8043116ca34802d07a614dc01d83cb0e421ccc1c4888b072e00bc03b959908e648d44e18489090a08940088019004221fc074854905f20a0c6aa837d03021d4c3f187e516f649f441b93771a56339c55a8bbe8cc3116ca3443898cc20e22326c7270c990c6e18d83949117116ca34802d07a614dc464802f0fc1198e43e8d430cc2198c164482397de08845a34745a3ba125c80844999fea12648d34727a5062a7c2668d688e4b1c9426a84c714ed1c9653d84c919b1080e3a284d309a229720fcccc7199e132c666403b88ca1184016803b005e56240fc8823254a5aa442b958910461c142998537072e080c392811b1dee04848ff47258e4a1c64304856f0e4e19da430d5fd15a9080e3828397000e2fa45e394c117ca15f408b93b9092213e41014857853e0a4486c4823800e008c5f595d5076604ec82e90231f3a5dc483441f9805a00ec3828537005e116c0fc96ff0f8507e60118beb24560ecc104403b88c200b4ac4845b005e07e440288130076215c41195d490af00b4b6e95d49027001c8a9916521520a54bb7403b83f220140169589005e116c01d85371026208eb7f87e09027008c5f5922b02760824409901a807707e4017803b2dba201401a403b83f22014016802f08b601dc01a886300765bfc9dc82372b3211ccb4182f9199e1dc65528ba683f300b41b983cb03f2010caea8151010e03b42a44335866a0d2c850472b8302089c9af41f9805a0f4c29b85330e5a5624017845b00ee1cac0fc451597ce2fa456b851517c507e61e9870d0796001c3b88af906fa582c411883f111a09b401b81f90bf255a2411c03b184a303c28a8c208ee31dc441f803704da1a148d08ffd092e470a136d1b304da476a3bec02317d604ec57c8ef109f241c2395c02d07a614dc3969589005e116c3be96ff0796566423982f90fc21cac401cce7098a33623f0c4732b320be44e180072eea333c6bf93b90ba22e9a3bec3d307961cb4ac48beb2456082401a872b9ade20fc1be8da08e4f182436b876106e617ac0fe46ed8dda5c6a127c1fb2bf2093a382c70510461c9c1de96b48e4f376c60d4687a9460b5a333c06705b60cac2ec4665900642a22c2d02321b6144486145798cce5c222a3c6ff0add14766678a7509ae3332016c4610059124e8af8fd080bf19d402f4037807e00da1f3c66507cd088eb038e430a1a47da0f8c56f0ced02963d6876e805b00bc016860d2f2a0b442eb86868117463c80681c320e500b6249851d08b600b439382d6805b124c28e8373014a07c4045802d005e088c7aa40a5814a00b4402802f06e6124c28e81f1011658bc16b865f10c23d5228ec45b005a0294017867d2cf6368c63b97090cf6174c9718707111611e4be7449391a621fc01680a508b651a4ab6880505ae197c24985470dbe119428e4547805e22d400e851c89270b5c32f802f06e6233c249858506d9124e021872b02b71e3c0ad426d892e403a016c26d008a00b41e2979505a21a1c461935a84db00bc1b9802d078a0e5c052822304da010c1a987350e6614cc29b854705ae124c95281f12e0e1f8403e859b092215f42c58579177e0be45cb4493808600bc1b9845b014a01dc43f88b125da4c340ad9469094635743c586951ade1df439d876f2062) (ReplayFast.packedGroup 6 0xbb68b38fdf093a456a07fc28705da586c07f42ed8bf60a1c20a81a5004a1a6406f93ad081e185a143c64f050e069430086a30f6e1914467837308d619ac34984190fdd0a1e0d286a30f6e00941b986450b9a0bb4143869285db229c9d982ec8b9b06942e685fb85a649322e6c601004a037c9d6867f0b7f197c92642a389f222da0e6c1cd054516ee01288a6845703f47be41a5845616ec41785bb034a08aa203d2d5116d05fe2038bc702fe2f321fcca6114a20fe452743bd877a2d3c05b8a528b77193c11545ad8c0a2942143c28724990c16a9a83050bf5146e40585ae845708ac46784f10a7911ae467924d07df0dcc32f85ad19bd08ae333822b077f586c01284c101fe4aec244880514b6159c32e8aa3000e0efc524867305a229841f785bb14a108ae926866725f602ccb0d80250cbe0b4c2e68bb901be01249d9923d035a150c1038007114e29245eb8bdb17a22f3411587a30b7e225442f81e70ace06e4252851b08d62f742ca8bd48ccf1914333924c8b7716ec527422194b628b45308221149d199e35286010d460dcc32f85310d020a1e95d80250cce0b441438a5319f22012340c6a50d460b4c333ccdf04ae083491e45dd8bba54ba331c1e1279519865288a5b1bba298231dcdb114a118e6b929753146d0eae5648b81159a0eac5cd43bf84fe1a6407f83bf101217e431d941f04a903fe01286990c7203fc52945418422150220ad2fb04fd03fe330841501fe3d9c6928f58882b3cc47e88033082a3eea330cf6f01fe3f7231dc7ff0ff2211c3e0863b0c3243a48758d8b1f75105630c8fdd0fea3f42203c415183a101c5f7440f979e303c2078c2a8c7350c48b2915321d634947eb4307a32a0c1c89a44cd990e32042668a668c6f075400080288c2f45347b2914321ce00cc6894415882a103c5f145438a8622aa308ccb317b917763df88b28ba7035c06786b089db0f0406d4245867613b20e6c245077207322d8c68d11a916be1b3951f06d915ee0a182148ae70a4414e8f508ac301cc35840c38d1a1d32010c021018653022a4cc43182e0ec45f44543a07a352452d451b86da394a28cc87b2f2514560f080de89cf15bc384845086730ce48964375883209d49db4363979a2f245e383751795080e101836289c3338c52f44bd897a3cc2064c89b0192313a25ecfdd05363ea213ec28704fa5862259c3290a610ef605e80bb14590a8e50c8a5f077a29420ecc1d900010a3ea018530851702ec1478f2f05460a2c7e144a18c462cf224cc11503fe1c2a1c7c419071d125630892888927180c328428f9fba3cc41478fba8923083417443a7a5f60db21ccc607261d0d2e1a591468187030c1cc4339a2ce0ce4854402180420e9c58083a115fd0e9e1dc83a7194903be34080ee86471e448524095805e0c8a016c095005a2182244c6a11076454a242c4d509a229e221cc68109790f862749747064904ae10b8b8d07c218dc095440599620fe4675412b825634642028d60882f5c7438b83e8876736bc1d943ff9a4634fc1fb8baa87cf34541ff8d5a865b0dcc15a802902ce0cb21f0c217171a18dc5c743b38c1217ac372866d020d0eb61a5974087471ca485b439f89ce2c921cec4d52e89079681290d28147079424880a30931056e2e0815b0b3d09b6136950f111900762b7801c86f746c4b6990d6869f0dec1a78abf099e36621a7c4cb09ae2ab2180c04303ba075c2bd42cf89a2131c66b42b9ada6435428290da847b180432383008417479489391d9061244ea0d8ce1d082d04ae5c78b9a82130c3cba641078ece1d8439840e98d2e5c02070d71b0f7215ba051c4a12dd9025e105874e810f48ac9a1406589a25c4a031c1b70ac9000e031800306e6021c0518d4d0bc203340328107021201040c980e101d208f404b8d4c81d31c8442e83ca81c3000c1b98d4d0bc2041c08480e101d20d3a070c0031a9a1cb407080e9859e5672070c00306e635342f08107021200bc1b540a380ca000c0208067012214dc0838109048e028c2f0846101d208f407040e98006010403380910212041c12385e1005e064c06a872d01d20f2c46182cf06d503a60958193070622442cd81808147000c02080670122041c084802500ca59ec28d8e8d05ca00bc074823d25c6174c2ee82b90362028a074c0030082019c0488109020e00bc09581932cf63a3439680e90d8e0f2c99c836a81474b5c66a406580c60194051809780060b4c04b40e185a6230a051c063004a000c083810900ca373cb3d88c325c6146c74685d30bba00bc15c81b125ae5712032c0a301c20194043800305a6000c0668107021201041e983730bc2059c01783910f1e0b92032c0a300c90e6e447853c80cb0f4c032437b958636dc2668d9c81c303840018065020e0424012967b1b9e4e4c28d8e8d02da15ca070c3d30147028c0018063020e0424043819301c20dcc2f040e18006028c03181070212021c154967b05c9028e031808701c20dec051434f805e0d92051c003020e04240208373012e028c014802f069e0b3c1b2437b81c2018c043800306f6018c04380030082041c1b985492cf633c21c9c4c5192503860018063004a038497d8109020e021c1b985e1005e0dac30482d30bad038603180870006041c084804107a200940708dce8713009433e437b86e6178406680410132))))) (q (q (q (ReplayFast.packedGroup 6 0x1794a6e80a30eb6078c2d0450d98b60dcc01a87dd0eca1dac233875d03fe107a285c50d0a1648ca042c7432d6202142cd42f385ae1834179846718b64a3c233859305c20b8c2ef820d040e03d441996e907a50bce17982d70fde18346ec85e50cee202c91887c303050bce3f182d681ef193417980f68fc719b4233860d06e6316c3f18533083e4d0c2ef85929027164c2ef841e901707643298c5b0c9a03dc2688abc9013060c3fcc3eb03011fd628590528fdf183494f47e387a60f340c685350832219c1ca453f8e7614fc36247e186be0b5a3eed6b12f9e028a39bd5530e6d1f0e3ad81e3841a081c0f1431b93320c6a3e0c2e30b260b843c7878b09460484698443189460b92054c0a92ad90f962d9815302ce04841ca431b8b260b84108831b09450dfe1bf838107ca26ac086441b883642f485888e31e99106ebb7917d21de106c7b9418383062ca44938430873b46447ba90b709b246020c1c92703062ca207bc39d154e131c55e406580ca2e32079c0f301ed1efe65c8b9307fa343a19ac3a32b860cd22d5c7830b55132e2658a3a8bf71d9c3b086db0bf50dde1bb83cc8a0f465482b850722f51ef67c7958089eb13d496a885b11790936126873a8c4f18245d994830d6e538439d866d0c4e041a3d2c5a12aca065c0c24791938a3fba19ac3352e1518660ee81d7021905860b082b68b6700442d942b7a05a0a8c79f81e50c32017439382b68e8b46d486d87452edd126627584988bfb17f4a7282588efb46cc8f3850523dd130e1a9814709851dc6bb985ea8ebb149c290844d0d8a1cea236c1e51e7e119c393928f08da40b23a9c3292555109e05c84268d9b0dcc33a853f0edd15a6366857d0ad234da1f2c10d07ca025239bc16707291c9e22a85fd0bf24702141c78b0505185e39386170e6d199e7698667053610123a8d2b30e4e0a6c364474f86e24b62395d1f50e5516363a7858d0b1630aa3a7cb5d0b122d3a39bd0c521951cae8dc850123811ca62c4858b0ae22ef2393d0e321ba431a364d1f7237a14148f8440b8d924672202cf8d1ef614047bf43e7880a0f9c20583f31a591c5e3c18320880b101465f46f7a0621bda1f5d57d2d6e0faa2c0c7170afa16045bb471796f2162c66643eb87d60fa435f96408e072ccc82b46cdacb634e22bac5750ae2162c5dd46a1a3ca47b428291b08d3b1344b31469b918e0f4223ec193021a11f40dd4689801e21ca15cc37b057222ea340c6812d6d1a162c4857d18891a06abe924a8ccf42c430bc50b09fe437a302d6b71d7a492a2fdc1ff0e750c2688f9139234e0c248d745cd8792000a28ed26303610cd619a913e899f232c52084cf175d0c863c4878f09d500be0178320890b0f0c00143ad890a14720d9c43b0b36028a01bc585036600dcb69950f23650e8e1d683a2890b12146c743ad875a436c1a6902288872a241fb8a44843309cc22140c98192086223bcd3921c22e92235c7510eb9110e0b4845725b50c760ed87ce85d32f845a383f717c50a8e841932f20f6141483140ff8b320602061c18f0ac901fe1518368802b03fc29d80ff00fe030c00a807f01fe0dcc0b2c165078d005607f837305d2110c3378669051e09dc01280ff00fe08bc174846b028a0054221940903121f3c13f83730cde19a4147847725920c74003836288ef03fc03f83f508d703fc03f82e9045e1aac97c887925e616543b68477116d110e174807f01fe051c97983c70cde4a24b0242e981fe0ba403f80c3828a04fc06142e981fe01fc17492f28853378461242e980fe005407f82e9028e5024a67827f000e395a20ac4290886307c7fd43f5827e05140eb84a300b107de0fb88308783148c08a428d9fea40442888f9c85170fd4bbd8b9280ff03fc03f8673051a0dcc3378669051e0a2a1dfc0192b710eee8a9850522c10a3603f83c1051a0094339861687432d3405c8a50851b0054b0d407f81fe14e403f801501fe0f040128ce1276e0efcb1384e110422fe4418858f09a602e42d0900c80ff01fc00a8ec304fd01fe07f8539002a03fc1e0802519c20efc9db807e8517001c28c407fac4e146403f828d0b420a2c5fc83331fd507de0fb83bb07422e12145c51909c202dc418409b94d602e45b5407f81360a2c03f43ef866638dc6c143c181fe105401283c127950bb6a9c8f9284af0bb412b4219979a2f6c1d88bc6814f000408680a70051076610c810102063cca00ac1d91d86076430380ff004a00542e642ed828e05920ecc0ff004a09f423581d90bf609dc1f792bb14a6297c52586a30d4a19cc3e68a610d9a0bb22fdc373276e1c0c30f869287df17ec0ec428f88324eda0ecc46b04fa03fc01283730c0a0a3c10686ab0c2e09dc98e93b70e061e0c3c7861f2b8648641f781d88c2f4aec0038a488c0b0094aa482e90092030a2e6c6ab046d11ae07f84150282052406143c1832206241e0441581fe1aac91e42e981fe1aac147c025046d0a1e88f91252251095e0a383c682cb035c067816525b5067e0cf82e883b3095c14741a5a0aa45dc283918c81ff069429b81d90ce20a1c07f81a50f6e0dcc67081f5119e54ac38241d9834a14dc0ec440f80261dfa0ecc88701ff0a1c07f81a50f6e076440286a70d121a2cb77852d108a119a0ecc287034a1edc01286a70d121a2c296846708a253b411981d927dd) (ReplayFast.packedGroup 6 0x14dc68d86cb1bd507c63c8917e8327016c31482410dd9020e041805b006e1cb41e8827508ea0962041c05b006e064c30680830f6a1c840f84083806e064c02d808307a209d412cc52d0951064e01b8537006e064c62d82d72a320b720c9c3d3064e0f447a3827306fa0dbc0c9805b05760b4c15580bf0cbe119c2f28677298e17cc30b941f04b21fdc408812b060e199c2c6412b842e04ac3958750832700dc2e085c304ca14dc1e883d3070a0e0c7a3819304c20b5a0c9c2ab055a0b6c16c81150c3204340c98e08817f0b4c16d80be85bb14b4043846680b700dc02d82b78a6e0f4a143c3792801098e62d956b1d11016e1b980370f6214dc1e8846704c6119c296853706e619d49d983b304ca1d0c169923509b61f8c1b9866d0cea106429687b10eca15540fd84870bd60c3c02d42638cda19d42018ce50d2e1cc202dc52d06e61ec433a853f0d9a170cbbc403780b6058401b41b391461dac190416185a6043a070c65f049219d4109403781c2016c15686972dde016c16880e105b6455434b820905ba0aac01b82d304920aec23382630e1e003c00d80710a661cb42f292d503660f940b041b3864e0f14192836b0366028c15c426388ce016c16880e105b6455434b820905561e3c01b865f05a60aec2f286772e3617cc13183772496570c0b04263a2aa0c9c20f83530ca600d410b80a3037a1e94131800a81c300dc02d82d305a20aac15680e108ce197cb8d956b246a3574223844b01f2080415b82c909160a1a15bc7b90a7a04542ad819a81c348ac233803700b60b4c16887e31bb21e942d080e105ce4a440f1853309860f4a070cdd9242e4a3c16c93432bf214cc554861901c10a1e2ab80350c2e0a1c14ac751052a1caa143c68508160fe4136d2b301fa25ca05fc2f503d5002e0f284151e7e03f4238800b017d06ce30c85a0814f55942d385a0806f016c16982d10cea119c05381b3006e12e491a40378f1e092415d82db24560aac07b826d0e1a1cb4387800f07ca0e8c01b426da2aa0f4c1bb81971dc6492c15b41b388ce016c32f82d305a209240d9956b246a12ec3a3844708960b2429e819707d2066a0d9c05b04920b4405386750cbe0b4c15d922b055603dc0d9915505ce09b4386872d0e42084c2aa85df0c2a48043ee833505d2106a136c3d3079a065c08383a317d506ce233807319ca18b490b928f26865ba41648aa8814f119c02d80a72ad648d425c8747088e0b2429e83c30155029e19384670cea016c32f82d305a2092415d80a70f1e189495686db05b6455410181b30e1a0f24299803706a614fc09184f701d257cc34440379e561614136803683670c9c20f8353130e0c3c1e8817908d9029e02d824905a20b4c23386750cbe0aec91582ad0806455414382e7245603dc1938249014e0dac20f86d30e420b242aa87470fba213c1bd40a78422081c106824906a601540f180a7006a04b403e81b2883f0dac0cb869a880719d4672934304a64a3c3ae43e980aa02b218dc6190d110bd60a1814b0c350bce6678a7505fa32e2120cdd90e36548202dc2f500b65672032c1810e060fac10b405b84820bcc17a85e51bb20354032846718b603b43ac805b010b16840c0406584820bcc17a80d501a6021419382d505760e5c1b08353032e1684b83943d07d2316ca8c855f0636566420180650859100e21f80dd073d0c6e15c87290d410bd612082f305ea0c6c2f28dd908ce0b8417185932bda357420f820d0f161824290856501fd0c6e179808508ce0d4c1b0804906e60b5418d80cf1b2e076c31b42f584820214179849908ce18b417a8c5b0f72100c2b7971b05aa4a3c1b540e1870a03847a3449985e60214130c57b06350906120959d04c10a1e39687610ece1b6c083849884c30bcc16a82410cea02141b9826101ae119c14385fb06d60b842c9831509450a1e1b087c084c30bcc1208675010a53b42338c5b2a32098439687610ece0d54425869a84c30b841718743041a0984b5842418cea02142eb82f306e6021412982d50482033c06b857b06d6119c31680730e760c5401442538ec21d9c36d824c8483021419382f306e60b5415d94ed0636119c316873b18b61b6cba681090d86546407b8079050e1df40f285f904a61fdc4038241234e47742889068863754e40cb9688810b0bcc04280d7019e0dcc16a82bb0a1a0f9418d8dd90dda1a0c1e983cb0e42059c34083948d07316c17080f52dd10c6e179808501ae143433a868306360f2a341c53b06360f321f2c19707a60f2c39083e4810b0bcc16a80850a1a45543ba83d30e5a168466d86828eeb065c2d086ed0d0720242c68702810b0bcc16a82bb010a1a0c28683d30e5a455466d87750d031a040b04775a642387417446838cda19d417982d505761a0c0cb818d06e614ec1e68419072a1a0477181608d0714d462d95d088e30a8c79f847103c90216179868301a6033462d959d27264d5c33a83730bd60f4c1e5872d04e602122bac7c90ae91a0e17982d50576316c07b95190eea42dc88c8f752322461401885f92bc908d611a868285e7043c17940938f52024a179c2f30fc20bcc39694cf0dd2182437586b718b61ef43f1c0a30069193614a82a11e7514362338c5b251e18b49a1921705ea14d455442f385ae1834179835106ba1434326474390ce204a326c0351bb2)) (q (ReplayFast.packedGroup 6 0x264015811e81330264296802b0a723764091825d05aa096c30994dd029e01fc1b986892e0e0de42cf8380839b0dcc15b414f8132048c12e86770c26096c168852d005614e446785c7212207340a7846b09aa5c1c17d82fc824702643bc852d005614e42f2836d2b3e4b6409142fd842e152a091c36d1eaa012497683671ce60b5c09182ab042e0b868a1914f0a0a4522091c8cf039a0c2c10b81d881e303c415593cb05ad03a633a866d08325c6439d869504ea32d204cc0e90a7214b4015812301320db40a782c78c2601fa04cc6750cda0dcc20c853908821a249e5809904b65c6416b87570bd60b820a7c36d06d20b5430984f90006016c0e64123805614e408fc1510e0a1052074c5390a5a00ac07482fd05aa184c12d88cf000601fc0a781230882047c215843b058d0e06062803485fb00ac3d8836d1eaa0d9c090959f2d12010c27c934905ae1dbc2c8956b05fa0b1e95d880515062a6c51c8a2515420b1c54c42fd884a287c1d5875f0172135441a40e98a7200ac2968cab05fa0b54168861301d214e40a8802b0bcd03a620d8c5b1956054445b926307d65bc407483810da20f7220dcc5b05e510565f580231a3604ecb4b42fd85fa14e4655815100562fac28e88b685fb14e4015852d08c2117ca238cab257639cc50c8a5f1522295c17e8a4a858f139437a82c688071dc4172439d903a20a454583f7148d0e0651a841b082a2a4454782fdad965a2a160c01300a25d82074c0e9175102c60d580b085030e042b7410ba8d65afa06dca7f19de0bf46624053a88e014a03cce8d05ca073c06d40538c260b5a015c02b0a6e002c02984030c26114c5f5946901ee0e8a029c02b0b9a0f1420183730016182c1cb82b70f5a0a1c39a934b0026014c1b5804d09d25ac43058373056e19b43778287015600d438684370576159c309855526960b5c1b585370d2a003c229853305020c0c07b8079073a107c16085950216139420bcc3f182a0bf452c42c188da30243d39766856f19dc6ec85e50d825f5c3ad4069855606d416b85eb06a201a2140c2d105560b02056c20d015a48a2015c00b08be00aa0b1c1b5082e09e42984109854228b2074c0e909aa13246cd40e99582131c555407b856e058a015c00b0c164d2c0238109005614e41e18179288e184c03d915504062fac68d86d123de3e2480890db0bf251b203dc40300160f0c309837d03622faa015c00b0c16511c3098687079a04240058403072e184c305934b288e0b5c1b5832702f2011c0158013001e0aec143832529be177c13d915519f24ecc23883d90a6a14e4074854300f60a0481190d50a12436a140c2510fee1ffc91087d32aea0a047c04471a696003c009861306d60c942ef827b2766011c8aa94df26920c0c21b85390a6a150c68d80352d0611b42b3855d109d11b623681d90c7511b660497670b6e225c44a881f10be129c1d08bf105fa4e2452b407b9eba42347e090ff00f50426005860b288e184c20181090d0d110e22191e50a1241ca084c61307a60f4430583730cda042420c8f470e7617ac229862e85e71c941794455a3b2435c89391ed026a41ca221d07723d2140c8f640bf80e602fa21fd0db239e3e2426c91ee883f3e0c86a91c909b2479a20dc443152510565108a2307ee285a206c1c90b9d100eacf800a87f30aac0c143e98a1e1fd21f2c72708aa432c2fa90c887b30b8c17382d303c50f3e67c82d686f306dc061400b86de002a1bbc0a32ad60b5a1b7c19d0005023e0478002866b1ec49bf43078b2e4802096d3c705564fca005c00b025a1cd43bc412d801604b41ec86010e6a4aac933925b07b6187c1704093945a2974527809314a10b863d8873d0aaa081c2e242dd8206040479a412d80161cd4005812d0ef10ade0e381c91f390906120905c825b04b4763812d01f6002c30082bb056e0b5416e873524ce4aac92d8621287a11e4a8c93810aea0b843b087670fb10b8607584730f965bea16ec76b0eca002c39a8752856f043c096c12d00161cd415b83cf05aa07ac3b2876b0ea50ade00587350c02496c93382e100161cd4955861f0c02496c2aa82dc825b002c39a812d0016180492d9400825b002c15b873506e619b430092672556496c1ed83d3079a187c08386e106ee155409695c303010ade15b82d100161cd430082f5a4ce496c17142b786e619b40058601056e0f1420c926724b6155416e82e185a60b8a16ec00b24ce0b5c67c87e2856f002c15b95390e6a1804955925b07b6187c19283df0fd20daa15bc00b05ae1cd430092672556496c67c861f07be0adc3b687e2856f107ca6f8555030101767c2900d220a435c02e807a84c309845f4428389460b82130ca4b17de1b2c2bf84b084b3485c41586e50a7a5384b0e86b30a5509067ce849720d107c60a5840c837b0a0c27540fda01a03f47c2419396b602e452f4037a5220b9a005c0370a72002a041cf4301fa3e8202dcf3f01fa1052005c1930106002c169805b0c5200dc9d995ed05c20b8ca8c820d042203d429b83d107a624ac3c5878f0a6e0f441ca8353061a00a406b852d25aa59942cf81808017043c02d85e5010618a401b86c10cee17cc30682b705ae0ab49d99235055607c41199399035213ec12081bd064e0aec005424186a6052c3a6878f0a6e0f44416839483e3455410b803503e2) (q (ReplayFast.packedGroup 6 0x1672033c3d5195a1004627406180c207cc2698a6c80c329ac26a8c9a807b00ac033803d06e601e411782572e52051c022808905aa018203cc067007a036c03c8099007a08cc03383730352048c30682d102520d5c0e687b10b2e0c1c37b8402825308cc0d48369206607ac19285970bc9048e6d685af0a3617943d896528133019c01e809901b74bec16980d706da050c2bd8282813301e401e823300ce06a406d860d05a2096c04c8357024619b42cb92090719048e1b985e50269026611981a927320dcc87e81e30876026206dc079007a019c1b682d7029608cc0d48123055a036c46a412385ae0b6c46a40998a8202c49fc802880f3019c01e80790296567c04c867502520b441ab8122826b128c2f582e48253026433a807900ce567c1b380030756080c094830f0d8604ae46781248253019c01e80790132052c1b9836728b204a42d741258776459a04cc5e51bb201e4033803d0286052c04c860d09461d6a04cc5e5007a019c03c814302960dcc04c82d7055a0aac01485af023f515413980db8f1e1ac204cd59f0286052c1b981db019e0754137802900021de4233407980ce00f41b9836d06d20b5412d80790ee6184cb5b8129119e22da03cc06706da096c306836906e60262033c02b00ce179401e80791bb20b5490e809d8c1a1f0a03cc0790a7200f403c80670bca2fac1178373065e01d4ae181212bce05140d6860f01e603dc02b407997d601e403385e5007a0cbcae181212bce0aac16b946b042a1e242e9407980ce17946ec803d00ea1c1403c809d05a6316c06d82f32cbe459a04ec4810466078ca3d85cb09f622da03cc075075a04d432f976b0bcd01d603a82fb00f20d1c80e407986820cfc815407586460d24857834d2035019e0158675007a0dcc03382d505a201d4ac4811b0a6a013c309825c80eb019c1688c5b05aa00f4382921d03d6165c309825080cf19d4336803d00f201d40a2813f2b3e019c16982150f81019e09f81450a6a14e4a2c82bb013a019cac883ad07ea5ac446a827709120ae203ac53906e60594046808900e9046e117816521fa51ec084c08d015b0224014406786e602b4a32828f02d208640338456815b0dcc0b2818505fa0234044845b015901e601e93ad17d601e401e9459065e570c1ed80031ce6080c02b4079807a04242cb96b103d60b4c06b807882132fac01e8373065e0bf462d82d30cea19b40f58773012e1dac29e96b706425d3a02bc34b1c5a0d041a290b6807b00ac02b860d05a200f495b958905ea119c3a18535023d00f602b860d00560dcc12d811b06d200f404cc5e5056e0c341a1403d813200ac08d836900ae096c16882d50c1a0dcc62d82f501ee04940018129119e41247b49165228e4aec68d803d03860422094c30d061e0dd2092c3690a6a184c27c807f051a00d41518653053e10841d0411b80ae0d5c12d82d10c1a00acacf811b0247000c3e0930f1986119a08dd59f00ae0b44306802b032a14d40cf80938e86119a02bc0990056015c049811b05fa1de41b68d1b006a316c16983f906460e1c1d883b50741046e015805706da2faa078c0031ce5024e04c80570cea024c015836d00060eac101811b17d5024e33a866d013200ac02b836d06e62fac17e80f90126116c0468089015a1f6a049c3ab0406046a03ac6750cda00ac1b6837317d6116c19782fd18b61a5c9d98263055609ac0db924b0aaa48e202bc05702a20264015805700ea17943bc819501e239ccae1832f024901d602b81510cea01d41b9866d0832015c04c802b0fe60a3c19e81210c0a09d418c81550022567c33a930f07ca0bb40ca817900560dcc73982d705b60b642aa805903761e1c234809317d6346c3688617024651b47ef4093840621b42a493df109a16e444a885f094a0e840c983b117d501d603a805700561794af38081865e2faa03ac057013200ac33a8081029a01d2040c67500ae0264015819500eb09dc07883ab28ca080c174812880af026401583672b3e015c187830b00ea16843bc8081012503a610b881b0bee163c8a54093800639cc10b881b0bee163c8ce86cb1a3502062d081950a6a4b64095840b052e163203ac37301d1015e04c802b06ce048402b87b901e20f8202bc099005619d403a805706ce06840908287000616bca6f8e730bbe0204101837308821a2413d8d5d0f0e213c8b1408182625a240494075a61e496c1ed85af055612449654057813200ac1b381a102420c9cacf82bb029217b40c4853503220164276863500ae37642f287b90b420f8438581151d7a0ac434b82710aea03dc062837a80af026401583670bda016431a818902920644276853509f206540bc81a10242567c098867500ea00ac19382bb06e60b5c1438e73055a00a402b80810127159c95d809280eb194498783db0c4201d42d241a1ab3e04c401588cf03ee589c0ca85ed0a6a016427c858b03420de41ee86750c0216843a843dd832a0eaa0cfd30f24b6067a1d5ce73261e09f21bcd62704062fe45fd84e10f4e109a1a5ce2d069642a21bac675068717ac46a433d8cda19d41ba873a85fb03dc08d413585760b5c62d951922ba41248549111026a459a17dc343067a0d1482c425d98b61f049a1930708cd094607b85e68103185ca0f82510ffe1f4c040814f880a4aca091cf711ece14147b540998a72) (ReplayFast.packedGroup 6 0x540e484e881130274acf80890a7214b4255846719061a24036807106364fba044c089011a54e49e580a1013e0164b44408d813a0224acf80110cd619c402882d7055616840468535032e0d9c73984f90505023616b85a106e614f411d8717011a0f444678e7301d10236220853d02ea02341a9869b05b209d423e8756811b0054b1e87568113567c0088051028e14f404483d1119e02c2044c09d0022052c0a185b080ff1134349405b828a03f2008c09d01c214e433880510a6a0224a23959f0c264d2c230845308be003c0088013014e07ac04683cd01fe06c402d807f01ca219427b8159030503fe670837d22aa220c18c81b681cb07ac02d807f0886067c0808864811b01d4739807e8113038429a809d0a7219ac338805106e603fc2328195011a06740449391098201d402d80e505a6046c2d0818109f21fcc13b904d22de14448ab40e5832a06749c8807500b629f40c5819900ee0dcc16b80b309da51ac38881250fb6039409984f90fe609dc35e85e705ee52ba099c07500b622dc0f2886d052225ec5f440ff81c214e40998397032e03fc16892fb0f4a04f440481d90ca61c0c330849f066638e207fc373013a19c4335813300a203841e68419032e14e40b2864503de1a4c0c786bf01fd059604e86710266014407081970a6a14e4233874305a61e940c0822309f219340d8807e8267038404e81a10d5604cc04e80e10a720dcc0d081650b4205dc32286a50d461a4c1b881808343027400a80e10a6a14e4335867106e6062490e81770c8a1a9435186930e9e0b7c19787f300b61284be382d9278a0b4c91d861904da04920bbc0150a6a14e41b984671ce6485c433862d0d1a4a449e2821905a606da080c1010c7104f60cb87a503d50386070805107a5049e32284590d460ea2092c25d14f1038604e80510e0a000c33880e105a24beca11813d023b078c9b640e1813a0144382800306e6047407087b7015e191422c86a30d260dc416f832f024a003c00d8153116d049635180150cd619c41b997c708320e442d197cf04224db416992bb100a29d2070c00301c214f208ed4472b3e117c95d80751ce6292a070c6710cd60dcc38b8015016207bc32286a508b21a8c349856d165e587422e40b19ce6119c29084470a86049204bc1eb012e541405840bf895614b464140af8d1a12aa04ec051007901fe1308a7c80a32164015805080b7016c67585891999016e2be857f19a501461b9809d00a219b4145825f0c8e1c0429b85330a76117c232845900fe016c16a811c80b70dcc04e8051051619b412f86470e0219d437785370f5a14cc29d845f08ca116403f80af06d2261c187805a815f02bc168826700222fac011803518b604ec08a96ef01ee090203fc7ad0d9a01fc676866280ff1eb41b986750cda1bbc386807f017e013c1ab86c52e0e40c4ac840bf864e1aa43aa82bb05ae5c640408035055a02ac08a96ef05b620fc13e941f0bfa1d12040d46901ed01fe33a942305ae038416d827d01010146093805106da01fc1b4853309f2184c0c0405186e602740bb853b0a660144168860d2b3e000c049405186e6027403f81270a76000c29b85330e1a0aec1b38e7309f202fc305852f08a601440e1820904d610fc280841e817f049c1b3812100fe14ec0018e730c7e14dc23380bf2d1206ec16b40bf829610c405f874c824f049c03f8373013a14ec29b80af05a24bec95b81eb04de2fac62d81a10ca5049e1b9809d024e05de38e872f0039049e29d80030a6e48741b9809d1ce64874040c20300ae2faa03fc373013a020202dc5330a76119403f8f3f00b60a742d6409d8ce219ac32786ef063d020629b859901020dcc3008dd9031e179431984fc810302040bb85a12aca16646ec85e50ace0024299853b2cca558400984e309f2049c9a88369022e14940f88269013907c603a83ad0bce194c587873f08420f9cb2c863d194905dea6e860d023b0db4057c07517d502062d095650b3237642f28373010202bc300853303e502be004853325b25582040c5a103ba567c0f095650bca0dcca6e86d50c1a0b5c299853b246a02bc00184670976112c086808103e2052c1254081823a18fc2cc855102a6003c0bb832b01024fd4ae1413587a60ecc1e8407b826a01ec0fb42138cda084a145c00900be0292141c58d042e102a139d18f20aa42dc89983370b0102c60f180b084e313cca90426f82a22022135d1cb1f0a435c26c91ea84c715f42b885891b6509765398a7f08f629c202fc66d0ed6017a0a6c299029a5b4c18441cd87ae0732129c24704a5094601288d684970f14391422b86e61cf2110c24905dd07ce0c787ba82e708c442940cb819605ca0e6c6ff0e29072612582cc838f0dcc39d41c586e61bea0d0c1a126e20d3a0e1c43924520c5407941bb855606de10b81d90441048e20c81228343232c26784d7034105260a481c9038e3e5a0d0c8cb0996133a0cfcfa1202e1424809419385e2083496b419184563fe20aac44f0a421c44014830d02861b1a0a6d1772a0e42da045c41307aa0fec5c3407b80f6022a0a4d041229607147e7413da57604f431c9040828b040c0808f36807b00f4532413f86020b1430c4135a28e3f5c8ae9163081a4582094c28b18d5048e2a0839081b7001c3e84099888214f4223956c80f30a5430b406180c2)))) (q (q (ReplayFast.packedGroup 6 0x107434b807080bb0dcc0088005008e182433687610ece016c01180830a7219cc3a9876d04a61b6c3a093b30456164c0de97cd09ea03dc10685ed05a622f4740807a80b71b7437781fa8047001402380110cda19cc3b6860906e6016c1d981070e0a1bac35b86b9071e0e3416d816d00a6017416b80230092054a02ec005002219cc33683730c12016c083804707661bac35c838f05b6014c35b876d0d2e1ef438282d50701016e0018011000a1d843b386730ea6011c3b6860906e6233c02d86eb0bbe1adc35c841d0d2e1ef43c3805d24464adca238e731ba607ac5f58085029201fa02ec011000a1db41b9860900061d843b386730ea6011c467805b0dd6177c35b841d0d2e1ef43c386b900ba1764b0d806917d600d40428571082d02168a590ab066244ba038c0f700e101a616a80c51ba5017637586b90d6e233c007801b04ce054c011cbeb00463484b9c8331027640da02dc7670cda19cc3b6860904a61b6c3a082872766586c2c997cd05a6374c062934b10de016a023c37300220014042805d0ec219b41db8047079901763b0866d076e19cc0058609020e10640b48ee32cea014a023c011000a1d843b386730cda0edc3a98069010a14e40bc800b24461db43048373064e094c36d8741288e4d2c9d983cf037a0f6402380f7117a4554427805c810b001400883730ec219b41db86730269020e3b387610cda18243f9828f0d72093203fc57116a901c68b1915309fe4582034ce750015001600282710021001600880050c9e1a943518244800b19ac0088609000a1ba4aa086b50cf1016e309959f06c9001602d801106e600140388069253a06540bb406986e6004402d800500e2182429d86e526c22cb4415806906ca4b8c76140058c12184cacf83650d720014596407180b600441b9807f06b601c400180150c1202bc29e924904b101fe001805b00220dcc03480718db20012034c60910562cb41b2846705a2096c175936c80b7004402d836119e5016e02d8cf30021016e008837300b6191435286a306761a4a02dc36f00b5019610b8543231d016e057805b098200441aa835f064e19ac30482bb06e61cb4a70806903d63a0c16980cf288e035c21d846700e245540328e81041a05ac2a1814d034a098c1054071a42e05544334069898233842cc95652ac20144a19868b09060acc2d3819b031a035c27780f280b700441aa805b09824b7202dc01106be182402d83c307921684a70882b00d2455410b807f03b2511c2c6850680d3485c13d8467001e4d2a02dc01106aa016c032c72d0d35016e2d0801106aa0d7c1cb860906e61cb412c853d011a538431384530a0e0e7410b9713085a134c3f54051a4f21bca008c051002219cc01e401180b602740088465015d004602d801100ca000c0ca819d06d9019602d846100220dcc97d80030a6a06540ce811b06d2168427c818080b7004404e866b0ce201441b9806905a24bec12d805b0c8a1a9422c845f0d461a4c032853901061cc418783710e9601c497d835d030204742cf408389420f4400a406586e6027402d86450d261a8c22c86a5002201a4168805100ca4d841b8979680e3048c2d1958080cb1284926405b802201a404e866b25f60b44338805106e60194057805b036a55f4349861307d61664038807f010614f446783d10e2e1134295920d241215d203fca4d14b629445308a5f09c21bd4116945280e3014404e80690022019405782d100b655f42cc83eb0c264bec03f807101075eac2ba826c80e301c417b856880ff1664309807f029e0a843644071919e0f441d2405b80ca004403492fb00a201c42d081b700b6184c199971319ee05f41ae83e90a1645fa038c011013a019403492fb00a20dcc309807107a2005490b846680e304f412b4065802201a412d82d1013a19ac33883730832019418581630e6d0196008809d00d2096c33592fb05a219c4028808500c9016e3f3805b073901961b9861300ca1edc29c852d0956119c0fa868b2e0201c4433892a80cb184c1b985a10112024c1cb83c3011a01943f3839d0962020c288819081270dcc1b4830f061a16a4218408986ba0d5c92487f30a790216008809d06e601a402885e30ce219ac20c825b25f60b44309808506a20c4c187830d002a1a4c2d482790c5a12ac01480970a79021697d8671010a14b425582331d3e19540d484f6810b178c97d82d12d5a0d7408e407f834e2adc54e8577157d01a60088089013a0dcc03486450d4a1a8c407869280d30274057801101120db41b5809d0ce201441b9807f0a6a0f0c27c80930b4202140c0944700d102161b5836d010a511c9a5800f058206dc2ef955d22a9024e008808906e6014404e807f0a6a0db4338813d288e0b4c049407f86d60db433586710a7a0f4438b8f47061e01fc441408d86661ff43ce839e81130dcc04e80890c8a1a4c35186a52b3e0044193866b0ce20aec050808d0a7211049e582df06e20d9c1ef84190e62056c0c783770572053c30b96d305ba0a4c529408d86e6027404486450d26004404682ab0369023604e80890d461a94322959f002219c4053819702820232053c373013a022432286930d461164352959f002219c4028853d02de0b7c093808d2bf21a6a050c373013a022432286930d461a94acf80110ce2052c0a19203011a16c41ef408d86ce) (q (ReplayFast.packedGroup 6 0x4762dd800b8ce604740059447026f028c002411d827e0474002808f0ce619d40b085d6823b001405f808f026e0474155943d259504deb40803b011e05f409b8151208104fe00286730cea04fc92d823e827f04fc05f86730cda0dcc32380052d02023c2a28151021e0b5403a8ccf19720be45f2413f800a19cc33a825106e63b74311821324cd04f6323878c8277182ca9f4135826a1ea43cf8d86826b34ec3cd8d3e818f1aac3ad4089a4920724278406f85aa037c1b982d504d2076c0ea86d302860d5c024806f05520222037c06f2dae031c3a640cf8f061e243c780ce8267511c00040a181da0282094c4cd025229ac2628a68825313242698c90824f012c1b64087804a021a017c2df005d049632e8798812329f462b809118a5048e09c813b168d0416a1092dc813305f414f829d1ef100360948099001a0ffc0948673020904760948005023a00341ff8881011e0b447399762823b1efc08e8b8907e62dda08ec3f7081232ba082d76d05f25d8a04cc005025200341ff8123072e5a045c98d0f07fa32e42a7866d0cea04141b983d1023a106404c4123ad02000c082800d07fe04a433997630cea0eac97d810e823b00341ff81290ce604144549681162a2e4c68783fd1972153c5d4976d0f4211dc2378d3308f210f410e8bad1a6904165c98d0f07fa32e400683ff02520dcc36f853708ee041405286750cda1bbc4518004820b00341ff8747103200341ff87471a6e2e4c68783fd19720dcc38085330e0e34d40828b8282375a0401a400d801a5c3c5c9400d88220032089c76d0372578c71e86590226545a08cc36d06ce012428a81e12d0231b2089c609020207f2083c40f2695040632d817a81ff18fc9c940fd8ff6203417f40f7890a4b8a079c5f90536177201cc6ff007103be0019681000903a60008005256903960128004812b025400540e18f5e299206cc02508be000206bc56d044207241f840cf822a07f4a1d81ec81830f4c9c583d0817f4ee400240a78f1e14a4b58409195d6089c3d185b50e1a145c0ae809118b2587c05381d32b6a142476740a789a23142048c70d0d76024457580a7189d02460128a6309a63142021c0430122061c22b402f86fe00ba058c7af0c061d8433486a3083a12ca041c2cb0105029e3d582270cae56d428487de811b02345b2802516da0be45a240a3ad02000c08740a1ad02000c089403b8076303c56e83af17c9027604e8d39044a2c9204ec22d085d02662aa8334812f083c4504095804a0002046c0070119024e1e883e3064902365178b4481170e1440a4089acf610c2043c67b0cba03ba042c60b0015007e00f83112b7101e61ea807300f2019a041c095072901f62aa859b0a4601f2040c2f9172501febb184730ac5017e3b6805e80f7322417c8c7280f331a41fe8b6480e7022c033407183f20b3c4014069aeea04641c98c9a80cb15bc33f405d8b325594ab185212cc9016e06f80490639011e2a683c08003000439a800514ca00140008733097d00de9b697d705c5000602d868d000200141b98037008e015630495e30dcd00de00080370f5e1b6c35386450be100de00080052bc61562000c0052cf600dc0008373008f1ebc353864508660f3201bc00106e600dc32286a308660f7c1e8853500020dcc219866f0cd21ebc002805d1d1e0d440078013008d00de000866f0cd2001443b400186de00040cb80550c8a00dc29c800506e60f3403486a30d4a18049d58397070a0df408a81af0362063c003830480ab00dc000800508ce065c29a93ab079a01548aa8007178e2f4c5248bcd17ba5d0c5ed405586fa01cc043886709ba0cb429294ef00a901761b9880f0e16030201bc373000a00041e180370c8a1a94351819700ba019435186a50c8a1804926880f044101961b9800500020f0c01b86450d4a1a8c0cb805d06a248f4178820d0bd20fb202ec60100ba4cdc4078530806f000429a83c308ce485c0028e3d00ca1e1401b4065800a12fa000c06500020014034c5bf0fe1019600086a50d46017400287f080bb197c2b78385094100061e98467000a0dcc1e8800100ba4fbc032835302961a6c29e838300e6111c34686d30e2204340ed97cf00d10196000805d27de119c29e8521030101760008467000a017491684410d12036405f84670a7a148404c80a300f2206a02ec00107a2119c1cb800501be01c403287b70b8a081c02e807b06d50176306805d0cfe19740b54065811a14f42238817104a3d5c03240719e8e183433f865d00d3028c453400187a2119c002806900e200041b58f47061601fc0029155000e22ba000c1430296000426185db027d00060ee81d7000202fc29e4071abc638f4747860d25f64a7c929822103c60b92034c00507a2119c03480710b4201fe3db807b85025f6433f407186d6168434480be80d3578c2338e8f0c1a004c929867f0cba196c2d0859f0f6e14b402e877f0395017671e8e8f0c1a003c273867e80b7001453240478efe011c3b28180808f17640c9868e804715cc428401190ae1992002c37300221824002866d0ec21d9c02d80470ce61db43a980230a72020c034922300ba184c029944708c2114c37582771ce60aac0f592bb01021ae41398a51146a292a034c3730022001402386090cda1d843b3805b0046020c29c86730eda017437582770d6e) (ReplayFast.packedGroup 6 0x6ac02280ac805300a40138373275a00ac3d781c50a7a19a43378717009a5ac4353404d8d1a1552014c027001a0dcc014800300561ebc026836d08be4a543038015001e19a4351806b8aa61722026c7af08c6117c1b380150c461a8c16f85f0805702145324029828e0f1c9b4836c804f009c33980d909bd009e042802b14c90036076800d010a0e9c03781e102860d9c9a480a50ede1ebc01e400d86e600340138029009a053418684a2809b027c0f088850b5601ac3584029801a0dcc36983c50786009c006809f040e08341b993ad029a079c1868595005201b41cd4027810a0134024804b00020db2006c0ed001a0124093400d86e603ac07680bf275a1c44006810502ea02840f08119029a14f407186070716009a050c175275a5ac42d5853d0f5a151c0508026820b04340ed83a6801b05a400640ed810a04ca075c085017e1ab2072c00901490346b3d8a6501c21a9a032c37301a2019436b87610291019607280d10c121ecc38c806481a3511c06880252f1a000431f40d18d4613f41b986430c020394080409d8cba0514ae4409b8136321a023c3710e9e011c9784099800e0a4c12a408b8402093a042c08f2aa90206398871e806337ec0188b3a80ff01fc00a80af004a1ab407884df1c7a09ec003800b097e2f345248bdd17ae1e0c3c084d3016a15ac542817e80ff04445324035979a4e345eb401d81e2042473940178db61b8c298400d845e1e4a005c0170236005c4318003002e00d407696f5010a007c005870d2122005c01a800d0006020400e8c5b2b3a01fc04c83990df101fe848807e810b000c00b808b006900360018017010a00d4006808ba87a04b2042c01710c5003607696f50019020600b80830069007600b80352d02000c132801c8077007c62d401d80161c3400b80352d020f4400e886301da0f4c1be8105007601ee00f88808077005c01a80ed10c600ec17280852e7500ee00b8863006a03b4b4080032dea0034005870d0f7204741e8801d013a058404587392eb50076005870d002e00d4b4083d301d2218c07680032dea007476e80d10b4203aa00ec0170236001c5e78397002e002c386800315ba00d41e98c0f01da5bd4040801d02c220e414390f91a3d007600b800304ca00d200bc02502d9002e00b807b0016193c01a400b811e099400e802510c6002c04780ed2dea168200ec02510c6028c06680d30016047404780ed2dea020409a968100f6007408b816101a200ec0b28697138604e423941658016009400b808f01da218cb7a811701a2020408e801d0822028c9c9816f251642ec1498f768077087c208968106e60a9c9c68893113e0a24413883d02ce00ea08bc53700f5007603d8537004a005c04780ed10c65bd40409681162a086c05180b30016047409a80d1003a33a4687401d804a4f1c3c78785003900eeb4080250822108c1cb803b0512045c257830327fe347a08ec11d1a7d03460b0808101a2161c08e408181022d3a0b0c4ad184904766c382f91855034611a8d3880170344012800a81a301ec00b8373114e00d434686490c861bf433c86cf055e00da03dcc2900f6047200bc0171852034408ecaa105ee34f2068c017185201ee01281651b09005e08e816d004a5a04076800302e2058403d81730a6e05dc068813102a21a24256809d0666020409c8d3f002e225493e8dfd1a1e4f1c15587850d2a1a440e688e88273020417c83b91b0e22e4b4f40d1804a0344040c081174d03462d0813901a20ccc3bb4177ad02009459382f9162905ce08e816d02e605c203dd681000600940038ec700f505ce012800700f505c629b816d2d022b7400180ed000e2f3cb7a8b4f043630ac0128c250b0e05bc34b8473054e04e444a927d1bfa300c41c839700765b94144416f98565a0400180ed000e2f3cb7a8b4f184a161c0128c270f364e4c9e282a51c16300a0b6c005114d047608e800b801600d40b5c01f2725059617c8d3c8017002cb3d401380260c5c2f74163848e1cc40b1811482c305840018df902c201140778e8e82c71bbc1e64161a2aa058c14e816082c745540b1829f02c1058e8aa8f61050a0586074961a829b05341b5415b85265dba0acc08f288e043a0aac32704d201d20a9cce10aa9053e319863e829b03a41b4414b8eda09c20a4c6090b5207f20a2c0250cf503a60748141a5f6028a088c01f0919034683f82a11e8501a60348025025101ce15d80728197353411b40178afe005a042c6710109007e012801e81830dcc3d7864a8143193c11e4017844e005a049c3bd011a58cc524401f803e020e11c80a0803f032c0479681010650f4087967b17721d2400f82c90181007e065808f021e2ee43a480ed0282020cb3d82e725f6001c00f9681012603c45e68bd72d022b5497d808d0ba22f1c1b680491ea9032e04781610cf9024e27e926681070b4c051401fad02051405f93ad003e032c3b287c5010615543678874810703b411882490f1e153c16d808302e205cc088401f828a050400f8092819703b40a280bf0462050432f824928ee5ac45dc80cb05cd024e0a4823104922ee406596b118ed007eb408145017e55c430687c501da05040a48bb901a2077cb4292d72a7a007c08c854f0125052604794be828b4ee433e4141811e18240b09570827f002c08e97090cb61804b3c84fd0af1))) (q (ReplayFast.packedGroup 6 0x3401a800b0a76001c011400b806a1db4014863f0ed600dcacf804705c21db40148035006e04c401c80330ace044429b853b00160234030809b038216e444b87e51132009a005c03f001602ec5218a4114661a7450b403f816e02f454c8a9f144a2a740ae977c806f1db4163836c806b02cc019876d007a00cc00688c500521db407d9681003e14f404785c327461e5496584672b3e184c03a960500ce10d2019c6732cf6054c014c0290ce60002014c76b0eca0ca4955870d06e61d943b684fd08be14dc232853b029e1aa40198029000a0102014c76d0eaa007c2a7802902a2000c59f8ad100160be4268812315c500ce30080bf2cf100a68b391530bce3da40a8921d0066078428f80570bfa42a2011d67102a2000a00ec1512ce21aec00140158e0a00e401040138d0a10a2001c0032091004600280008007000c821845f0006004482140038002000c16a81368007004c79e80150d3210dc80d8003093a123c24d8f97208e413432e94e9197622da00ac015203600fc2ff80131e7a040c02480fd0131005600a8f970016012c247904705aa183404e4015893a002a009c0ef0001004600884611e790046003904f20921a7c229904501e6184c80d4003800e056c8214001822229941b980010006038468286af0651000e71e8001800629941b9967b000e004c219800108be04ec057922b0251000600080108027299400e800100261a9400a401d94ca59ec01b865f08be182c43b401394ca000c0578007015604a2008ca65002a1edc35280e10f021e0c008800306e6001c40095e300d202ac9ba93b318b6222415a822100261834542801d1b922f343088bda802b0044532967b000e1a9c011800d0016037c22f81bf0c8a5f3c2f880151009008e532967b0d4e4864008800306e6001c00587f11c7a578c32f865d0eb6316c01b845f040e084409480890b8a14e40898871100a552402d8406802b00a443893610a3100464528a648007000c01a80d914c9000e01a8a6506e659ec00386010d4a002c00880030086008c00a87d5252a4ad43119337001e04042e4832b0cba21c44024043806a299400883732cf6001c022800d0086037c04988711fad01160038a49179a08a453286a50c0218c41b9967b0fe238f4af1856f0cbe1d6c378871d0b2600dc106887117b6035cabf95a8806b2994b3d8007098202bcbc68d05002221c4001803522ca3da41508a492576090c97d807e806b000c00380e907a60f4425b8bcd17b62b547328bd72bea5a8cabf401194ca59ec0038373001600440068d0501be010c06c845f037e1914be784330a322012008c0350a72004201ad5e31c7a002c022803501d2519c30680c6806b299405780352cf61a9c3cb978d19c2001c25b8bcd14922f5c5ee8bdb0452160c2228895117e12d45e586410a3258345e44035800e00a49d584b717ae2f740bf858300690116af18e3d14ca59ec00383730c021a94110875b0202164c01b820d040e03d43bd808b065601140ab8dc900521f3419c401188ca59ecbca8a65000e5e340088dc900aa06541d14011acf61a9c3cb845b28d25e5403b8e3d0016001c0088a4917a22f5c02680e702be051c0464011ac1603dc008404d94922f445eb8bdd01ce057c2c1847f011a02d4059822f20650126149829d2035005600a92b504f9011631186010391010e37e84fc80831e143c7856f2e1100be00c8560805b0124090821518d9009e57980b914350036013822f001a18243b6802d035a518429d81d0805b00b4006876d017e02145dc802f039e0112017c02d004e02fc042818900b500b6013822f001a1db405f8085240207a496481ab2b720112013c00d0ec21d9c016802707960f4c2a383b6804f00343048761005a02fc1b980cf004e1b5c0a48528804f00343b6802f03d602fc304802d004e0dcc9d680410a7a517c0788007249251841b1402f800600340168027017e0dcc017804300821c14a23807e808702fc00686090ec20194b3c81fc805f00343048767005a02fc1e583d30a8e019433d402d810a0dcc00686df008200b4a238761005e000c37186db004e02fc9d6853d026601fc4678709018214a2020c7610ece02c43a9402f828e00bc117802d001a02fc042876d040a4bcc02087ce805f03b4016c00d005a051c3b681ea805b003436f80bf275a1db43b3876103d648046d3835b28c214f4924967b019600b408a4027817e00349d685bd2a5250dc289849516861b7c1ac83c70f8e078c007853d0ed21d8c92485d901950036013959f001a0214000400d800e003405f8029005e009c0428373009a2994b3d80e1001619bc33480f901ea567c0548043018a00543b285c8809b00bc10880bf004e021402d402f810a02fc0178045a6da2992017c00d017e009c04283730cbe00bc3a4946102422994b3d80e10cde0202017c65f001a02fc01387ed2b7201642d9402d8c5609ec1df8712805300b429d80c8804f009c1178007017e00349d5808514ca59ec0708dc900ea06c401782df039e17c43b2832901a1009e00380bf001a00b40138003275602141b98a652cf6038412186690cde019435683d3002a01ac03f4027817e001c00693ab010a0dcc9d681eb03c61d943b58a652cf6032c334866f0cf213ac0b180750121003605f8027001a0dcc0148147045e06141e3836d28f6) (q (ReplayFast.packedGroup 5 0x1cec36e80170a7a0544162844f021e1784a1e812e8003009400080030c160012000c003004a0004002d73b02d50006006808f000a000430685d5007600940018dd9003e119c00a800700121144005878f02d5002604782bb2d02009492484f11d8e043c2d0800f00a203c4016847308a9001e01280031bb200ec006808f08ce0054000860d2d02485c13f8473000e14cc290812a800f00ec012800d011e0004233921704fe000c6ec801508e6179422880070032006c004956d00ba4b5400986a0802b08e40184007ad0214f2001c00100065ac40b54005801a000401280050cfa000c0724005802a0004b408005000e007200ac02500f619f2000c015000100360068025057a003400ac01f00a60252006c0150042009c00180a3005200ac0069447003e5a040a887f900f100ae0128021014649c40138003288e037409f4029804a00840138003002a1d9c3b080a7012d009e1c4802182d6008430080252e75008e06a81a2804305ac001866d06e60094b58861d0a8a124a00ac07b004a19f4b4080250282028c06980d504e23d52007c3330f3a0fba005c00f005d0016012802a8007020cb40800306e61db4002866d0cea002c02f853d03660052005c7650106001433a866d2d02000c1b9876b065211640e3800b0a7a04f401080a3019a034c08f84488017007c3b28083021619d4336968100060dcc29981b3165e32aa002c0832d020094001876b0eca00143008329008213f429e808901b50016041808f004a00341b9876b0b36231400294470c160494b0793a3018601f40834005811e043c0478467004a1f1400f87650106042cb40800d06e61dac3b696e102aa0014bed8527004e228c038801d00e6194a002d681003e020c3b680ff0a79000e3b587650052000c002801f011e002c0118239011e07fc9e080318fae3a4a005c029000619b433a837300be0014b4080bf0eda14f40d98151011e007c005802380a6119a005d681011e114c01a4005800a000e006800b00463f3c0148fdd00661db401b860b2b3e533430984532ae2000c7988fa900ea581425e8fd31f8a0b0c6508030806f1db400580231fbe3f4401b85051fb100de011800b1fa200cc014876b0eda00dc088803c806f3f7c31f80470a22000a011c0330f8a00a43b5876d01be511caa79681011e008c96a97db0a5a0afa011c76d01be5a04aa79689288e22da005c76d00661dac014800b2fb6003401e87c50046023c296968101664e8c01a81252c1e01f201ac2bf116d009e0478087088e5c12011c01f0eca14b4085859b2d020dcc3b5876d02a21a24220854f11462eb402387092ada16bc02780628017) (ReplayFast.packedGroup 1 0x1102b20004006808f2d020094233814b02220dcc01182710ece1d84336833503fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37379 : (runProg 6 (evenMask 217) (s37379,get4 s37379 0) p37379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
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
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h42 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s37379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7008,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1508,(R (R Z5247 u84 84) u96 96),Z1508,Z1508⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6076 u104 104),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z165 u36 36),Z3718,Z7169,(R Z165 u36 36)⟩,⟨Z973,(R Z4827 u96 96),Z973,Z973⟩,⟨Z1911,(R Z5382 u102 102),Z1911,Z1911⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6291,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4016 u102 102),(R Z7370 u104 104),(R u24 Z369 24)⟩,⟨(R u24 (R Z1207 u23 23) 24),(R Z4968 u96 96),(R u24 (R Z1207 u23 23) 24),(R u24 (R Z1207 u23 23) 24)⟩,⟨(R u42 Z2142 42),Z5628,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3056 127),Z6616,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4296,(R (R Z7698 u94 94) u104 104),(R Z589 u44 44)⟩,⟨Z1371,(R Z5116 u96 96),Z1371,Z1371⟩,⟨(R u42 Z2361 42),(R Z5812 u102 102),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3248 127),(R Z6849 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,Z7045,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4739,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u24 Z1617 24),(R (R Z5279 u84 84) u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2623 113),(R Z6127 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R Z7220 u104 104),(R u65 Z225 65)⟩,⟨(R u24 Z989 24),(R Z4874 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1942,Z5415,Z1942,Z1942⟩,⟨(R Z2880 u54 54),Z6428,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4056 u84 84),Z7452,(R u65 Z440 65)⟩,⟨Z1285,(R Z5021 u102 102),Z1285,Z1285⟩,⟨(R u108 Z2217 108),(R Z5678 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),Z6692,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z618,Z4452,(R Z7734 u104 104),Z618⟩,⟨Z1399,(R Z5159 u102 102),Z1399,Z1399⟩,⟨(R (R Z2400 u102 102) u106 106),Z5854,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3269 63),Z6897,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7107 u94 94),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4764,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5307 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2673 u36 36),Z6168,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z269,Z3854,Z7249,Z269⟩,⟨(R u24 Z1079 24),Z4901,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2028 u104 104),(R Z5539 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6504 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z488,Z4144,Z7631,Z488⟩,⟨Z1301,Z5051,Z1301,Z1301⟩,⟨Z2300,(R Z5726 u96 96),Z2300,Z2300⟩,⟨Z3149,Z6742,Z3149,Z3149⟩⟩,⟨⟨Z685,(R Z4524 u96 96),Z7767,Z685⟩,⟨Z1420,Z5189,Z1420,Z1420⟩,⟨(R u108 Z2492 108),Z5963,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3320,(R Z6925 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,Z7133,(R u1 Z104 1)⟩,⟨(R Z911 u84 84),(R Z4783 u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5346,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2738 113),Z6211,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3879,Z7287,(R Z298 u102 102)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z4931 u84 84),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R Z2056 u36 36),Z5574,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3006,Z6559,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4212 u84 84) u96 96),(R Z7667 u104 104),(R u15 Z530 15)⟩,⟨Z1330,Z5075,Z1330,Z1330⟩,⟨Z2344,(R Z5752 u96 96),Z2344,Z2344⟩,⟨(R u118 Z3208 118),Z6776,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z715,(R Z4616 u102 102),Z7807,Z715⟩,⟨Z1490,(R Z5223 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2532 113),Z6031,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R Z6982 u94 94),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z7015,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),Z4710,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1512,(R Z5254 u84 84),Z1512,Z1512⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6088,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u100 Z176 100),Z3735,Z7178,(R u100 Z176 100)⟩,⟨(R u24 Z977 24),Z4847,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1920 u102 102),(R Z5387 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2837 127),Z6311,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z390,Z4030,(R Z7382 u104 104),Z390⟩,⟨Z1260,Z4977,Z1260,Z1260⟩,⟨(R u42 Z2146 42),Z5643,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3063 127),Z6628,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4308,(R Z7709 u94 94),(R u108 Z595 108)⟩,⟨Z1382,(R Z5129 u102 102),Z1382,Z1382⟩,⟨(R u42 Z2365 42),(R Z5816 u102 102),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3253 127),(R Z6868 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z7050,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4748,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5283 u84 84) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6135,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R Z7231 u104 104),(R u65 Z233 65)⟩,⟨Z1048,Z4880,Z1048,Z1048⟩,⟨Z1977,Z5518,Z1977,Z1977⟩,⟨Z2912,(R Z6452 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z449 65),(R Z4086 u102 102),(R Z7473 u104 104),(R u65 Z449 65)⟩,⟨Z1289,(R Z5027 u102 102),Z1289,Z1289⟩,⟨(R u108 Z2224 108),Z5694,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3111 108),Z6708,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4468,Z7742,(R u79 Z645 79)⟩,⟨Z1403,(R Z5163 u102 102),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5858,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),Z6905,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R Z7111 u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4768 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5311 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2684,(R Z6189 u94 94),Z2684,Z2684⟩⟩,⟨⟨Z273,Z3861,Z7254,Z273⟩,⟨(R u24 Z1090 24),Z4908,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2034,(R Z5553 u102 102),Z2034,Z2034⟩,⟨(R u42 Z2968 42),(R Z6520 u94 94),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z499,Z4168,(R Z7637 u94 94),Z499⟩,⟨Z1305,(R Z5060 u84 84),Z1305,Z1305⟩,⟨Z2319,(R Z5738 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z6749,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R Z4538 u96 96),(R Z7776 u104 104),Z691⟩,⟨Z1436,(R Z5195 u84 84),Z1436,Z1436⟩,⟨(R u49 Z2514 49),Z5991,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3333,Z6936,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z7145 u104 104),(R u65 Z118 65)⟩,⟨Z915,Z4791,Z915,Z915⟩,⟨Z1871,(R Z5352 u96 96),Z1871,Z1871⟩,⟨(R u118 Z2781 118),Z6223,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,Z7333,(R u79 Z328 79)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z4936 u84 84),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2095,Z5582,Z2095,Z2095⟩,⟨(R Z3014 u106 106),Z6571,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4232 u84 84),Z7674,(R u79 Z544 79)⟩,⟨(R Z1337 u94 94),Z5080,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2349 42),(R Z5793 u102 102),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3215,(R Z6822 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R Z721 u94 94),Z4634,(R Z7822 u104 104),(R Z721 u94 94)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5231 u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2536 113),Z6040,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R Z6986 u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R Z7021 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4724,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1516,(R (R Z5260 u84 84) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2576 113),Z6100,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3756,Z7185,(R Z188 u84 84)⟩,⟨(R u24 Z981 24),(R Z4856 u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1926,Z5393,Z1926,Z1926⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6336,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4037,(R Z7427 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1267,Z4989,Z1267,Z1267⟩,⟨(R u42 Z2156 42),(R Z5655 u96 96),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3092 u44 44),Z6659,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4392,(R (R Z7715 u94 94) u104 104),(R u108 Z604 108)⟩,⟨(R Z1390 u95 95),Z5137,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2377,Z5827,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z6880,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7062,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4754,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5289 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z6144 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z244,Z3799,(R Z7238 u94 94),Z244⟩,⟨Z1057,Z4890,Z1057,Z1057⟩,⟨Z1989,Z5528,Z1989,Z1989⟩,⟨(R u49 Z2932 49),(R Z6468 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,Z4100,Z7577,Z459⟩,⟨Z1293,Z5033,Z1293,Z1293⟩,⟨(R u108 Z2275 108),Z5707,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3115,Z6719,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R Z7750 u104 104),(R u79 Z656 79)⟩,⟨Z1407,Z5169,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5864,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z6909,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,Z7117,(R u65 Z70 65)⟩,⟨Z885,(R (R Z4773 u84 84) u96 96),Z885,Z885⟩,⟨Z1817,(R Z5331 u102 102),Z1817,Z1817⟩,⟨(R Z2695 u84 84),Z6196,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z284,Z3866,Z7269,Z284⟩,⟨(R u118 Z1109 118),Z4918,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2044,(R Z5557 u102 102),Z2044,Z2044⟩,⟨(R u42 Z2981 42),Z6536,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R Z508 u106 106),Z4184,Z7644,(R Z508 u106 106)⟩,⟨Z1316,(R Z5065 u84 84),Z1316,Z1316⟩,⟨Z2329,(R Z5742 u96 96),Z2329,Z2329⟩,⟨(R u127 Z3165 127),(R Z6757 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R Z4548 u96 96),Z7783,Z696⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5200 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2524 49),Z6000,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,Z6972,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3691,(R Z7152 u104 104),(R u65 Z129 65)⟩,⟨Z941,Z4814,Z941,Z941⟩,⟨Z1880,Z5362,Z1880,Z1880⟩,⟨(R u118 Z2792 118),Z6244,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3980,(R (R Z7346 u94 94) u104 104),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 Z1196 24),(R Z4941 u96 96),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2125,Z5586,Z2125,Z2125⟩,⟨Z3018,Z6588,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R Z4244 u84 84),Z7686,(R u79 Z555 79)⟩,⟨Z1343,Z5087,Z1343,Z1343⟩,⟨(R u42 Z2353 42),(R Z5803 u102 102),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3234 63),Z6828,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4644,Z7837,(R u15 Z727 15)⟩,⟨(R Z1499 u95 95),(R Z5235 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2540 113),(R Z6059 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z6992,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z7040,(R u65 Z24 65)⟩,⟨Z758,(R Z4734 u84 84),Z758,Z758⟩,⟨Z1520,(R (R Z5265 u84 84) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2598 49),Z6112,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,Z7194,(R u1 Z200 1)⟩,⟨Z985,(R Z4870 u102 102),Z985,Z985⟩,⟨Z1933,Z5405,Z1933,Z1933⟩,⟨Z2859,(R Z6408 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z4044,(R (R Z7437 u94 94) u104 104),(R u1 Z415 1)⟩,⟨Z1274,(R Z5008 u96 96),Z1274,Z1274⟩,⟨Z2209,(R Z5661 u96 96),Z2209,Z2209⟩,⟨(R u108 Z3100 108),Z6669,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4428 u96 96),(R Z7722 u94 94),(R u108 Z609 108)⟩,⟨Z1395,(R Z5145 u96 96),Z1395,Z1395⟩,⟨(R (R Z2395 u102 102) u106 106),Z5834,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),(R Z6890 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7096 u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R Z4759 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1735 u36 36),(R Z5300 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2668 u36 36),Z6156,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z262,Z3829,(R Z7242 u94 94),Z262⟩,⟨Z1074,Z4895,Z1074,Z1074⟩,⟨Z2015,(R (R Z5533 u96 96) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z6495 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u42 Z472 42),Z4120,(R Z7590 u104 104),(R u42 Z472 42)⟩,⟨Z1297,Z5045,Z1297,Z1297⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5721 u96 96) u102 102),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3124,Z6728,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4508,Z7756,(R u79 Z660 79)⟩,⟨Z1411,Z5181,Z1411,Z1411⟩,⟨(R Z2476 u44 44),Z5955,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R Z3316 u96 96),Z6916,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3663,(R Z7127 u94 94),(R u1 Z89 1)⟩,⟨Z889,(R Z4779 u84 84),Z889,Z889⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5337,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6204,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z294,Z3874,(R Z7275 u104 104),Z294⟩,⟨(R u87 Z1167 87),(R Z4924 u84 84),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R Z2051 u36 36),Z5563,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2995,Z6547,Z2995,Z2995⟩⟩,⟨⟨Z512,(R Z4200 u84 84),Z7649,Z512⟩,⟨Z1323,(R Z5070 u84 84),Z1323,Z1323⟩,⟨Z2339,(R Z5748 u96 96),Z2339,Z2339⟩,⟨(R Z3198 u54 54),Z6767,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z706,(R Z4604 u102 102),(R Z7799 u104 104),Z706⟩,⟨Z1464,(R Z5205 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6016,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3703,Z7159,Z158⟩,⟨Z963,Z4822,Z963,Z963⟩,⟨Z1892,(R Z5369 u96 96),Z1892,Z1892⟩,⟨(R u118 Z2801 118),Z6260,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4002,Z7356,(R u87 (R u79 Z346 79) 87)⟩,⟨(R u24 Z1200 24),Z4949,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2133 u106 106),(R Z5605 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6604 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,Z4268,(R Z7691 u94 94),Z565⟩,⟨Z1364,Z5111,Z1364,Z1364⟩,⟨Z2357,(R Z5807 u102 102),Z2357,Z2357⟩,⟨(R u63 Z3239 63),(R Z6836 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1504,(R Z5243 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2545 49),Z6067,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,Z6997,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7009 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4700,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1509,(R (R Z5249 u84 84) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2569 113),Z6079,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3719,Z7171,(R Z166 u36 36)⟩,⟨Z974,(R Z4829 u102 102),Z974,Z974⟩,⟨Z1912,(R Z5384 u102 102),Z1912,Z1912⟩,⟨Z2806,Z6292,Z2806,Z2806⟩⟩,⟨⟨(R u24 Z372 24),Z4018,Z7374,(R u24 Z372 24)⟩,⟨Z1235,(R Z4970 u102 102),Z1235,Z1235⟩,⟨(R u42 Z2143 42),Z5638,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3057 127),Z6619,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4298,(R Z7702 u94 94),(R Z590 u44 44)⟩,⟨Z1375,(R Z5118 u102 102),Z1375,Z1375⟩,⟨Z2362,(R Z5813 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3249 127),(R Z6863 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R Z7046 u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R Z4740 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1629,(R (R Z5280 u84 84) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2624 113),(R Z6128 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,Z7226,(R u65 Z226 65)⟩,⟨Z990,Z4877,Z990,Z990⟩,⟨(R Z1945 u54 54),Z5417,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 Z2886 118),Z6436,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4072,Z7457,(R u65 Z441 65)⟩,⟨Z1286,(R Z5023 u102 102),Z1286,Z1286⟩,⟨(R u108 Z2218 108),(R Z5679 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3108,Z6699,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z621 15),Z4456,Z7735,(R u15 Z621 15)⟩,⟨Z1400,(R Z5160 u102 102),Z1400,Z1400⟩,⟨Z2401,Z5855,Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z6900,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7108,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4765,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5308 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2678,Z6172,Z2678,Z2678⟩⟩,⟨⟨Z270,Z3858,(R Z7250 u104 104),Z270⟩,⟨Z1081,Z4902,Z1081,Z1081⟩,⟨Z2029,(R Z5540 u96 96),Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R Z6511 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z491,(R Z4148 u96 96),(R Z7633 u94 94),Z491⟩,⟨Z1302,Z5054,Z1302,Z1302⟩,⟨Z2312,(R Z5728 u96 96),Z2312,Z2312⟩,⟨(R u127 Z3151 127),Z6744,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,(R Z4530 u96 96),(R Z7769 u104 104),Z688⟩,⟨Z1423,Z5191,Z1423,Z1423⟩,⟨(R u108 Z2493 108),Z5964,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3321,Z6929,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7134,(R u65 Z115 65)⟩,⟨(R Z912 u84 84),Z4785,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u100 Z1860 100),Z5348,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2743 113),Z6212,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3880,Z7289,(R Z299 u102 102)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z4933 u84 84),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2083,Z5577,Z2083,Z2083⟩,⟨Z3009,Z6560,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4220 u84 84) u102 102),(R Z7669 u104 104),(R u15 Z531 15)⟩,⟨Z1334,Z5076,Z1334,Z1334⟩,⟨Z2345,(R Z5790 u102 102),Z2345,Z2345⟩,⟨Z3209,(R Z6782 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z718 u94 94),(R Z4620 u102 102),Z7814,(R Z718 u94 94)⟩,⟨Z1491,(R (R Z5224 u84 84) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2533 113),Z6032,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3433,(R Z6983 u94 94),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3531,(R Z7016 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4712,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1513,(R Z5255 u84 84),Z1513,Z1513⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6091,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u100 Z180 100),Z3737,Z7180,(R u100 Z180 100)⟩,⟨Z978,Z4848,Z978,Z978⟩,⟨(R Z1922 u102 102),(R Z5388 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2840 127),Z6312,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4032,Z7387,(R Z400 u88 88)⟩,⟨Z1262,(R Z4980 u96 96),Z1262,Z1262⟩,⟨(R u42 Z2153 42),Z5648,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3068,(R Z6632 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z600 108),(R Z4378 u96 96),(R Z7711 u94 94),(R u108 Z600 108)⟩,⟨Z1383,Z5134,Z1383,Z1383⟩,⟨(R u42 Z2366 42),Z5823,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u127 Z3254 127),Z6870,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z7052,Z35⟩,⟨(R u15 Z767 15),Z4749,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5284 u84 84) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6136,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3793,Z7234,(R u65 Z237 65)⟩,⟨(R u87 Z1051 87),Z4881,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1978,Z5519,Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6455,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4088 u102 102),(R Z7567 u94 94),(R u65 Z450 65)⟩,⟨Z1290,Z5030,Z1290,Z1290⟩,⟨Z2241,Z5702,Z2241,Z2241⟩,⟨Z3112,Z6713,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z646 79),(R Z4472 u96 96),Z7744,(R u79 Z646 79)⟩,⟨Z1404,(R Z5164 u102 102),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5859,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6906 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z7112,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4770 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1798 100),(R Z5312 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2685 100),(R Z6191 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z275,Z3863,Z7256,Z275⟩,⟨Z1093,Z4909,Z1093,Z1093⟩,⟨Z2038,(R Z5554 u102 102),Z2038,Z2038⟩,⟨(R u42 Z2977 42),(R Z6531 u94 94),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z502,Z4172,(R Z7639 u94 94),Z502⟩,⟨Z1306,(R Z5061 u84 84),Z1306,Z1306⟩,⟨Z2326,(R Z5739 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6752,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,(R Z4540 u96 96),(R Z7778 u104 104),Z693⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5196 u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u49 Z2515 49),Z5992,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3341,(R Z6939 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,Z7146,(R u65 Z126 65)⟩,⟨Z917,Z4795,Z917,Z917⟩,⟨Z1873,(R Z5354 u102 102),Z1873,Z1873⟩,⟨(R u118 Z2783 118),Z6231,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3938 u102 102),(R Z7336 u104 104),(R u79 Z331 79)⟩,⟨(R u24 Z1193 24),Z4938,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2109,Z5583,Z2109,Z2109⟩,⟨(R Z3015 u106 106),Z6572,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4236 u84 84),Z7677,(R u79 Z545 79)⟩,⟨(R Z1339 u94 94),Z5084,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2350,(R Z5794 u102 102),Z2350,Z2350⟩,⟨(R u118 Z3217 118),Z6823,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z722 u94 94),Z4636,(R Z7827 u104 104),(R Z722 u94 94)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5232 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),Z6043,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R Z6988 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,Z7023,(R u65 Z21 65)⟩,⟨(R u79 Z753 79),Z4728,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1517,(R (R Z5262 u84 84) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2577 113),Z6103,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z194,Z3758,(R Z7191 u94 94),Z194⟩,⟨(R u24 Z982 24),(R Z4857 u96 96),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1928,Z5394,Z1928,Z1928⟩,⟨(R u127 Z2849 127),Z6339,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4038,(R Z7434 u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨Z1268,(R Z4991 u96 96),Z1268,Z1268⟩,⟨(R (R u42 Z2157 42) u44 44),(R Z5657 u96 96),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R Z3094 u44 44),Z6660,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z605,Z4404,(R (R Z7717 u94 94) u104 104),Z605⟩,⟨(R Z1392 u95 95),(R (R Z5139 u96 96) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2378,Z5828,Z2378,Z2378⟩,⟨(R u127 Z3260 127),Z6884,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7067,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z4755,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5291 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6147,Z2652,Z2652⟩⟩,⟨⟨Z247,Z3800,(R Z7239 u94 94),Z247⟩,⟨Z1058,Z4891,Z1058,Z1058⟩,⟨Z1990,Z5529,Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z6472,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u42 Z463 42),Z4104,(R (R Z7581 u94 94) u104 104),(R u42 Z463 42)⟩,⟨Z1294,Z5042,Z1294,Z1294⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z5717 u96 96) u102 102),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3116 108),(R Z6720 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4496,(R Z7751 u104 104),(R u79 Z657 79)⟩,⟨Z1408,Z5178,Z1408,Z1408⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5865,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6910 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R Z7118 u94 94),(R u65 Z71 65)⟩,⟨Z886,(R (R Z4775 u84 84) u102 102),Z886,Z886⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5334,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2700,Z6199,Z2700,Z2700⟩⟩,⟨⟨Z285,Z3868,Z7271,Z285⟩,⟨(R u118 Z1112 118),Z4919,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2045,(R Z5558 u102 102),Z2045,Z2045⟩,⟨(R u42 Z2984 42),Z6539,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R Z509 u106 106),Z4188,(R Z7645 u104 104),(R Z509 u106 106)⟩,⟨Z1317,(R Z5067 u84 84),Z1317,Z1317⟩,⟨Z2330,(R Z5743 u96 96),Z2330,Z2330⟩,⟨(R u127 Z3166 127),Z6760,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R Z4552 u96 96),Z7786,Z697⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5202 u84 84),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2525 113),Z6007,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,Z6973,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R Z7154 u104 104),(R u65 Z130 65)⟩,⟨(R u87 Z960 87),(R Z4815 u96 96),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1885,(R (R Z5364 u96 96) u102 102),Z1885,Z1885⟩,⟨(R u118 Z2794 118),Z6248,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3984 u84 84),(R Z7350 u94 94),(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),(R Z4943 u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2128,(R Z5589 u102 102),Z2128,Z2128⟩,⟨(R u63 Z3024 63),Z6591,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4248 u84 84),(R Z7688 u94 94),(R u79 Z556 79)⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨(R u42 Z2354 42),(R Z5804 u102 102),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3235 63),(R Z6829 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4648,Z7839,(R u15 Z728 15)⟩,⟨Z1501,(R (R Z5236 u84 84) u96 96),Z1501,Z1501⟩,⟨Z2541,(R Z6060 u94 94),Z2541,Z2541⟩,⟨Z3465,Z6993,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7041,(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z4735,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5266 u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6120,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,(R Z7195 u104 104),(R u1 Z201 1)⟩,⟨Z986,(R Z4871 u102 102),Z986,Z986⟩,⟨Z1935,Z5412,Z1935,Z1935⟩,⟨(R u24 Z2866 24),Z6411,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z426 1),Z4046,(R Z7441 u94 94),(R u1 Z426 1)⟩,⟨Z1277,(R Z5009 u96 96),Z1277,Z1277⟩,⟨(R Z2211 u44 44),(R Z5662 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3101,Z6671,Z3101,Z3101⟩⟩,⟨⟨(R u108 Z610 108),(R Z4436 u102 102),(R Z7727 u94 94),(R u108 Z610 108)⟩,⟨Z1396,(R Z5146 u96 96),Z1396,Z1396⟩,⟨(R (R Z2396 u102 102) u106 106),Z5835,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),Z6891,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7100 u104 104),(R u1 Z43 1)⟩,⟨(R Z810 u96 96),Z4760,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5301 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2670 u36 36),Z6159,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z263,Z3830,(R Z7244 u94 94),Z263⟩,⟨Z1076,Z4897,Z1076,Z1076⟩,⟨Z2016,(R Z5534 u96 96),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6496 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4124 u84 84),(R Z7614 u104 104),(R u42 Z475 42)⟩,⟨Z1298,Z5046,Z1298,Z1298⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5722 u96 96) u102 102),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3127 63),Z6731,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4512,Z7758,Z669⟩,⟨Z1412,Z5183,Z1412,Z1412⟩,⟨(R Z2477 u44 44),Z5956,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3317,Z6920,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3665,Z7129,(R u1 Z90 1)⟩,⟨Z907,(R Z4780 u84 84),Z907,Z907⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5338,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6205 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z7277 u104 104),(R Z295 u102 102)⟩,⟨(R u87 Z1168 87),(R (R Z4926 u84 84) u96 96),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R Z2052 u36 36),Z5564,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2998,Z6548,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z518 15),(R Z4204 u84 84),Z7651,(R u15 Z518 15)⟩,⟨Z1324,(R Z5071 u84 84),Z1324,Z1324⟩,⟨Z2341,(R Z5749 u96 96),Z2341,Z2341⟩,⟨Z3200,(R Z6768 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z708,(R Z4606 u102 102),(R Z7800 u104 104),Z708⟩,⟨Z1465,(R Z5206 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6019,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z6978,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z162,Z3710,Z7160,Z162⟩,⟨(R Z967 u84 84),Z4823,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5370 u96 96),Z1893,Z1893⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6264,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z353,(R Z4006 u96 96),Z7359,Z353⟩,⟨(R u24 Z1201 24),Z4950,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2134 u106 106),(R Z5606 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),Z6607,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z579,(R Z4272 u96 96),(R Z7693 u94 94),Z579⟩,⟨Z1366,Z5112,Z1366,Z1366⟩,⟨Z2358,(R Z5808 u102 102),Z2358,Z2358⟩,⟨(R u63 Z3241 63),Z6842,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4684,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1505,(R Z5244 u84 84),Z1505,Z1505⟩,⟨(R u49 Z2549 49),Z6068,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3491,Z7000,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z7010,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4704,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1510,(R Z5250 u84 84),Z1510,Z1510⟩,⟨(R u113 Z2570 113),Z6080,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3722,Z7176,(R Z167 u36 36)⟩,⟨(R u24 Z975 24),Z4836,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1918 u102 102),(R Z5385 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6305 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z375,Z4020,(R Z7379 u104 104),Z375⟩,⟨Z1236,Z4973,Z1236,Z1236⟩,⟨(R u42 Z2144 42),Z5639,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3061 127),Z6620,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4300,(R (R Z7705 u94 94) u104 104),(R Z591 u44 44)⟩,⟨Z1376,Z5125,Z1376,Z1376⟩,⟨Z2363,(R Z5814 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3250 127),(R Z6865 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7047,(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R Z4742 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1659,(R (R Z5281 u84 84) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2632 113),Z6131,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R Z7227 u94 94),(R u65 Z227 65)⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨(R Z1948 u54 54),(R Z5510 u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2896 118),Z6447,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4076,(R Z7468 u104 104),(R u65 Z446 65)⟩,⟨Z1287,(R Z5025 u102 102),Z1287,Z1287⟩,⟨(R u108 Z2219 108),Z5683,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3109 108),Z6700,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4460,Z7740,(R u15 Z622 15)⟩,⟨Z1401,(R Z5161 u102 102),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5856,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),Z6901,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,Z7109,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4766,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5309 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2679 100),Z6184,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z271,Z3859,Z7251,Z271⟩,⟨(R u24 Z1087 24),(R Z4904 u84 84),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2032,(R Z5541 u96 96),Z2032,Z2032⟩,⟨Z2961,(R Z6512 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z496,(R Z4156 u102 102),(R Z7634 u94 94),Z496⟩,⟨Z1303,(R Z5057 u84 84),Z1303,Z1303⟩,⟨Z2317,(R Z5729 u96 96),Z2317,Z2317⟩,⟨(R u127 Z3152 127),Z6747,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,(R Z4532 u96 96),Z7770,Z689⟩,⟨Z1424,Z5192,Z1424,Z1424⟩,⟨(R Z2504 u104 104),Z5968,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3324,Z6934,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,Z7136,(R u65 Z116 65)⟩,⟨(R Z913 u84 84),(R Z4788 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5350,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2744 113),Z6219,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3881,Z7291,Z300⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z4934 u84 84),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R u42 Z2084 42),Z5578,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3012 u106 106),Z6567,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4224 u84 84),(R Z7670 u104 104),(R u79 Z539 79)⟩,⟨(R Z1335 u94 94),(R Z5077 u96 96),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2347,(R Z5791 u102 102),Z2347,Z2347⟩,⟨(R u118 Z3211 118),(R Z6818 u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z719,Z4628,(R Z7819 u104 104),Z719⟩,⟨Z1492,(R (R Z5226 u84 84) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2534 113),Z6035,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,(R Z6984 u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,(R Z7018 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4716,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1514,(R Z5257 u84 84),Z1514,Z1514⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6092,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u100 Z182 100),Z3738,(R Z7181 u104 104),(R u100 Z182 100)⟩,⟨Z979,(R (R Z4850 u96 96) u102 102),Z979,Z979⟩,⟨Z1923,(R Z5389 u102 102),Z1923,Z1923⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6316,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4034,Z7392,(R Z401 u104 104)⟩,⟨Z1264,(R Z4982 u102 102),Z1264,Z1264⟩,⟨(R u42 Z2154 42),Z5650,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3071,(R Z6640 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z601 108),(R Z4380 u96 96),(R (R Z7712 u94 94) u104 104),(R u108 Z601 108)⟩,⟨(R Z1388 u95 95),Z5135,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u42 Z2367 42),Z5824,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3255 127),Z6873,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z7058,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4751 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5286 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6139,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3794,Z7235,(R u65 Z238 65)⟩,⟨(R u87 Z1052 87),Z4882,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1980,(R Z5521 u96 96),Z1980,Z1980⟩,⟨(R u49 Z2921 49),Z6456,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4092,(R Z7571 u104 104),(R u65 Z452 65)⟩,⟨Z1291,Z5031,Z1291,Z1291⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5704,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3113 108),Z6714,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4480 u102 102),Z7747,(R u79 Z647 79)⟩,⟨Z1405,Z5166,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5862,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z6907,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z7114,(R u65 Z68 65)⟩,⟨Z864,(R Z4771 u84 84),Z864,Z864⟩,⟨(R u100 Z1799 100),Z5328,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),(R Z6192 u94 94),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z276,Z3864,(R Z7258 u104 104),Z276⟩,⟨(R Z1101 u54 54),(R Z4910 u96 96),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2039,(R Z5555 u102 102),Z2039,Z2039⟩,⟨Z2978,(R Z6532 u94 94),Z2978,Z2978⟩⟩,⟨⟨Z506,Z4176,(R Z7640 u94 94),Z506⟩,⟨Z1307,(R (R Z5062 u84 84) u96 96),Z1307,Z1307⟩,⟨Z2327,(R Z5740 u96 96),Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6753 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R Z4542 u96 96),(R Z7779 u104 104),Z694⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5197 u84 84) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2516 49),Z5996,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3351,Z6945,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,Z7148,(R u65 Z127 65)⟩,⟨(R Z939 u23 23),Z4796,(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1874,Z5359,Z1874,Z1874⟩,⟨(R u118 Z2788 118),Z6232,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3954,Z7340,(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1194 24),Z4939,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2121,Z5584,Z2121,Z2121⟩,⟨(R Z3016 u106 106),(R Z6576 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4240 u84 84),Z7682,(R u79 Z550 79)⟩,⟨(R Z1340 u94 94),Z5085,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2351,(R Z5795 u102 102),Z2351,Z2351⟩,⟨(R u118 Z3220 118),Z6825,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R Z723 u94 94),Z4638,(R Z7829 u104 104),(R Z723 u94 94)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5233 u84 84),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2538 113),Z6051,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3456,(R Z6989 u94 94),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z7026,(R u65 Z22 65)⟩,⟨(R u79 Z755 79),Z4732,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1518,(R (R Z5263 u84 84) u96 96),Z1518,Z1518⟩,⟨Z2594,Z6104,Z2594,Z2594⟩⟩,⟨⟨(R u1 Z195 1),Z3759,Z7192,(R u1 Z195 1)⟩,⟨(R u24 Z983 24),(R Z4858 u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1929,Z5396,Z1929,Z1929⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6347,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z406,Z4039,(R Z7435 u94 94),Z406⟩,⟨Z1271,(R (R Z5003 u96 96) u102 102),Z1271,Z1271⟩,⟨(R (R u42 Z2159 42) u44 44),(R Z5659 u96 96),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R Z3096 u44 44),Z6663,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4412,(R Z7719 u94 94),(R u108 Z606 108)⟩,⟨(R Z1393 u95 95),(R Z5140 u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2384,Z5832,Z2384,Z2384⟩,⟨(R u127 (R Z3263 u95 95) 127),Z6886,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R Z7071 u94 94),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),Z4756,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5298 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,Z6148,Z2658,Z2658⟩⟩,⟨⟨Z249,Z3823,(R Z7240 u94 94),Z249⟩,⟨(R u87 Z1063 87),Z4892,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2001,Z5530,Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z6480,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u42 Z469 42),Z4112,(R Z7584 u94 94),(R u42 Z469 42)⟩,⟨Z1295,Z5043,Z1295,Z1295⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z5719 u96 96) u102 102),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3117 108),Z6721,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4500,(R Z7753 u104 104),(R u79 Z658 79)⟩,⟨Z1409,Z5179,Z1409,Z1409⟩,⟨Z2454,Z5869,Z2454,Z2454⟩,⟨(R u127 Z3296 127),Z6911,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z87,Z3651,(R (R Z7121 u94 94) u104 104),Z87⟩,⟨Z887,(R Z4776 u84 84),Z887,Z887⟩,⟨(R u100 Z1847 100),Z5335,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2717 49),Z6200,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z287,Z3869,(R Z7272 u104 104),Z287⟩,⟨(R u118 Z1121 118),(R Z4921 u84 84),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2046,Z5561,Z2046,Z2046⟩,⟨Z2987,Z6540,Z2987,Z2987⟩⟩,⟨⟨(R Z510 u106 106),(R Z4190 u84 84),Z7646,(R Z510 u106 106)⟩,⟨Z1318,(R Z5068 u84 84),Z1318,Z1318⟩,⟨Z2331,(R Z5744 u96 96),Z2331,Z2331⟩,⟨Z3177,Z6761,Z3177,Z3177⟩⟩,⟨⟨Z702,(R Z4592 u102 102),Z7793,Z702⟩,⟨Z1447,(R Z5203 u84 84),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6008,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z6974,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3696,(R Z7155 u104 104),Z139⟩,⟨(R u87 Z961 87),(R Z4817 u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1886,(R Z5365 u96 96),Z1886,Z1886⟩,⟨(R u118 Z2797 118),(R Z6252 u94 94),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3986,Z7354,(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 Z1198 24),Z4944,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2130 u106 106),(R (R Z5599 u96 96) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),Z6599,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4252 u84 84),(R Z7689 u94 94),(R u79 Z557 79)⟩,⟨Z1356,(R Z5104 u96 96),Z1356,Z1356⟩,⟨(R u42 Z2355 42),(R Z5805 u102 102),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3237 63),(R (R Z6832 u94 94) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4676,Z7841,(R u15 Z730 15)⟩,⟨Z1502,(R (R Z5238 u84 84) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2543 49),Z6063,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,(R Z6994 u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R Z7042 u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4737,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5267 u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6123,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,Z7215,(R u1 Z213 1)⟩,⟨(R u24 Z987 24),(R Z4872 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1937,Z5413,Z1937,Z1937⟩,⟨(R u24 Z2877 24),Z6412,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R Z7443 u94 94),(R u65 Z434 65)⟩,⟨Z1282,(R Z5010 u96 96),Z1282,Z1282⟩,⟨(R Z2212 u44 44),(R Z5676 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),Z6672,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4440,(R Z7729 u94 94),(R u108 Z611 108)⟩,⟨Z1397,(R Z5147 u96 96),Z1397,Z1397⟩,⟨(R Z2397 u106 106),Z5836,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3267 63),(R Z6894 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7104,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4762,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R Z5303 u84 84),Z1765,Z1765⟩,⟨(R Z2671 u36 36),Z6160,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z267,Z3831,(R Z7245 u94 94),Z267⟩,⟨(R u24 Z1077 24),Z4898,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2024 u104 104),(R Z5536 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6500 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u42 Z478 42),Z4128,(R Z7615 u104 104),(R u42 Z478 42)⟩,⟨Z1299,Z5047,Z1299,Z1299⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z5723 u96 96) u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u63 Z3128 63),Z6736,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,(R (R Z4518 u96 96) u102 102),Z7763,Z671⟩,⟨Z1413,Z5186,Z1413,Z1413⟩,⟨Z2478,Z5959,Z2478,Z2478⟩,⟨Z3318,(R Z6921 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R Z7130 u104 104),(R u1 Z91 1)⟩,⟨Z908,(R Z4781 u84 84),Z908,Z908⟩,⟨(R u100 Z1854 100),Z5339,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6207 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R Z296 u102 102),Z3876,Z7279,(R Z296 u102 102)⟩,⟨(R u87 Z1171 87),(R (R Z4928 u84 84) u102 102),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R Z2053 u36 36),Z5572,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3002,Z6555,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),(R Z4208 u84 84),(R Z7660 u104 104),(R u15 Z519 15)⟩,⟨Z1328,(R Z5072 u84 84),Z1328,Z1328⟩,⟨Z2342,(R Z5750 u96 96),Z2342,Z2342⟩,⟨(R Z3201 u54 54),(R Z6772 u104 104),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z710,(R Z4608 u102 102),(R Z7802 u104 104),Z710⟩,⟨Z1470,(R Z5207 u84 84),Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6027,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z6979,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3713,Z7162,(R Z163 u36 36)⟩,⟨(R u24 Z971 24),Z4824,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1894,(R Z5371 u96 96),Z1894,Z1894⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6272,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4008 u96 96),Z7361,(R u24 Z365 24)⟩,⟨(R u24 Z1202 24),Z4951,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2135,(R Z5621 u102 102),Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6608,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4280 u102 102),(R Z7694 u94 94),(R Z587 u44 44)⟩,⟨Z1369,Z5113,Z1369,Z1369⟩,⟨(R u42 Z2359 42),(R Z5810 u102 102),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 Z3242 63),Z6844,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4688,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1506,(R Z5245 u84 84),Z1506,Z1506⟩,⟨(R u49 Z2550 49),Z6071,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3493,(R Z7002 u104 104),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7012,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),Z4708,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1511,(R Z5252 u84 84),Z1511,Z1511⟩,⟨(R u113 Z2571 113),Z6087,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3733,(R Z7177 u94 94),(R u100 Z174 100)⟩,⟨(R u24 Z976 24),(R Z4838 u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1919 u102 102),(R Z5386 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2834 127),(R Z6307 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z380,Z4028,(R Z7380 u104 104),Z380⟩,⟨Z1259,Z4976,Z1259,Z1259⟩,⟨(R u42 Z2145 42),Z5640,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3062 127),Z6627,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z593,Z4306,(R Z7708 u94 94),Z593⟩,⟨Z1381,(R Z5127 u96 96),Z1381,Z1381⟩,⟨Z2364,(R Z5815 u102 102),Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R Z6866 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7049,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4743,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5282 u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6132,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z7228,(R u65 Z232 65)⟩,⟨(R Z1046 u23 23),Z4879,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1950 u54 54),Z5515,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6448,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4080 u96 96),(R Z7470 u104 104),(R u65 Z447 65)⟩,⟨Z1288,(R Z5026 u102 102),Z1288,Z1288⟩,⟨(R u108 Z2223 108),Z5693,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3110,Z6707,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z634 15),Z4464,(R Z7741 u104 104),(R u15 Z634 15)⟩,⟨Z1402,(R Z5162 u102 102),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5857,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),Z6902,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7110,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4767,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5310 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2681 100),Z6188,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z272,Z3860,Z7253,Z272⟩,⟨(R u24 Z1088 24),Z4905,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2033,(R Z5551 u102 102),Z2033,Z2033⟩,⟨Z2965,(R Z6519 u94 94),Z2965,Z2965⟩⟩,⟨⟨Z497,Z4160,(R (R Z7636 u94 94) u104 104),Z497⟩,⟨Z1304,(R Z5059 u84 84),Z1304,Z1304⟩,⟨Z2318,(R Z5731 u96 96),Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z6748,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,(R Z4536 u96 96),Z7773,Z690⟩,⟨Z1430,(R Z5194 u84 84),Z1430,Z1430⟩,⟨(R u49 Z2509 49),Z5984,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3325,(R Z6935 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7139,(R u65 Z117 65)⟩,⟨(R Z914 u84 84),(R Z4790 u102 102),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5351,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2745 113),Z6220,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R Z7332 u94 94),(R u15 Z309 15)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z4935 u84 84),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R u42 Z2086 42),Z5581,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3013,Z6568,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z543 79),(R Z4230 u84 84),(R Z7672 u104 104),(R u79 Z543 79)⟩,⟨(R Z1336 u94 94),(R Z5079 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2348,(R Z5792 u102 102),Z2348,Z2348⟩,⟨(R u118 Z3214 118),Z6819,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R Z720 u94 94),Z4632,(R Z7820 u104 104),(R Z720 u94 94)⟩,⟨Z1493,(R Z5229 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2535 113),Z6036,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3437,(R (R Z6985 u94 94) u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R Z7019 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4720,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1515,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2575 113),Z6099,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3739,Z7184,(R u100 Z185 100)⟩,⟨Z980,(R Z4853 u96 96),Z980,Z980⟩,⟨Z1925,Z5392,Z1925,Z1925⟩,⟨(R u127 Z2846 127),Z6320,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4036,(R Z7423 u94 94),(R (R Z402 u88 88) u104 104)⟩,⟨Z1265,Z4988,Z1265,Z1265⟩,⟨(R u42 Z2155 42),(R (R Z5654 u96 96) u102 102),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3086,(R Z6652 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z602,(R Z4388 u102 102),(R (R Z7714 u94 94) u104 104),Z602⟩,⟨(R Z1389 u95 95),Z5136,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2368,Z5826,Z2368,Z2368⟩,⟨(R u127 Z3257 127),Z6878,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z7061 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z4752,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5288 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6140,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z239 65),Z3795,Z7237,(R u65 Z239 65)⟩,⟨(R u87 Z1053 87),Z4889,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1983,(R Z5523 u102 102),Z1983,Z1983⟩,⟨(R u49 Z2929 49),Z6460,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z455,Z4098,Z7574,Z455⟩,⟨Z1292,Z5032,Z1292,Z1292⟩,⟨(R u108 Z2274 108),Z5706,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3114 108),Z6715,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4484,(R Z7748 u104 104),(R u79 Z648 79)⟩,⟨Z1406,Z5168,Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5863,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z6908,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,Z7115,(R u65 Z69 65)⟩,⟨Z875,(R Z4772 u84 84),Z875,Z875⟩,⟨(R u100 Z1800 100),(R Z5329 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2690 100),Z6195,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z281,Z3865,(R Z7265 u104 104),Z281⟩,⟨Z1108,Z4917,Z1108,Z1108⟩,⟨Z2040,(R Z5556 u102 102),Z2040,Z2040⟩,⟨(R u42 Z2979 42),Z6535,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R Z507 u106 106),Z4180,(R Z7642 u94 94),(R Z507 u106 106)⟩,⟨Z1308,(R (R Z5064 u84 84) u102 102),Z1308,Z1308⟩,⟨Z2328,(R Z5741 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z6754,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R Z4544 u96 96),(R Z7781 u104 104),Z695⟩,⟨(R Z1443 u96 96),(R (R Z5199 u84 84) u102 102),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2517 49),Z5999,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3352,(R Z6971 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3690,Z7151,(R u65 Z128 65)⟩,⟨(R Z940 u23 23),Z4797,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1879,Z5360,Z1879,Z1879⟩,⟨(R u118 Z2790 118),Z6236,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3978,(R Z7343 u94 94),(R u79 Z335 79)⟩,⟨(R u24 Z1195 24),Z4940,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2122,Z5585,Z2122,Z2122⟩,⟨(R Z3017 u106 106),Z6580,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4242 u84 84),Z7684,(R u79 Z551 79)⟩,⟨Z1341,Z5086,Z1341,Z1341⟩,⟨Z2352,(R Z5802 u102 102),Z2352,Z2352⟩,⟨(R Z3226 u94 94),Z6826,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4640,(R Z7831 u104 104),(R u15 Z726 15)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5234 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2539 113),Z6056,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3458,(R Z6991 u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,Z7033,(R u65 Z23 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4733,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1519,(R (R Z5264 u84 84) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2597 49),Z6108,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3760,Z7193,(R u1 Z199 1)⟩,⟨Z984,(R Z4868 u102 102),Z984,Z984⟩,⟨Z1931,Z5404,Z1931,Z1931⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6404,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4040,(R Z7436 u94 94),(R u1 Z414 1)⟩,⟨Z1273,(R Z5004 u96 96),Z1273,Z1273⟩,⟨Z2189,(R Z5660 u96 96),Z2189,Z2189⟩,⟨Z3099,Z6664,Z3099,Z3099⟩⟩,⟨⟨(R u108 Z607 108),Z4424,(R Z7720 u94 94),(R u108 Z607 108)⟩,⟨Z1394,(R Z5144 u96 96),Z1394,Z1394⟩,⟨Z2390,Z5833,Z2390,Z2390⟩,⟨Z3264,Z6889,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7095,(R u1 Z41 1)⟩,⟨(R u79 Z791 79),(R Z4757 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1712,(R Z5299 u84 84),Z1712,Z1712⟩,⟨Z2665,Z6155,Z2665,Z2665⟩⟩,⟨⟨Z261,Z3828,(R (R Z7241 u94 94) u104 104),Z261⟩,⟨(R u87 Z1064 87),Z4894,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2002,Z5531,Z2002,Z2002⟩,⟨(R u113 Z2946 113),Z6492,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z471,Z4116,(R Z7587 u94 94),Z471⟩,⟨Z1296,Z5044,Z1296,Z1296⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z5720 u96 96) u102 102),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3119,Z6727,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),Z4504,Z7755,(R u79 Z659 79)⟩,⟨Z1410,Z5180,Z1410,Z1410⟩,⟨(R Z2475 u44 44),Z5870,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3298 127),Z6914,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z7124 u94 94),Z88⟩,⟨Z888,(R Z4778 u84 84),Z888,Z888⟩,⟨(R u100 Z1848 100),Z5336,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2719 49),Z6203,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z290,Z3873,(R Z7274 u104 104),Z290⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4923 u84 84),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2050,Z5562,Z2050,Z2050⟩,⟨Z2992,(R Z6544 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R Z511 u106 106),(R Z4192 u84 84),Z7648,(R Z511 u106 106)⟩,⟨Z1322,(R Z5069 u84 84),Z1322,Z1322⟩,⟨Z2338,(R Z5747 u96 96),Z2338,Z2338⟩,⟨Z3196,Z6763,Z3196,Z3196⟩⟩,⟨⟨Z704,(R Z4600 u102 102),(R Z7797 u104 104),Z704⟩,⟨Z1452,(R Z5204 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6015,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,(R Z6975 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3697,(R Z7157 u104 104),Z141⟩,⟨(R u87 Z962 87),Z4818,(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z1887,(R Z5367 u96 96),Z1887,Z1887⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6256,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3998,(R Z7355 u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),Z4948,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2131 u106 106),(R Z5604 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),Z6600,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,Z4264,(R (R Z7690 u94 94) u104 104),Z562⟩,⟨Z1363,(R Z5106 u102 102),Z1363,Z1363⟩,⟨Z2356,(R Z5806 u102 102),Z2356,Z2356⟩,⟨(R u63 Z3238 63),(R Z6835 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4678,Z7850,(R u15 Z731 15)⟩,⟨Z1503,(R Z5241 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2544 49),Z6064,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,Z6995,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7043,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4738,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5277 u84 84) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6124,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R Z7216 u94 94),(R u65 Z221 65)⟩,⟨(R u24 Z988 24),(R Z4873 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1939,Z5414,Z1939,Z1939⟩,⟨(R u24 Z2878 24),Z6416,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z437 65),Z4052,(R Z7446 u104 104),(R u65 Z437 65)⟩,⟨Z1283,(R Z5011 u96 96),Z1283,Z1283⟩,⟨(R Z2214 u44 44),(R Z5677 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,Z6691,Z3106,Z3106⟩⟩,⟨⟨Z612,Z4448,(R Z7731 u94 94),Z612⟩,⟨Z1398,(R Z5157 u102 102),Z1398,Z1398⟩,⟨(R (R Z2399 u102 102) u106 106),Z5853,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),Z6895,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7106,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4763,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),(R Z5304 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2672 u36 36),Z6167,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z268,Z3847,(R Z7247 u94 94),Z268⟩,⟨(R u24 Z1078 24),Z4900,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2027 u104 104),(R Z5538 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6503 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z486,Z4140,(R Z7617 u104 104),Z486⟩,⟨Z1300,Z5048,Z1300,Z1300⟩,⟨Z2295,(R (R Z5724 u96 96) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6738,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z680,(R (R Z4520 u96 96) u102 102),Z7765,Z680⟩,⟨Z1414,Z5187,Z1414,Z1414⟩,⟨(R Z2479 u44 44),Z5960,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3319,Z6922,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,Z7131,(R u1 Z92 1)⟩,⟨Z910,(R Z4782 u84 84),Z910,Z910⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5341 u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6208 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R Z297 u102 102),Z3878,Z7282,(R Z297 u102 102)⟩,⟨(R u87 Z1174 87),(R Z4929 u84 84),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R Z2055 u36 36),Z5573,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3004,Z6556,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4210 u84 84) u96 96),Z7663,(R u15 Z525 15)⟩,⟨Z1329,Z5074,Z1329,Z1329⟩,⟨Z2343,(R Z5751 u96 96),Z2343,Z2343⟩,⟨(R Z3203 u54 54),Z6775,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z712,(R Z4612 u102 102),Z7804,Z712⟩,⟨Z1471,(R Z5222 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6028,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z6981,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3716,Z7167,(R Z164 u36 36)⟩,⟨Z972,Z4825,Z972,Z972⟩,⟨Z1897,(R Z5372 u96 96),Z1897,Z1897⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6280,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z366,(R Z4014 u102 102),(R Z7363 u104 104),Z366⟩,⟨(R u24 (R Z1205 u23 23) 24),Z4966,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u42 Z2141 42),(R Z5623 u102 102),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3051 127),Z6615,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4284,(R Z7696 u94 94),(R Z588 u44 44)⟩,⟨Z1370,Z5114,Z1370,Z1370⟩,⟨(R u42 Z2360 42),(R Z5811 u102 102),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3247 63),Z6847,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4692,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1507,(R Z5246 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2551 49),Z6072,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,Z7006,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37379 ok37379)
