import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s28072 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 188431) (lf 116559507521576) (lf 188431) (lf 188431)) (lf 13893197963) (lf 16577880243)) (node (node (lf 10268844169) (lf 981877088682983464) (lf 10268844169) (lf 10268844169)) (node (lf 128104447402121) (lf 138550948364346) (lf 128104447402121) (lf 128104447402121)) (lf 14430134423) (lf 8389615707)) (node (node (lf 2214731785) (lf 6715299469142098378768) (lf 2214731785) (lf 2214731785)) (node (lf 133602945163411) (lf 81373255860236) (lf 133602945163411) (lf 133602945163411)) (lf 1925315) (lf 17248952513)) (node (node (lf 13745439023113) (lf 131951596797976) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 8707691958588081111082) (lf 1531963) (lf 1531963)) (lf 16040943787) (lf 3391803))) (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (node (lf 10805813401) (lf 7896071249239915102252) (lf 10805813401) (lf 10805813401)) (lf 61028197556295) (lf 16980549875)) (node (node (lf 13624369291) (lf 1116987276527599660) (lf 13624369291) (lf 13624369291)) (node (lf 129204361732267) (lf 138552290541646) (lf 129204361732267) (lf 129204361732267)) (lf 12765696388745191374922) (lf 70926889558125)) (node (node (lf 5570453523) (lf 95667175669776) (lf 5570453523) (lf 5570453523)) (node (lf 31339772698647) (lf 129751768203276) (lf 31339772698647) (lf 31339772698647)) (lf 7449944167) (lf 3293453)) (node (node (lf 10805780617) (lf 9150404801462079504412) (lf 10805780617) (lf 10805780617)) (node (lf 12953542829) (lf 1802332) (lf 12953542829) (lf 12953542829)) (lf 15906726061) (lf 3293515))) (node (node (node (lf 1543577607) (lf 1134996725959720976) (lf 1543577607) (lf 1543577607)) (node (lf 160535408902148) (lf 102266258800686) (lf 160535408902148) (lf 160535408902148)) (lf 102158438020455122562727954) (lf 16712130803)) (node (node (lf 86321394720901) (lf 963872585778118714) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611234445) (lf 138554572243056) (lf 11611234445) (lf 11611234445)) (lf 1126020867820175514) (lf 17249050861)) (node (node (lf 10182981044251920580612) (lf 7084252369413516525592) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107986675685179542) (lf 115458653700116) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 66528037642341) (lf 3408159)) (node (node (lf 12550627467) (lf 7084324435803647606824) (lf 12550627467) (lf 12550627467)) (node (lf 175930450911264) (lf 129754720993336) (lf 175930450911264) (lf 175930450911264)) (lf 16175194343) (lf 3490139))) (node (node (node (lf 13745036271621) (lf 864780749122306076) (lf 13745036271621) (lf 13745036271621)) (node (lf 6715398561535624495238) (lf 9150539923744552026166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 64327135158293) (lf 13872528070710125199416)) (node (node (lf 5301723143) (lf 14228414548) (lf 5301723143) (lf 5301723143)) (node (lf 130853629116558) (lf 1114120) (lf 130853629116558) (lf 130853629116558)) (lf 843877) (lf 2056439)) (node (node (lf 1677910035) (lf 9150359763266782461976) (lf 1677910035) (lf 1677910035)) (node (lf 16711622839) (lf 97867675353126) (lf 16711622839) (lf 16711622839)) (lf 15638241449) (lf 3457325)) (node (node (lf 88521223348365) (lf 100066832859176) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165191) (lf 9002956974950468698186) (lf 13893165191) (lf 13893165191)) (lf 141303419347177) (lf 3178869)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 1319055) (lf 117659019165736) (lf 1319055) (lf 1319055)) (lf 15906611403) (lf 9224480056519836713138)) (node (node (lf 1138699) (lf 1116985077504344104) (lf 1138699) (lf 1138699)) (node (lf 127554691580040) (lf 8855392024062220468288) (lf 127554691580040) (lf 127554691580040)) (lf 1108003719927611542) (lf 16980599027)) (node (node (lf 720655664502898824) (lf 6198808649475800924176) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443187379) (lf 93467883945996) (lf 16443187379) (lf 16443187379)) (lf 8929278100447367282850) (lf 3219847)) (node (node (lf 10330428900450345598996) (lf 6346436651858344083484) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1414197357163397146) (lf 115460666966066) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 9224444023324234301610) (lf 3408193))) (node (node (node (lf 872488965) (lf 756694357259911184) (lf 872488965) (lf 872488965)) (node (lf 12953329817) (lf 9150449846254446313516) (lf 12953329817) (lf 12953329817)) (lf 130855776895174) (lf 16712114405)) (node (node (lf 15944059559947) (lf 11678277678) (lf 15944059559947) (lf 15944059559947)) (node (lf 129205167022219) (lf 131955623329876) (lf 129205167022219) (lf 129205167022219)) (lf 121510733439179) (lf 14020102025499227553884)) (node (node (lf 14161191059) (lf 102264245534736) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968695318) (lf 108861046964236) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 6912794663) (lf 3178773)) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 2072763) (lf 115462009143366) (lf 2072763) (lf 2072763)) (lf 16175177901) (lf 3211601))) (node (node (node (lf 9597689991) (lf 774708756306296856) (lf 9597689991) (lf 9597689991)) (node (lf 30239724199943) (lf 117659421818926) (lf 30239724199943) (lf 30239724199943)) (lf 133605361377491) (lf 16577880279)) (node (node (lf 95118293049477) (lf 1135009371618508858) (lf 95118293049477) (lf 95118293049477)) (node (lf 129753983303820) (lf 76974940848136) (lf 129753983303820) (lf 129753983303820)) (lf 51133398294557) (lf 16980484317)) (node (node (lf 10537312403) (lf 6715371531134182948888) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558553) (lf 93469628776486) (lf 35737953558553) (lf 35737953558553)) (lf 13282196222757368004648) (lf 3227941)) (node (node (lf 1286173) (lf 8043555127638289121320) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 129755660517446) (lf 1597507) (lf 1597507)) (lf 16040943791) (lf 3260771))) (node (node (node (lf 9740061028098481635332) (lf 13087506460) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322024707295297670) (lf 119858981978166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16443416787) (lf 136905775456441)) (node (node (lf 11745239183) (lf 14362894422) (lf 11745239183) (lf 11745239183)) (node (lf 63225878470707) (lf 129751499767816) (lf 63225878470707) (lf 63225878470707)) (lf 942187) (lf 2105473)) (node (node (lf 5838921751) (lf 100065759117336) (lf 5838921751) (lf 5838921751)) (node (lf 101717107875993) (lf 115459861659686) (lf 101717107875993) (lf 101717107875993)) (lf 16712016041) (lf 3457327)) (node (node (lf 121506840682637) (lf 102265856147496) (lf 121506840682637) (lf 121506840682637)) (lf 1908935) (lf 140753663541484) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 87971266216078) (lf 138549740404776) (lf 87971266216078) (lf 87971266216078)) (lf 15839494346) (lf 13724936103172250681444)) (node (node (lf 5033517067) (lf 837764099630121004) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 119859653066816) (lf 1400875) (lf 1400875)) (lf 16711868569) (lf 16846315739)) (node (node (lf 87970662170760) (lf 6346436645261274316816) (lf 87970662170760) (lf 87970662170760)) (node (lf 1515669) (lf 8707628891700623392780) (lf 1515669) (lf 1515669)) (lf 7852630117) (lf 3318163)) (node (node (lf 10268893333) (lf 7822194192156302082076) (lf 10268893333) (lf 10268893333)) (node (lf 12550758555) (lf 111063023042616) (lf 12550758555) (lf 12550758555)) (lf 68727060930605) (lf 3522881))) (node (node (node (lf 106501) (lf 878301992559493136) (lf 106501) (lf 106501)) (node (lf 1400995) (lf 117659287601196) (lf 1400995) (lf 1400995)) (lf 1071970524325265550) (lf 9298276040563618513108)) (node (node (lf 24740957888517) (lf 864791194952532022) (lf 24740957888517) (lf 24740957888517)) (node (lf 8633913990596238000266) (lf 9298276022413756923988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 121510733373595) (lf 139105067245789)) (node (node (lf 14161240211) (lf 113259361976336) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 91269397528596) (lf 135802102669491) (lf 135802102669491)) (lf 16040911047) (lf 3408153)) (node (node (lf 3959644171) (lf 117658213859356) (lf 3959644171) (lf 3959644171)) (node (lf 1417373) (lf 120959835799626) (lf 1417373) (lf 1417373)) (lf 9298240007368016167084) (lf 3293523))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (node (lf 100617059377319) (lf 138550143057966) (lf 100617059377319) (lf 100617059377319)) (lf 8929206034056162730178) (lf 16577650871)) (node (node (lf 6346382602072256233604) (lf 12886237248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1360147563759845390) (lf 91268592222216) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 121510733455517) (lf 1056879)) (node (node (lf 10537345173) (lf 92369177608216) (lf 10537345173) (lf 10537345173)) (node (lf 66524279136281) (lf 97867675353126) (lf 66524279136281) (lf 66524279136281)) (lf 16175145191) (lf 3211559)) (node (node (lf 10478164982626875817996) (lf 6715398561528040243240) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630403) (lf 120960372670546) (lf 1630403) (lf 1630403)) (lf 8855513644349823500462) (lf 3211625))) (node (node (node (lf 92919001325703) (lf 774711505823563816) (lf 92919001325703) (lf 92919001325703)) (node (lf 7046766631) (lf 9150666024534118629430) (lf 7046766631) (lf 7046766631)) (lf 14832803989) (lf 16712114409)) (node (node (lf 11745222791) (lf 1135026965952036954) (lf 11745222791) (lf 11745222791)) (node (lf 12550856883) (lf 8117396129536604045320) (lf 12550856883) (lf 12550856883)) (lf 1990885) (lf 8658034801)) (node (node (lf 14429659287) (lf 105563317338136) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 101166478721066) (lf 12953526425) (lf 12953526425)) (lf 7315742763) (lf 3195187)) (node (node (lf 14832345237) (lf 105564391079976) (lf 14832345237) (lf 14832345237)) (lf 15570878600) (lf 7852679251) (lf 3473785)))) (node (node (node (node (lf 1597575) (lf 94568939282476) (lf 1597575) (lf 1597575)) (node (lf 4362346525) (lf 100067101294636) (lf 4362346525) (lf 4362346525)) (lf 15839494284) (lf 13724936103172250566740)) (node (node (lf 13624254603) (lf 981879287706239020) (lf 13624254603) (lf 13624254603)) (node (lf 58827831894059) (lf 9150666030031676768320) (lf 58827831894059) (lf 58827831894059)) (lf 136353804877976) (lf 16846119099)) (node (node (lf 1812111379) (lf 9150341744470226436112) (lf 1812111379) (lf 1812111379)) (node (lf 134152768077972) (lf 1146892) (lf 134152768077972) (lf 134152768077972)) (lf 16443580645) (lf 3293449)) (node (node (lf 10805780629) (lf 7600842270470639566876) (lf 10805780629) (lf 10805780629)) (node (lf 138001260109995) (lf 134152767569976) (lf 138001260109995) (lf 138001260109995)) (lf 139104396091627) (lf 3260743))) (node (node (node (lf 10000375941) (lf 981874338628845584) (lf 10000375941) (lf 10000375941)) (node (lf 160531650772996) (lf 131952938975276) (lf 160531650772996) (lf 160531650772996)) (lf 1728595) (lf 8121147479)) (node (node (lf 9731940491) (lf 13087719478) (lf 9731940491) (lf 9731940491)) (node (lf 7315234859) (lf 131956025983066) (lf 7315234859) (lf 7315234859)) (lf 138003407790235) (lf 16980599005)) (node (node (lf 15944596496403) (lf 131951059927056) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 1212436) (lf 135801968418983) (lf 135801968418983)) (lf 15503777959) (lf 3391773)) (node (node (lf 12550643867) (lf 138548935098396) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 129757942218856) (lf 1581121) (lf 1581121)) (lf 7449960495) (lf 3424599))) (node (node (node (lf 13356032135) (lf 756694358065217564) (lf 13356032135) (lf 13356032135)) (node (lf 127005875314855) (lf 8855301946572114755638) (lf 127005875314855) (lf 127005875314855)) (lf 8929206034056095482002) (lf 13872528070710259515496)) (node (node (lf 5301739535) (lf 13825761358) (lf 5301739535) (lf 5301739535)) (node (lf 131403384938639) (lf 93467615510536) (lf 131403384938639) (lf 131403384938639)) (lf 16980353237) (lf 1720445434587955310)) (node (node (lf 14295474325) (lf 6715389545532692463640) (lf 14295474325) (lf 14295474325)) (node (lf 66524279021593) (lf 120957419880486) (lf 66524279021593) (lf 66524279021593)) (lf 136905372803301) (lf 3162411)) (node (node (lf 10537361557) (lf 6863008542915004121128) (lf 10537361557) (lf 10537361557)) (node (lf 12027736546106338197510) (lf 129757942218856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8657969261) (lf 3285391))) (node (node (node (lf 9731907717) (lf 864783498371137576) (lf 9731907717) (lf 9731907717)) (node (lf 7046766601) (lf 117660227125306) (lf 7046766601) (lf 7046766601)) (lf 1540295949585891350) (lf 17249018041)) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (node (lf 16308986035) (lf 120955406614536) (lf 16308986035) (lf 16308986035)) (lf 1990887) (lf 17249050865)) (node (node (lf 14429642887) (lf 113259898847256) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 127554758180906) (lf 16711622809) (lf 16711622809)) (lf 16846266603) (lf 3359031)) (node (node (lf 270359) (lf 7896134297435675148328) (lf 270359) (lf 270359)) (lf 12175328519691862294538) (lf 16846332147) (lf 3219847))))) (node (node (node (node (node (lf 155655) (lf 3506557) (lf 155655) (lf 155655)) (node (lf 1288047087359016974) (lf 8855392010868080934952) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 15772377291) (lf 16846315731)) (node (node (lf 11342585993) (lf 11275624488) (lf 11342585993) (lf 11342585993)) (node (lf 128105521160329) (lf 113262583201856) (lf 128105521160329) (lf 128105521160329)) (lf 16577650887) (lf 8389615675)) (node (node (lf 10035172900632860393480) (lf 7084234350616960499728) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 8929061901273685835922) (lf 81373255860236) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1925283) (lf 1157563659344281792)) (node (node (lf 18143619751945) (lf 136349643374616) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 120957688315946) (lf 32439015923739) (lf 32439015923739)) (lf 16846250187) (lf 3506491))) (node (node (node (lf 1597587) (lf 138549404860483) (lf 1597587) (lf 1597587)) (node (lf 10805813393) (lf 8043645201829859950636) (lf 10805813393) (lf 10805813393)) (lf 12322920480632667160590) (lf 16443662549)) (node (node (lf 13624500363) (lf 1135001675037114412) (lf 13624500363) (lf 13624500363)) (node (lf 102816082649227) (lf 117661971955796) (lf 102816082649227) (lf 102816082649227)) (lf 12765561280206010400794) (lf 68727329366109)) (node (node (lf 10134659219) (lf 7084369458605781860368) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 134149814779916) (lf 30239992635415) (lf 30239992635415)) (lf 7986815079) (lf 3326221)) (node (node (lf 12416458905) (lf 102265050841116) (lf 12416458905) (lf 12416458905)) (node (lf 16980123835) (lf 1900648) (lf 16980123835) (lf 16980123835)) (lf 139104396091621) (lf 3342667))) (node (node (node (lf 2617319431) (lf 734172511369134104) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (lf 133605361361107) (lf 16712130791)) (node (node (lf 9731940485) (lf 981891933633462330) (lf 9731940485) (lf 9731940485)) (node (lf 15906218155) (lf 138555109113976) (lf 15906218155) (lf 15906218155)) (lf 1126020317460381850) (lf 17249050845)) (node (node (lf 10182981046450943836164) (lf 85772107743256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986125593821334) (lf 120956211920916) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 66527500738601) (lf 3490079)) (node (node (lf 14698111115) (lf 7600833269868454576168) (lf 14698111115) (lf 14698111115)) (node (lf 12953526433) (lf 134152767569976) (lf 12953526433) (lf 12953526433)) (lf 16175194319) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 927831143905607708) (lf 22541666230281) (lf 22541666230281)) (node (lf 8486322024707362447522) (lf 9298113876334496874550) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 64327672045589) (lf 136905775554793)) (node (node (lf 5301985295) (lf 14227767363) (lf 5301985295) (lf 5301985295)) (node (lf 1071952929991475342) (lf 111059801817096) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 942181) (lf 2056431)) (node (node (lf 1677910023) (lf 95667712540696) (lf 1677910023) (lf 1677910023)) (node (lf 106115288719529) (lf 101166210285606) (lf 106115288719529) (lf 106115288719529)) (lf 16712081641) (lf 3359023)) (node (node (lf 10805813397) (lf 8855256902879259574312) (lf 10805813397) (lf 10805813397)) (lf 15503909063) (lf 1153054011731837160) (lf 3195253)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1269911) (lf 119858042454056) (lf 1269911) (lf 1269911)) (lf 14832722061) (lf 2007157)) (node (node (lf 2885787659) (lf 1116999921246863400) (lf 2885787659) (lf 2885787659)) (node (lf 1044936279962468488) (lf 9150539929242110165056) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1761493) (lf 16980599019)) (node (node (lf 720655664502898824) (lf 7895909104260166680592) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466517) (lf 6567806579146423091212) (lf 1466517) (lf 1466517)) (lf 7315726437) (lf 3260675)) (node (node (lf 10330428896601853558792) (lf 6715371533333206204444) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824107) (lf 127555295051826) (lf 12550824107) (lf 12550824107)) (lf 1941613) (lf 3440961))) (node (node (node (lf 1409359877) (lf 774708755769425936) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 113261241024556) (lf 12953329809) (lf 12953329809)) (lf 113813011087502) (lf 139104664461525)) (node (node (lf 15944059559941) (lf 11677491246) (lf 15944059559941) (lf 15944059559941)) (node (lf 6862972516324592599178) (lf 136353669906516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 138003542139091) (lf 14020088513050675347548)) (node (node (lf 12013723795) (lf 7822284257551779889168) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245968597014) (lf 115458116829196) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 16040927463) (lf 3277077)) (node (node (lf 3959660571) (lf 113260167282716) (lf 3959660571) (lf 3959660571)) (node (lf 1581229) (lf 120959567364166) (lf 1581229) (lf 1581229)) (lf 16980484325) (lf 3293521))) (node (node (node (lf 10134560903) (lf 878296495538143256) (lf 10134560903) (lf 10134560903)) (node (lf 56628540203047) (lf 119858445107246) (lf 56628540203047) (lf 56628540203047)) (lf 120410953375891) (lf 16577880247)) (node (node (lf 10537246853) (lf 1135014320964337722) (lf 10537246853) (lf 10537246853)) (node (lf 1433647) (lf 76974940848136) (lf 1433647) (lf 1433647)) (lf 68725718605853) (lf 9445872513900345131228)) (node (node (lf 117108525670547) (lf 7084306412609045069848) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 6567806593440074252326) (lf 66524816023607) (lf 66524816023607)) (lf 13282196226605860044840) (lf 3260709)) (node (node (lf 51129237020685) (lf 94569274638376) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 134153707094086) (lf 581699) (lf 581699)) (lf 16040911055) (lf 3309923))) (node (node (node (lf 9740061028098951421956) (lf 1080953531236483100) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1384489) (lf 131953610063926) (lf 1384489) (lf 1384489)) (lf 14295916693) (lf 16712130745)) (node (node (lf 13892722831) (lf 1135024766928781398) (lf 13892722831) (lf 13892722831)) (node (lf 1378164162030911539) (lf 134149546344456) (lf 1378164162030911539) (lf 1378164162030911539)) (lf 13060808272824844976194) (lf 8658067577)) (node (node (lf 10268893331) (lf 8855256894083166552088) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297257) (lf 134151559610406) (lf 136901614297257) (lf 136901614297257)) (lf 9150666052579048063144) (lf 3506479)) (node (node (lf 14832378013) (lf 7600923341861002149928) (lf 14832378013) (lf 14832378013)) (lf 1630345) (lf 140753663541480) (lf 3408249)))) (node (node (node (node (lf 1138823) (lf 89619861889040) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 9150666016837537234984) (lf 1318945) (lf 1318945)) (lf 14765605004) (lf 13724936103172250681428)) (node (node (lf 9597722763) (lf 864785697394393132) (lf 9597722763) (lf 9597722763)) (node (lf 32438747504683) (lf 131954281152576) (lf 32438747504683) (lf 32438747504683)) (lf 2040021) (lf 16846315707)) (node (node (lf 87970662154376) (lf 6715371526736136437776) (lf 87970662154376) (lf 87970662154376)) (node (lf 2007225) (lf 9002776796880513089548) (lf 2007225) (lf 2007225)) (lf 893029) (lf 3326211)) (node (node (lf 101715094462601) (lf 94568469331996) (lf 101715094462601) (lf 101715094462601)) (node (lf 16845856939) (lf 115461069619256) (lf 16845856939) (lf 16845856939)) (lf 13429788193594314408036) (lf 3547567))) (node (node (node (lf 172037) (lf 837759150552727568) (lf 172037) (lf 172037)) (node (lf 1466531) (lf 8855401020266358947884) (lf 1466531) (lf 1466531)) (lf 7583948817) (lf 2023543)) (node (node (lf 9887652990688889487364) (lf 927848737836482614) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695749628042) (lf 131955757547606) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 138003542139035) (lf 16980599029)) (node (node (lf 14161436819) (lf 116557896908816) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 91269397528596) (lf 101717107859607) (lf 101717107859607)) (lf 16040911015) (lf 3424537)) (node (node (lf 6107389979) (lf 119857237147676) (lf 6107389979) (lf 6107389979)) (node (lf 2072749) (lf 134153975529546) (lf 2072749) (lf 2072749)) (lf 1957999) (lf 3424597))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 96218610196615) (lf 102266795671606) (lf 96218610196615) (lf 96218610196615)) (lf 8043744303020015894674) (lf 9150697582724241866934)) (node (node (lf 1171471) (lf 13087801408) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 6789149491433807593480) (lf 96218744414351) (lf 96218744414351)) (lf 16980353243) (lf 1007735)) (node (node (lf 10268876933) (lf 8855193843688383250456) (lf 10268876933) (lf 10268876933)) (node (lf 35737953443865) (lf 101166210285606) (lf 35737953443865) (lf 35737953443865)) (lf 16712016103) (lf 3424553)) (node (node (lf 10478164980977407000588) (lf 7600842277067709333544) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 134154512400466) (lf 1663171) (lf 1663171)) (lf 1974385) (lf 3309929))) (node (node (node (lf 10268778631) (lf 819747502097350696) (lf 10268778631) (lf 10268778631)) (node (lf 57727112241161) (lf 105565599039546) (lf 57727112241161) (lf 57727112241161)) (lf 16443416725) (lf 16712114361)) (node (node (lf 13892706439) (lf 16107462768) (lf 13892706439) (lf 13892706439)) (node (lf 12282388627) (lf 8560117987306438590472) (lf 12282388627) (lf 12282388627)) (lf 1876163) (lf 8658034753)) (node (node (lf 12282159251) (lf 8855301930079440338968) (lf 12282159251) (lf 12282159251)) (node (lf 16711688377) (lf 1392682) (lf 16711688377) (lf 16711688377)) (lf 7449960491) (lf 3277107)) (node (node (lf 14832345229) (lf 8855301938875533361192) (lf 14832345229) (lf 14832345229)) (lf 1663051) (lf 7852679219) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 102265520676922) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 9150404810258172526636) (lf 2214797329) (lf 2214797329)) (lf 1695823) (lf 139104933028083)) (node (node (lf 11476787339) (lf 11544059948) (lf 11476787339) (lf 11476787339)) (node (lf 10994736874783114616842) (lf 116562057658446) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1794139) (lf 9298289549712696230074)) (node (node (lf 3422724115) (lf 94567664025616) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 108861046964236) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 3326217)) (node (node (lf 10268876937) (lf 95667980976156) (lf 10268876937) (lf 10268876937)) (node (lf 138001260109979) (lf 1622086) (lf 138001260109979) (lf 138001260109979)) (lf 16175177963) (lf 3293511))) (node (node (node (lf 81373256810629) (lf 10939924496) (lf 81373256810629) (lf 81373256810629)) (node (lf 160535408902184) (lf 136350985551916) (lf 160535408902184) (lf 160535408902184)) (lf 50033618231379) (lf 8121147447)) (node (node (lf 95118293049483) (lf 1135007172595253302) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403964941) (lf 136354072559706) (lf 59926403964941) (lf 59926403964941)) (lf 1126020867820241098) (lf 141304224719085)) (node (node (lf 15944596496389) (lf 136349106503696) (lf 15944596496389) (lf 15944596496389)) (node (lf 828762948696850582) (lf 127553281785876) (lf 828762948696850582) (lf 828762948696850582)) (lf 9076870068535266164902) (lf 3490077)) (node (node (lf 14698127515) (lf 6420241649148895789096) (lf 14698127515) (lf 14698127515)) (node (lf 175926222979104) (lf 134155988795496) (lf 175926222979104) (lf 175926222979104)) (lf 7449927727) (lf 3490135))) (node (node (node (lf 7305658333200028598407) (lf 774708756574732316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 9150449851752004452406) (lf 100617059360903) (lf 100617059360903)) (lf 1744981) (lf 13872528070710259515448)) (node (node (lf 3154239499) (lf 13826023502) (lf 3154239499) (lf 3154239499)) (node (lf 96218677297294) (lf 93467615510536) (lf 96218677297294) (lf 96218677297294)) (lf 14832803997) (lf 2105595)) (node (node (lf 14295408773) (lf 7084324427007554584600) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 127554489745446) (lf 12953526455) (lf 12953526455)) (lf 16175145189) (lf 3309867)) (node (node (lf 121506572230805) (lf 7084369471799921393704) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504384708614) (lf 134155988795496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8657969257) (lf 3457393))) (node (node (node (lf 92919001325701) (lf 878307491728326696) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920940896786378440712) (lf 119859250413626) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1540295949585793046) (lf 16712016057)) (node (node (lf 9346855575561) (lf 16913031292) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308920467) (lf 129751499767816) (lf 16308920467) (lf 16308920467)) (lf 1892547) (lf 17249050817)) (node (node (lf 14429905047) (lf 116558433779736) (lf 14429905047) (lf 14429905047)) (node (lf 106115288604825) (lf 129753781469226) (lf 106115288604825) (lf 106115288604825)) (lf 15906726091) (lf 3424567)) (node (node (lf 270351) (lf 113260972589096) (lf 270351) (lf 270351)) (lf 99740291233317385788735498) (lf 16443662547) (lf 3375485))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 1319067) (lf 9150539916047970631720) (lf 1319067) (lf 1319067)) (lf 14698504331) (lf 16846315699)) (node (node (lf 11342651529) (lf 13087604776) (lf 11342651529) (lf 11342651529)) (node (lf 101166412513416) (lf 8043735284817523802176) (lf 101166412513416) (lf 101166412513416)) (lf 14430036119) (lf 8255266875)) (node (node (lf 79724190736521) (lf 83572547584016) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515699) (lf 6272640659568023879692) (lf 1515699) (lf 1515699)) (lf 1990851) (lf 3162371)) (node (node (lf 31337759285257) (lf 138548666662936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1414197357163462698) (lf 101167015591986) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 16846250155) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 734170311808974864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 105564659515436) (lf 12953329821) (lf 12953329821)) (lf 131405532717255) (lf 139104933028069)) (node (node (lf 7453250302387237781643) (lf 878301994572759086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167055019) (lf 119860995244116) (lf 129205167055019) (lf 129205167055019)) (lf 12765696388745191374874) (lf 14020102025499227619436)) (node (node (lf 10403094675) (lf 9150404794865009737744) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 101164465455116) (lf 65424633258023) (lf 65424633258023)) (lf 7047274567) (lf 3457297)) (node (node (lf 12416393353) (lf 7822284264148849655836) (lf 12416393353) (lf 12416393353)) (node (lf 1532077) (lf 1933420) (lf 1532077) (lf 1532077)) (lf 16175177957) (lf 3490127))) (node (node (node (lf 4764803079) (lf 756694357796782104) (lf 4764803079) (lf 4764803079)) (node (lf 30239724216359) (lf 113261375242286) (lf 30239724216359) (lf 30239724216359)) (lf 120410819158163) (lf 16712130775)) (node (node (lf 10537279629) (lf 12483584058) (lf 10537279629) (lf 10537279629)) (node (lf 130303739125901) (lf 9298276037806919712880) (lf 130303739125901) (lf 130303739125901)) (lf 1810525) (lf 16980549869)) (node (node (lf 86321931657363) (lf 9150287705672744402968) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 129752305074196) (lf 1515577) (lf 1515577)) (lf 66528037642281) (lf 3178789)) (node (node (lf 14698373275) (lf 7822194198753371848744) (lf 14698373275) (lf 14698373275)) (node (lf 17248559289) (lf 8560280143281303289912) (lf 17248559289) (lf 17248559289)) (lf 16175194287) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 981891931620196380) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 117659958689846) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1531287651155091476) (lf 16712130805)) (node (node (lf 9731956875) (lf 14228676692) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 120955406614536) (lf 1466419) (lf 1466419)) (lf 876647) (lf 2023663)) (node (node (lf 3691192343) (lf 7084369463003828371480) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 8560118003799113007142) (lf 106115288719513) (lf 106115288719513)) (lf 136905372803241) (lf 3408175)) (node (node (lf 121506840682645) (lf 9150404808059149271080) (lf 121506840682645) (lf 121506840682645)) (lf 14430036103) (lf 1153054011731837160) (lf 3277173)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 1269903) (lf 131952670539816) (lf 1269903) (lf 1269903)) (lf 15906463885) (lf 68727597867123)) (node (node (lf 5033271307) (lf 1134999476013858856) (lf 5033271307) (lf 5033271307)) (node (lf 1044936279962468488) (lf 9298113881832055013440) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 2040023) (lf 16980599003)) (node (node (lf 79724123619464) (lf 85771570872336) (lf 79724123619464) (lf 79724123619464)) (node (lf 2007219) (lf 6789167508031340363788) (lf 2007219) (lf 2007219)) (lf 7852597349) (lf 3285391)) (node (node (lf 10330428900450345598984) (lf 7822176177757792567324) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550824091) (lf 1507384) (lf 12550824091) (lf 12550824091)) (lf 62129722712109) (lf 3473729))) (node (node (node (lf 73733) (lf 878297594512916496) (lf 73733) (lf 73733)) (node (lf 864779649611399312) (lf 116559775957036) (lf 864779649611399312) (lf 864779649611399312)) (lf 130855776895118) (lf 16980549861)) (node (node (lf 24740152582149) (lf 13087653934) (lf 24740152582149) (lf 24740152582149)) (node (lf 8633913991695816810658) (lf 138552693194836) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 121510733439131) (lf 14020102025498824900700)) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 127552744914956) (lf 101717107957927) (lf 101717107957927)) (lf 16577798375) (lf 3293461)) (node (node (lf 6107144219) (lf 116558702215196) (lf 6107144219) (lf 6107144219)) (node (lf 1581213) (lf 127556637229126) (lf 1581213) (lf 1581213)) (lf 15906676909) (lf 3342673))) (node (node (node (lf 11208302727) (lf 837759151089598488) (lf 11208302727) (lf 11208302727)) (node (lf 56628540137479) (lf 131953073193006) (lf 56628540137479) (lf 56628540137479)) (lf 133605092909203) (lf 16577781975)) (node (node (lf 11610988677) (lf 927847087293972544) (lf 11610988677) (lf 11610988677)) (node (lf 1360112928808026126) (lf 81372987424776) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 68725718556701) (lf 1056891)) (node (node (lf 14295408787) (lf 7600815246673852039192) (lf 14295408787) (lf 14295408787)) (node (lf 31339772715033) (lf 6789167522324991524902) (lf 31339772715033) (lf 31339772715033)) (lf 13282196226605860028456) (lf 3309861)) (node (node (lf 10477894764999764770828) (lf 9150359772062875484200) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 614467) (lf 129755928952906) (lf 614467) (lf 614467)) (lf 16040911023) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 1134996726765027356) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825541159) (lf 136351656640566) (lf 3825541159) (lf 3825541159)) (lf 121510330785941) (lf 141303956283625)) (node (node (lf 11745222795) (lf 14631067738) (lf 11745222795) (lf 11745222795)) (node (lf 1378164161762451474) (lf 97865662087176) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 1892581) (lf 8658067569)) (node (node (lf 10268893319) (lf 9150404799263056248856) (lf 10268893319) (lf 10268893319)) (node (lf 136901614297241) (lf 9003001991155533185062) (lf 136901614297241) (lf 136901614297241)) (lf 1925227) (lf 3522863)) (node (node (lf 10537312397) (lf 7822284270745919422504) (lf 10537312397) (lf 10537312397)) (lf 15637995657) (lf 140753663525096) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 89620667195420) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 95669054717996) (lf 2214830105) (lf 2214830105)) (lf 15839346828) (lf 13724918087124272316500)) (node (node (lf 10403029131) (lf 927836092177694764) (lf 10403029131) (lf 10403029131)) (node (lf 58827026571307) (lf 136352327729216) (lf 58827026571307) (lf 58827026571307)) (lf 1745049) (lf 16846250203)) (node (node (lf 1204243) (lf 7084306408210998558736) (lf 1204243) (lf 1204243)) (node (lf 16443187349) (lf 97865930522636) (lf 16443187349) (lf 16443187349)) (lf 958565) (lf 3178761)) (node (node (lf 10268893321) (lf 8855211860285916020764) (lf 10268893321) (lf 10268893321)) (node (lf 16845856923) (lf 127555697705016) (lf 16845856923) (lf 16845856923)) (lf 13429734148749317144620) (lf 3162439))) (node (node (node (lf 9463472261) (lf 864780748316999696) (lf 9463472261) (lf 9463472261)) (node (lf 3020234757) (lf 119858310889516) (lf 3020234757) (lf 3020234757)) (lf 184725470298128) (lf 8121147507)) (node (node (lf 9887652997285959254020) (lf 981884785264377910) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (lf 138003407855819) (lf 139105067180253)) (node (node (lf 7748434236364146507923) (lf 117657408552976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 93468420816916) (lf 135802102669479) (lf 135802102669479)) (lf 16577781959) (lf 3490073)) (node (node (lf 10537361555) (lf 131951865233436) (lf 10537361555) (lf 10537361555)) (node (lf 2072733) (lf 127558113624156) (lf 2072733) (lf 2072733)) (lf 7584211023) (lf 3359063))) (node (node (node (lf 11208417415) (lf 1116999920173121560) (lf 11208417415) (lf 11208417415)) (node (lf 127005338443943) (lf 7822284278442500816950) (lf 127005338443943) (lf 127005338443943)) (lf 8929188018558074372242) (lf 2039929)) (node (node (lf 1140973575) (lf 1116999922857476160) (lf 1140973575) (lf 1140973575)) (node (lf 131403384971431) (lf 8560036922513145774088) (lf 131403384971431) (lf 131403384971431)) (lf 14832853149) (lf 1007727)) (node (node (lf 10537312389) (lf 9150341748868272947224) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023593) (lf 1359910) (lf 66524816023593) (lf 66524816023593)) (lf 136904835915945) (lf 3457321)) (node (node (lf 10478164982626875768844) (lf 95668786282536) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1728707) (lf 127558113624156) (lf 1728707) (lf 1728707)) (lf 7584211053) (lf 3342697))) (node (node (node (lf 11342520455) (lf 878301994170105896) (lf 11342520455) (lf 11342520455)) (node (lf 3825541129) (lf 113262180548666) (lf 3825541129) (lf 3825541129)) (lf 1098999269653364884) (lf 17249018089)) (node (node (lf 13892968591) (lf 16107724912) (lf 13892968591) (lf 13892968591)) (node (lf 16308953267) (lf 8707691939896383438856) (lf 16308953267) (lf 16308953267)) (lf 1876131) (lf 8657969217)) (node (node (lf 14429642899) (lf 9150449835259330035736) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 111062083518506) (lf 12416524441) (lf 12416524441)) (lf 7181262891) (lf 3309875)) (node (node (lf 8117288054694580748428) (lf 9150449844055423057960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12175328519692063694914) (lf 7718199347) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 105564055560256) (lf 1335435) (lf 1335435)) (node (lf 4362346521) (lf 7084387488397454164012) (lf 4362346521) (lf 4362346521)) (lf 5302214727) (lf 16712114419)) (node (node (lf 13624270987) (lf 13087637548) (lf 13624270987) (lf 13624270987)) (node (lf 10994736881380184383498) (lf 119860592590926) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 51133398278219) (lf 2072701)) (node (node (lf 5570207763) (lf 8855211853688846254096) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 111060070252556) (lf 31339772796967) (lf 31339772796967)) (lf 134156258181349) (lf 3178765)) (node (node (lf 12416393365) (lf 7084369465202851627036) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 1654858) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 132507057873069) (lf 3162443))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (node (lf 1315106069726691332) (lf 138550008840236) (lf 1315106069726691332) (lf 1315106069726691332)) (lf 63227757764691) (lf 7986798647)) (node (node (lf 10537246859) (lf 864793393975787578) (lf 10537246859) (lf 10537246859)) (node (lf 7315234829) (lf 138553095848026) (lf 7315234829) (lf 7315234829)) (lf 990912328639266970) (lf 141304224719069)) (node (node (lf 46731190542357) (lf 138548129792016) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685277862) (lf 129752305074196) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 1908841) (lf 3522845)) (node (node (lf 12550627475) (lf 6715389554328785485864) (lf 12550627475) (lf 12550627475)) (node (lf 175930450911288) (lf 115461069619256) (lf 175930450911288) (lf 175930450911288)) (lf 7449731119) (lf 3359067))) (node (node (node (lf 1122313) (lf 819744752848519196) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 9298023804341949300790) (lf 127005875364007) (lf 127005875364007)) (lf 64327672045651) (lf 13872496543863466164280)) (node (node (lf 5301723147) (lf 1135020366734786638) (lf 5301723147) (lf 5301723147)) (node (lf 130853629149350) (lf 97865662087176) (lf 130853629149350) (lf 130853629149350)) (lf 16980353181) (lf 2105591)) (node (node (lf 7822122132367603810436) (lf 94568200896536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639145) (lf 129753513033766) (lf 12416639145) (lf 12416639145)) (lf 16712016101) (lf 3375405)) (node (node (lf 10537361549) (lf 7600878305864728363048) (lf 10537361549) (lf 10537361549)) (node (lf 14430101703) (lf 134156257230956) (lf 14430101703) (lf 14430101703)) (lf 13577380161132323242088) (lf 3482023))) (node (node (node (lf 10268778629) (lf 927848736896958504) (lf 10268778629) (lf 10268778629)) (node (lf 101716168335497) (lf 8855419042361449857082) (lf 101716168335497) (lf 101716168335497)) (lf 14430134471) (lf 9445854497302812360888)) (node (node (lf 1140973577) (lf 5756068777307456864272) (lf 1140973577) (lf 1140973577)) (node (lf 102816619585683) (lf 134149546344456) (lf 102816619585683) (lf 102816619585683)) (lf 1892515) (lf 17249018097)) (node (node (lf 7896026202252887867526) (lf 9150539907251877609496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 136902151184537) (lf 134151828045866) (lf 136902151184537) (lf 136902151184537)) (lf 15906726059) (lf 3522871)) (node (node (lf 221207) (lf 9150512894450206359592) (lf 221207) (lf 221207)) (lf 14698537163) (lf 16443662515) (lf 3391869))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3359103) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1319063) (lf 9298113868637915480104) (lf 1319063) (lf 1319063)) (lf 8634058124478159274122) (lf 16309182643)) (node (node (lf 6198790635083801870468) (lf 1080956280485314600) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127555698237606) (lf 116561118134336) (lf 127555698237606) (lf 127555698237606)) (lf 16577650839) (lf 8255135803)) (node (node (lf 88520417976457) (lf 9150269686876188377104) (lf 88520417976457) (lf 88520417976457)) (node (lf 12416606357) (lf 91268860657676) (lf 12416606357) (lf 12416606357)) (lf 1990819) (lf 3187075)) (node (node (lf 10330320810210796666888) (lf 9150666008041444212760) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1414197357163462682) (lf 1458226) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 15772246187) (lf 3375425))) (node (node (node (lf 1089541) (lf 734172510832263184) (lf 1089541) (lf 1089541)) (node (lf 10805780625) (lf 8855301941074556616748) (lf 10805780625) (lf 10805780625)) (lf 131405532684431) (lf 16980582645)) (node (node (lf 1155085) (lf 927848737299611694) (lf 1155085) (lf 1155085)) (node (lf 129204361715851) (lf 8855419056655101018196) (lf 129204361715851) (lf 129204361715851)) (lf 12765696388745191309338) (lf 14020102025499227619420)) (node (node (lf 12013707411) (lf 8043618164838932889616) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 8707691942095406694412) (lf 65424633159703) (lf 65424633159703)) (lf 7047274535) (lf 3490065)) (node (node (lf 6789122479188201341064) (lf 105563585773596) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532061) (lf 1998964) (lf 1532061) (lf 1532061)) (lf 16980517101) (lf 3178833))) (node (node (node (lf 4765048839) (lf 878294296514854936) (lf 4765048839) (lf 4765048839)) (node (lf 56628003282983) (lf 116559910174766) (lf 56628003282983) (lf 56628003282983)) (lf 133604958691475) (lf 16712130743)) (node (node (lf 11611021453) (lf 13087752250) (lf 11611021453) (lf 11611021453)) (node (lf 15906218125) (lf 5460866824533992112136) (lf 15906218125) (lf 15906218125)) (lf 68725718605909) (lf 16980549853)) (node (node (lf 10268876947) (lf 6346436649659320827928) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558569) (lf 134150351650836) (lf 35737953558569) (lf 35737953558569)) (lf 13282160193960349040680) (lf 3195173)) (node (node (lf 8043618171440365453450) (lf 7895981175048344272936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140750441873568) (lf 120959567364166) (lf 140750441873568) (lf 140750441873568)) (lf 16040943823) (lf 3162467))) (node (node (node (lf 9740061023700435124228) (lf 10940022812) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322021408760414342) (lf 8855401025763917086774) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14832804051) (lf 16712130793)) (node (node (lf 9731956871) (lf 14362632278) (lf 9731956871) (lf 9731956871)) (node (lf 32439284424723) (lf 127552476479496) (lf 32439284424723) (lf 32439284424723)) (lf 942183) (lf 140754267586798)) (node (node (lf 5838675991) (lf 7822239225953552613400) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 8707691956389057855526) (lf 136902151184567) (lf 136902151184567)) (lf 16175145129) (lf 3440943)) (node (node (lf 10805813389) (lf 9297978760649094119464) (lf 10805813389) (lf 10805813389)) (lf 8486466157489704943750) (lf 132507124990184) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 1237135) (lf 136350717116456) (lf 1237135) (lf 1237135)) (lf 15906611341) (lf 68727597867093)) (node (node (lf 5033385995) (lf 819749701120606252) (lf 5033385995) (lf 5033385995)) (node (lf 127555698237576) (lf 117660629778496) (lf 127555698237576) (lf 127555698237576)) (lf 1761433) (lf 16980598971)) (node (node (lf 87970662170764) (lf 8855139796094808195088) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443138197) (lf 93467883945996) (lf 16443138197) (lf 16443138197)) (lf 860261) (lf 3293443)) (node (node (lf 10330428900450345582600) (lf 92369446043676) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16845856947) (lf 108863999754296) (lf 16845856947) (lf 16845856947)) (lf 62129722662957) (lf 3506497))) (node (node (node (lf 1409392645) (lf 819744752043212816) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 8043744281021662281772) (lf 1368227) (lf 1368227)) (lf 130855776862350) (lf 16980549845)) (node (node (lf 24740957921293) (lf 837769597188259894) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 9298239993616737894484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 138003542139083) (lf 139105067245805)) (node (node (lf 12013756563) (lf 9150449830861283524624) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 134149814779916) (lf 101717107957911) (lf 101717107957911)) (lf 15638257831) (lf 3375385)) (node (node (lf 3959644179) (lf 8855392004271011168284) (lf 3959644179) (lf 3959644179)) (node (lf 2072769) (lf 134153707094086) (lf 2072769) (lf 2072769)) (lf 16980484269) (lf 3162451))) (node (node (node (lf 13355786375) (lf 878307490654584856) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912192706764806) (lf 136351119769646) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 133605361344659) (lf 16577781943)) (node (node (lf 11611119757) (lf 981890282822516800) (lf 11611119757) (lf 11611119757)) (node (lf 1360147563759878158) (lf 81372987424776) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 14832853205) (lf 1056887)) (node (node (lf 86321931657349) (lf 7822176175558769311768) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136297) (lf 8707628905994274553894) (lf 66524279136297) (lf 66524279136297)) (lf 136905372803303) (lf 3326245)) (node (node (lf 10478164982626875818004) (lf 9297933724652820332584) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 680003) (lf 134153975529546) (lf 680003) (lf 680003)) (lf 16040714415) (lf 3178857))) (node (node (node (lf 9731907719) (lf 1135014318951071772) (lf 9731907719) (lf 9731907719)) (node (lf 2751782921) (lf 138550679928886) (lf 2751782921) (lf 2751782921)) (lf 16443482325) (lf 17249018101)) (node (node (lf 13892706443) (lf 14631329882) (lf 13892706443) (lf 13892706443)) (node (lf 1378164162030886930) (lf 101164197019656) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 1925349) (lf 8658067521)) (node (node (lf 12282175639) (lf 102264782405656) (lf 12282175639) (lf 12282175639)) (node (lf 12953526441) (lf 97867943788586) (lf 12953526441) (lf 12953526441)) (lf 7315742795) (lf 3162419)) (node (node (lf 121506572181645) (lf 8043645199630836695080) (lf 121506572181645) (lf 121506572181645)) (lf 1908873) (lf 1990771) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 92369916026920) (lf 1335431) (lf 1335431)) (node (lf 2214830097) (lf 7084369473998944649260) (lf 2214830097) (lf 2214830097)) (lf 129757137682572) (lf 13724936101522781798484)) (node (node (lf 11476770955) (lf 963864889196724268) (lf 11476770955) (lf 11476770955)) (node (lf 32438747488267) (lf 138551351017536) (lf 32438747488267) (lf 32438747488267)) (lf 2039961) (lf 16846250171)) (node (node (lf 1543675923) (lf 92368640737296) (lf 1543675923) (lf 1543675923)) (node (lf 2007189) (lf 101164465455116) (lf 2007189) (lf 2007189)) (lf 15906709733) (lf 3211529)) (node (node (lf 12416393367) (lf 9150359765465805717532) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 129754720993336) (lf 102816351084699) (lf 102816351084699)) (lf 13429788191944845590572) (lf 3211591))) (node (node (node (lf 10000343173) (lf 963859940119330832) (lf 10000343173) (lf 10000343173)) (node (lf 6778363945) (lf 9150566939844758159404) (lf 6778363945) (lf 6778363945)) (lf 22549495824) (lf 8121147495)) (node (node (lf 86321394720907) (lf 12215148598) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020251149) (lf 138552827412566) (lf 3020251149) (lf 3020251149)) (lf 120410684874907) (lf 16980599021)) (node (node (lf 1220629) (lf 119856431841296) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 101165002326036) (lf 100617327796375) (lf 100617327796375)) (lf 16577781927) (lf 3375389)) (node (node (lf 10537361547) (lf 136349911810076) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671697289372) (lf 129757136912476) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 7584210991) (lf 3408215))) (node (node (node (lf 13355901063) (lf 1134996726496591896) (lf 13355901063) (lf 13355901063)) (node (lf 100616656707719) (lf 105565330604086) (lf 100616656707719) (lf 100616656707719)) (lf 8929206032956583854226) (lf 66528306077753)) (node (node (lf 3154255887) (lf 981897979403911246) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971407) (lf 8707610875103090622472) (lf 131403384971407) (lf 131403384971407)) (lf 139103053766813) (lf 974959)) (node (node (lf 117108525670533) (lf 9297915701458217795608) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023577) (lf 108862791794726) (lf 66524816023577) (lf 66524816023577)) (lf 15638257833) (lf 3506473)) (node (node (lf 86322065875085) (lf 8855220874082240544808) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 134155183489116) (lf 1630279) (lf 1630279)) (lf 7584194665) (lf 3244397))) (node (node (node (lf 92918464454789) (lf 837761900606865448) (lf 92918464454789) (lf 92918464454789)) (node (lf 7046897705) (lf 116560715481146) (lf 7046897705) (lf 7046897705)) (lf 1761367) (lf 141303956185273)) (node (node (lf 7600842263877932630150) (lf 16644595832) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824083) (lf 115457848393736) (lf 12550824083) (lf 12550824083)) (lf 1925351) (lf 17249050873)) (node (node (lf 12282159239) (lf 9298023787849274884120) (lf 12282159239) (lf 12282159239)) (node (lf 16711622825) (lf 120957688315946) (lf 16711622825) (lf 16711622825)) (lf 16040960235) (lf 3326259)) (node (node (lf 270363) (lf 9298023796645367906344) (lf 270363) (lf 270363)) (lf 12175328513094792527882) (lf 16577896691) (lf 3187075)))) (node (node (node (node (lf 1597579) (lf 119857706909763) (lf 1597579) (lf 1597579)) (node (lf 4362346513) (lf 102266124582956) (lf 4362346513) (lf 4362346513)) (lf 7449731147) (lf 139104664576213)) (node (node (lf 11476885643) (lf 1080958479508570156) (lf 11476885643) (lf 11476885643)) (node (lf 96218878664843) (lf 136353267253326) (lf 96218878664843) (lf 96218878664843)) (lf 51133398278171) (lf 68727732084845)) (node (node (lf 3422740499) (lf 9150359758868735950864) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796951) (lf 127552744914956) (lf 31339772796951) (lf 31339772796951)) (lf 1892455) (lf 3244301)) (node (node (lf 101715631349897) (lf 100066027552796) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581243) (lf 1720402) (lf 1581243) (lf 1581243)) (lf 16980484331) (lf 3195211))) (node (node (node (lf 1006706695) (lf 1116982327450206224) (lf 1006706695) (lf 1006706695)) (node (lf 160535408869380) (lf 9298276000423524368428) (lf 160535408869380) (lf 160535408869380)) (lf 102158438002440724053245970) (lf 7986667575)) (node (node (lf 11610988683) (lf 927848738104918074) (lf 11610988683) (lf 11610988683)) (node (lf 1351139264859291660) (lf 136355548954736) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 1126020867820241050) (lf 17249050869)) (node (node (lf 10182728842672787832836) (lf 6715317487938654404632) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1107986675685277846) (lf 101165002326036) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 66527500754985) (lf 3359007)) (node (node (lf 14698111123) (lf 6862963506918730334248) (lf 14698111123) (lf 14698111123)) (node (lf 1441222253865271328) (lf 120958627840056) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 16175194347) (lf 3391835))) (node (node (node (lf 13745036271623) (lf 837759151358033948) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875298439) (lf 116560447045686) (lf 127005875298439) (lf 127005875298439)) (lf 51132995624981) (lf 13872528070710259417144)) (node (node (lf 3154239495) (lf 1135020368882270286) (lf 3154239495) (lf 3154239495)) (node (lf 130853629149326) (lf 101164197019656) (lf 130853629149326) (lf 130853629149326)) (lf 1135028616763703452) (lf 2105583)) (node (node (lf 1237015) (lf 8855211858086892765208) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 134151559610406) (lf 12416639129) (lf 12416639129)) (lf 136904835899561) (lf 3391789)) (node (node (lf 14832345243) (lf 7822239234749645635624) (lf 14832345243) (lf 14832345243)) (node (lf 15503843527) (lf 9002956972751445442630) (lf 15503843527) (lf 15503843527)) (lf 132507192107241) (lf 3539313))) (node (node (node (lf 11342520453) (lf 963862690173468712) (lf 11342520453) (lf 11342520453)) (node (lf 128105521160359) (lf 131953878499386) (lf 128105521160359) (lf 128105521160359)) (lf 16577650899) (lf 2056315)) (node (node (lf 1140957193) (lf 6198790635077291409424) (lf 1140957193) (lf 1140957193)) (node (lf 133603213631667) (lf 8560280116893024223240) (lf 133603213631667) (lf 133603213631667)) (lf 1990891) (lf 17249018049)) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (node (lf 9150449853405433495704) (lf 6789203553321033809962) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16040943819) (lf 3359035)) (node (node (lf 221199) (lf 8043735271623384268840) (lf 221199) (lf 221199)) (lf 15772278987) (lf 16577880275) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p28072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a0462248558b8617aa427c5c505b9211e3f286ac902308bc445480f80723082406c22f1951202e1178c84901300b461947ff845e32723fec23118191fe62888c248fef0d4460447ef842e2fa2345c68b18710a76048829c8fcf211c42a47dd909e23523e8c22f18cd0a6e2ba829a8f8b1c042f447c387961f423e0c03318291e4e01a8c1c87f70f341fd43f7879a0fda21fc3cf087d0f661e583d88f231e4c3c8477d8f261df23b6c7930ed9080e3e282028e771f1439d47a58f8a1e923c2c7c50f811c9e3e287268e6b1f1439a40078f0a001a3a7c7850e9d1c8e3c287228e371e1438d47778f0a1dda387c7c30e1d1eae3e187aa8e431f0c39047b18f861ec23edc7dd0fb51da63ee87688ec31f743b047558fba1d523d9c7ef0f651ee63f787b88fcb1ffc3fe47bf8ffe1efa3c0c7ff0f011d7e3ff875e8f9320243e4471390121c4a3dec8090f791ed640487b48eff20243bf477990121de23ecc7d90fc91c7e3f3871e8f531fe43d447c78fee1f1a382c7f70e091ebe3fb87ae8db3203436c480790221b623e6c80f0db11f2e40586d88f93201c36c44eb8f9213aa3e3c7c709d51d0e3e684ea8e7f1f2c27542038e86080a389c73f0405001e38980068e1f1c3c003470b8e16001a382c705000d0fe61e683f887eb0f341fa4441879e110263fc22f18fd279611889e498c70f546444c538a72314a62bc22b18c5306e3038c5697eb144c60d43db87960f6a26bc4d717e90aae11882aa855f08c415742ad84620ab2203c3d3080d11461ea845084cf08bc1334263845e098a134c22f04d10ac611882b088b30f5422c445387aa114a130c22f04c12f9e0768be6860708cc18142b384620aca1f3c3d107cd115e1ea8456992f0f4464b4c71846231c22f6c22f0bd932be2e285ea995b0444655c05104c91cce3f7873299530984133853305bd329e16d80f101d2021a3a0c74104051d4e3f787528f771f143dd477b8fde1dea652c0510421328e2e285e49943018c56f4c9f81d22dae113811096672ccc5b54c9d80a232541324c9b8a6e14bc33e4c998dce0b641084c9780b214e41f34c9581e203b40124c9389f600641324b699296178a22ac3d508a92cce5b48461166532460748c0a991f0864646c1ab039d322e2308bd08e7b1e4c39e4a5b83661a1c21d84a493b702044b2c227034d252e2e085bf0a1121ee0b7833a8fdb1fbc3f6484f909e21ec4a5834b129121ee1ab835113b5213e1ac834f06aa2592423c84f108e0d5c43d484f86b20d5442749f58a5e15aa4b6c04d006e021a4aac6dd0dc21b2a22ac60708a923564b6895488ab04cc22a488b8df230e463e850890ab222c46a835310a9128e0d6843b094527961e985870a1125d6102820b034d25b64b68353069227924b6c9f5069a296a4aac96d12aa0d1c4ba4c898252115a643c0110032021a642cc7d18fd320e01b815d190300540434c7f809a099a63ec5370a661b9a63dc221034d31e61ea812908a930e637c8c3898ef0f5422a4bcf8fa61c663e1871897972f2c20e8bce98eb08bc297826298e7035c1684c718b0e028c1584bcd8ae215d45e64c6f85ba31b62e685c90a111d6e56f80ff162d0a761e685750eb6024414e472d8f861cb2635c4f709f21a6a634c4ef09e21a6a5f7c53917dd319e28b852f0d1131962db80d7059d318e074810e98c31bbc1df47598eb21d1262fc1130e51317634486f70dcd1dbe13a8b8c8cef19a433b86e68537024414d41138fee1dba086c1130412043262dc0eb02152d8e13a826f16c52f7628a851317b931661378b5498af04cc22c4c5587a2014c07a83e698a70cb45f74c51804a2fdc180833e989f1e1c3b1c8090ec51ce63ff87388d131a2c3448508989b08ac625c0e902210996117826497df08bc5f74c498dfe0d9c1e34c4787a208ac088805301d60f9a622c1ad094d2ff607a8bfc98871a4422184be988303a40864c3f80722ffc0124c3d8d0e06cc1c34c3b8d2e30e62df86e6986f1a643734c358a1e08fa1edc529008e0f6a619c26f186308f403387178e8e1fe438b4c2f8b8a17a2616c6f90d9530ae3eb874898531ed4404872e984f00a407f80b2984b1a8c2318616983700c460d4c238ade1652610c0d103ae07841084c1f872208423ebc7e70fad30760f3810701a11c3638687e50c2d306e15e8240983319440bd833e982f17842ef86e6982b1454120472b828619b63a587d90e55198e331866d0dcd304e0b38639031a197c608c7350f8a1fca607c5c30bd130362be8509003e0ac2605c5c505c130260b2863b0656197c3bc88090fd1301e34684be980b025c0684c038cce19d437345ed8a5e09fc199805504cd179e2f386df0bd93006272854697ff049409182108fc31dbc3fb87e097fb173c2164bfb8b9e10c23cec05700491e6e3e1879a8f2b1fdc3ce47078e0e1e523acc7f70eb11e5e3cb879e97f305c410847d18a4a0f623d0c5490e131c243e847738e1a1dca3cbc7090f2d1d6e1fb87118e221d6a3a8c7f90ea11c4638887a08e4b1f74392417982ea05e40124bf782ee05cc012416d82da05ac0124bf58d1a2fce0dd84be97e317a428b85ea97df01641334bed83fe1a0c1c486a917d71dfc40487fa80ef01b403b802497d302bc0814be78dbe0a7e14f82de97cb2c2415e8b7a97c7014402a8210958f00b40198031158d) (q (ReplayFast.packedGroup 6 0x13dc1324e358a16383c69f823c9c5738ac17740b3811a02ca719c1a3032e0842718c525008a0f626d7c6511b5d2b2e018802d159538be28a85f3047e38b61768e2b82261d12714cd3b0e261e1a66cccd9047d353610c8d4c888304842fa84409c4f37bc3e64e258ae2165a711c7910fe9388617787770e85387e10e83be9c3b1bcc32d87f50f220efa70dc6f3077d38662778e1789fe18c270ac3ef050d3726021826f1b91384e15e823c9c231f543a7823a8b2b30ac2ca4e0f8a4a38362eb85469c17019c5e785468f2f14942a343f78f2e0fda704c41d05391e662fd8c768e7f1e6c39f470d8e1a1e62703c35106ae285a702c5f30fb21852701c4a908a13806019818504ea37226ffc045030a01a26fec08b016537ee2c380a3056530d60168c349bf337643fc4df79a7e151a6a0c50f04ee350221fc57507ed047608e85f1087d37d62878d419a8230d26f9c70d0e9537c628a823e8e2f1c5c11e4def81c6080a480c9010696240a6f6c53900b209a26f5cd4b039d0fe6048857507f118463a587d90c2137a62fd86309bcf04cc303830299f3029c67c4de58472378e38f80b294b32a641a88a588edb1db44034de194520d2450d471f8e3e1d226efc0970555377601981410cda08fa6edc2410c2a37663ec874a9baf01341304dd58d061f226e9c7790f0d3746118822f05b9180630286009b9f1a0c3544dcd85f604d42fd8318853f009464a829e9b971b7437285e4813b027404984149b9301a46e3c717047d1e761088dab0f3937160e28699097d370e07280e7004933163f78cc5077d37060d58683070d36fe32783429b7b18fc0b4832a9b530a4c69c4c57845603a462b8da9189936ee0b3863908f136de1b986ff078d344e56f82791729315e11580e918ae025c6db82d50462344c1ad80f1078e1b741cf83ab056214040618db997ee0094179833e9b6f0e7c1d58d249a27344c62b809701d20e7c1d58d25056213dc63f8c4c987f025c1188c3e9b6b132c2648aac9b670d440b28db18c760caa6d7c17b091136b631c865a9b5704c409682109b530b7c16d86df0b9a0f1c1b7835b18fd06e60dc82109aa303cc2e18d509b4f06ec20184c09b4b136c06584189b471b6c349869717e214220abc4db02ae052c0124d57855e171c6ab4da1818a043254fcabf127610cc54f4d9f8b9e03d42174cd781de335a6cec29319f936661c48d990781366e1c48d998f021e226cbc0970ec315f4157475d8b6e0a4c15f875d0ec21d8c3c682cf03f6331a6cacc4f059d364e14982bf0eba1d843b1878d059e1b441e04d918d0e35b2078c0f104b60b826c7c03501a135fe2e78d7e9b1b16141584d8b8d021aa26b7cd6f039d052e0da814b03e936260b382028efb1df44034d8784a634925f6c29317d936161488c9c9b0732541704d8187aa0f4c25e4d7f81ea0b826b6c29318ca35b41c44d7d852631926bdcbfd18e232726bcc405038613026bac3fd1ae935de0b4863f183935d636d86df1ae71304106842c9ae31cf40e84d6f8e761e0a6b6c7810ec935ae01c80d09ad31dfc389838702be0b9419f4d67835a12926b2c20d0981358e12882dd05b61b941078340993b03d464e4d61848614f41464d5f9866021a6aec3fd0825356e10681109ab31ccc3c583be9aaf161c2164cdb8d1a336a6aac3e10855354e39c81d09aa30f842174d4f98e210426a6c3c103a2352e39d878e8ee714f402e83f08e1717a404b85bf055d058e2b385c31a6505860b1816105da1dcc38541b7836a06dc0124d49837a08426a3c1650319351632486e68c0318043734d438b7a0b3a6a0c5491a7f1c243a34d3d8e8a17cc3e34d3b8dde0f0269cc1ab0d060e2269bc57d05590a062e280e90bd60a040884d358dde34c2699c7010bd534c61e08d2f8d5234b63f28788829f053c0a2802485030a046054cbd8df232f2695c293071134a63dc847a9a4f06ec66d41578196055c0fa48d58ace2352692c2db05c217241584d238b4e340a690c20f034d347e1df8d1d8e6a063268dcbf70681346634c84c29a2f17142b385ea9a2b08a41bd83c69a27020c6264d11827a0622687c63f02d211ea686c5a90bcd342e11381089a1305bc19f4d0781ce0442682c5a91a07159c2f3473d8e7a2012680c083021921562b3885499ff03ac0884cfd83661a1c1c44cfb84de040a67cc291059133de0b7834099eb02045b54cf3809a0992678c2af073933be2e180eb181e043c206842c99db0ae45a44ceb8b6617a2674c52f04c9339e66283c099cb059c0c64ce383761302670c20d0215337e0d684cb094f1a042534cdd8146104a66dc3fd09812fd628982bd17ea3366615859699af10040524cd587fa2ff2669c0c5021d2fb634186a917da1fec3b182ce99a30ff4667c1c50d321302666c13d039d332e14882de99930864663c6f507813316393878e998703a416f4cc18ec21e3265fc5ab0c561b2a65ec5a7181d32ee0d681d0997303a46544cb78356074265ac68d098132ce36683c08fbf1e443ef4cb186a60eea39ac7350f1d32a62e282de993b173c16f4c898b7a0b42642c7d90e15319e34084a4988b03140fa4c3987ce0fc2112c225078d30ce024804b0421309628b856a984308a41e34c1d84061f3260ac5c3085d303601a80d11813004c04344eb8fb213aa5f4c51713e923562e185e29117) (ReplayFast.packedGroup 6 0x3d327cbc6e30dbe3e227cac0950126084275cc2d505ae3ae27c9cf771e2e307a7c8c009001603da7c7c581055d3e361f8848f07cd3e2e04f82109f1331f41344f6782da3d9c0124f878a660a3279fc6391e7d3e1601c810c9f07006c0ae4f8188de119c74a4d5b840a356a7bfc2310466233c76888bc9eab081c7aa4f7d87de179a7bdc3571eb53dd60e28f7491e30f546e288f09ef30dbc7584f778b020ab2688c2151a213dd62678c429b0f141c28282fb05f2361c0124f73860a0a3a7b8c6210c113dbe64383f09edb1b940bd8f6b1b5e0f44636822f04660d0a7b5c5c90b9a1b941ea8f2b18da08bc1a14f6985ea3d5a7b3c147034d3d9611782848d9f0d7c3674f63889218227b0c21918c2388c7994f5f881e179a7aec4f909fe1742771c2151dc60efa7adc13d043a13346308ee38f161e3c399873b1dc53d660d58dee9eaf0cfc19e817704c9052e06284db021a043c74e814b03ea00dc6e14f55841e043a7a9c6e30dca0bfc7a5cf4b06853d462d385e69e9f083c0884f4d8a0217427a5c20b07393d261b98eb09e8f15dc2d84f458a620fc27a1c22f04660cf27a0c5811cc13b8e77181889e7f37543418f3d8ff61a9a79dc52b0ad5323e3c7873b191d3ce636f8f349e6f020c1474f3586b63ac273dc5cb1cf53cce375860f0cb53cbe0bd8f2f1b5d3cc60e283b69e5f181c1a1463d8c7a1d0a796c03902b9381e36f86e506ee187433e4de19c0e3782795c23307aa181c284484b9092212c284489d913622742844f2985ea0cfa755c34b1d551b3e17a8d08894b1a1c0d984a48cc308c41178ea88cbb1984367865c9e4f0c4c3044f2585fe1822791c1bb03e93c863418f1f8c1e1a9a78ec0f704213c6e02c83f09e3302040864f1781360aba788c4c30416122239ec73d039d211e375821d108e3c4278ac1671a3d36a66d481ab0f021d02789cef505110e1634183849e230d5c6304e5780ba395a787c55b1e111df6341877c9e1b156c2f34cad99e632b2785c1bb09aa13023f5c7eb0cb53c262d285e69e0f0bc460c4f0582f60d0a781ccf31d9e0fc223cc16908f13ad675a8d249e03086c48b4eff8c7228c277ec30306313bee027842a8efb18fc3be8dbc99a7088c6694a7186ae0d245384c299852063277cc25106ba0a1a77bc4c1097606fc63b447b8c7211ea3f5c7e50fd513ae27586169deb325c1f84ef387e2123464b4eb99d720842778c5251be92f3e0228bcf0f2d3bbe18c82f7076d3bb65ff817c9dd7030c5fb4397872e0842035c02d00d53ba61ee85d09dcf04bc1084847908e1e22608cc1103193b960bd834095b700b456d4e2b843231826fec7bf0f111c7e0188dfd0e3e08f26b8c1ad1ae2362a6e3c02d008607e66e3806683ab17cc71541d387160c620c7c1d303ee07520c5c18f03f2062a771c1fd039d3b8664b8c5505b53b7e05184149dbb1bcc68f4edb86b225ca76cc05504cd3b5e4a989f30692278a68fc21d1a3d3b0e04a8ec29dab07cc2084ed389a61b2a768c1c507393b3e02c82649d8301547604eb581da3ad26e9c6f3043a374a766c21d1d970efc764ce230cbd3ae61068eb905b53b1e31d816518393b16026804b0685038600480e09d8707740684ebf9d7e3aa2760c33304cd3afe1c88d249ba736cc6e983be9d7b0d2c4ac4ebb8fd21fd43bc8791065607e41df4eb98722027c6924eb786a20d644de4eb5812e0b6a759c9bd139a0d444a34109841e04225e7cbcf00cd3ac611583c69d5f006c0684ead89b21b2a755c63b0cbd393e727865e9d5303a416d454785aa17420a1c0e90446044205ac5270a8d00160a1800501693a9e08d8e70836b06d409a4cc5843e331214fcdd1053d368e3718da298a314146284e69806239a2706c50b1c193a3e2958e8e9c2700c47094ea5806608fa707c50b1c1d32fe26c8cbe9963086c65844a38992128a751c701078d3a260bb8e889b4f13546d34d3b843234ea66dc4d319b5349e26a8d269b2f0b146cb4ea181d6305274fc36f076d3a76102820d021d3a6e20080ef08553a66295852d0dcd3a5e04b809305bd3a5637286e30c12252a748c6911d213a4e105820703e93a460dd844909aa12fa747c5770a2e1422746c4db09aa115a745c05304213a2612b83409d0f038c2de84229d0b088c07382109d07046c3954e8181d6084273fc21d031139f610c821f043a23f273dc5c70a1139e62fe86309cef025c1584e758dbe1b8c365437d8dfe0df265bc219196d39ce1a58349130539c62f982ec9cdf07b404b82c11ad539b60e5872b80661cac11f4e6b88de137a734c2bd1c691ed63da87e88eb31f043ac829a9bff00ac6ff4df79bee08fa733c1ed1ad539961b084989cc7376411f4c3584f230d2730c097055d202602188089cbf04841774e4d883a393272ec657153d396e2be82b09cb31cbc0c64e5787ae0fc272ac57d0b61394e28780310481394632c8e4f8fda1f2a726c0470a520f62609c3591825392e27f84589c93028c2c3840681c3004c06840dd81ba03843824e4786261b2a722c33f06820bd4721c2590a1139064a1897f099626126a1c0e31a85365607185bd1b2938fe37a83bc80d71c5c0354e3d8252114a60dc3d5183534c637786811a610df6114837d078d38ee117828698bf046c2f9814118be0bba670c20519c11ec63d887749c731a3425d4e37855e))) (q (q (ReplayFast.packedGroup 6 0x3ca418886cb204a102c5b98b39174a2e9c5e682b90b2e1f02579c5a708db031c2364ad58dc61b9429982671dd23f246364ad38dc61b94012900318d91dbe3b78ad304ee09b456a4ad395a62bca3b7c27516c911b67da86c708da349480580c50172030c7da840b0ede03e46e3476f8ada03e437285331e363c0c2b5867b092e40947a78f7120120b2c774803d15c21dbc0fc4f718616057419f801504cd3c0e29983f11ee23c0a7dacd250ada1b8c36f86e50d96391c1d7830d062e189c7da4b6584f209bc5b24bd98a1e144c5ec501b81d232b2774c53304c934966928ee895a709c45694f4584e237d2774cd5b1e9e044474080e91e9a3d12692d01b081a15dc07c82271a4a3d347a28fb907d2371c31786271dd140a62358fbe9b8f2b848128dc716a93d162bb8f5d0ba23f047478f449a4b082405c8d24a03702e478d853308da15b407c901b1d9e3dc62e78f70a03714cc1f8856b0c4e19ec80d50279e563efc18c501ba04a406c57050258a2a2e9a80dc76f20353dc6299822f0dc61b941e88ee117de31b423e82f51ee111b61d9846ca0472f0c2308bbc959f2b3c57e846115ed371e1378dc6a03f175c5744fb59e9e276c19f8f9f8fba2e32236c6df0dc618b42d586cb076a401c80f8f9f0aba1b942388f4f1f6a089c2369021891212627cfd01f0b561b7c371862d0d9640847cf840b1f71408627783a91cee1b7c371862d0d960b2c2059008a03f16ac1f49006a0132e945ce8ba716e6402459c446d807211b47df5017a03e405c573501f84f209bc5ad501d84ee2b9a80dc1f9008a2e6a80ccba708c22e7a80bc27904e22b4280ac5f10c2d3bf65cb8b5315be09bc77e501386aa30c27ffcb531ffb09bc56f4fe195a209b456f4fd58a8a388a7dbc27903f13ed67a78d5b02223a040748f9e9f4318b47d048118dc61b9464988109f4318844a54f8f8b020ea41564efd80863bf22b6c3b30ad93c6e16a8f8e9dfb144c0fcc02d03f1361e1198fb68adb020c2b6810c994b2c640458b728adb020c2b64adb808a010c5ab456d818602e47fe856d0cc203a456d85691ffa02e4061856d0cc203a456d83e920161b946ad8f4f16d612642b0848907aa3ffa56dc5c9200e361a2b6cfa1018602e40628ffd20161b8c36f86e51e823c6c2b6822f04fe3ed456d85650c4e1b2c1d4840b1e9a356c7dc8fb31eba3e5c6528015044e057477e4adb845e02e40618ffd1e3609fc7da8fa1018a402c37186df0dca159c2b08f4d1ab63d3c7d98f97194a0054113815d0932122456d86cb082218847f04adb89a6403430384568adb3ff478d8fa104d61a741428e470816159c1f48ba51f7217442b685130b2e403c11d82b915b5165e3a487d71f52165a78dc289051e0d7478d8f969bcb181c7ea408b81160adc6f2501180662b3a807c513047d40363638318a0171b8c36f8ead8c5e3ab2804c2b90eb1401e316851ca00b2de415c8bb89f530ae45b949a193423ea26f0cde112b5391e37186df1c8d40063bf8d9c9d7b06ac6a649459bc23af44b0493f927e2512711c6f31c460efa7f1cdab08a524fe1ab893e9ce739cc7f1835712d134961d48d249ffb3ff407486610b5616bc2d386df1ef215dc2c585b3010604340888d5b1e9e02e406182131b0e14f47ff900111a53ffe636862107523494129827f1ffd361e2e785cd0dc61b941f883d118da18846c383a90c1239dc23e8ee0a00736ac30450019fd223d27ffc6e30dca31b40128d870c1204a46e64ffd8b4e15dc0418ffd1f4217427fec6e50aee169c7a685ab01063d3c722810d081a03ac21583e11f2e0fa41444f9b8c723e6a7fdcb1f0cae2c8a7fcc11b1c5d3fde093815c9feb08bc1454ff38a6614227f8c0311be93fbe37a85dc9fdb1b7c3728feb8c4e19f27f4c6f50bba1f7c6634fe79f7e1822774c3f11dd21262775c0b91dd539161ae8f431c89390e1ae8f4302f63b947948e428e3f0adc38f4fe5898211624d0c21d0432250a39ec68303561aa639e86a8928b26841a489449fc739cc5364ee98a623ba27d8c08505190ace2c082b31f62026c1084fe18afe1422711ce230cb936b62d48fa6849f011c1274c1182ce30446d64ccd899a33327efc63918393f761ee84889f8f1bcc7e34fdb851e0ccc1444fd99c4636b27dbc12b004932967db8ca504d13f5e0f3822c9fab04cc22b4fd382a231ea7e8c4df08213f3e3e4869f0cb13f3631d834b186124067e6890106ae0d444914fcd925e241c1a489248e2f1c5c0344fcb878e081c1a04fc985ea182272fc5f31cbd3c4637186e51e2124fe4a0834b127d3f1e3758a96825704ac7734fc58dea0efa7e1c33f04fa0d0a7d8c09f1f613f0627e85030ba13d361e88f4c9f7f04a40ae4fbd88fa0fc27ddc53107cd3d361e98f4d1f7303ac2154ecb8de62a4a618c6f31d95016e073805a94e300541f34973805a30c24b5c96b069625ca52cca7114b13b363798ecc9f6f01547cb4fb587a21b941428fb300b23e5a533c6390c76299a7d9ce891b713ec62c082b28213081c0844faf81ce05dc02d4f9f89da3e7a7d6c0170026002412b8bf700b53eae7448c509e9f081c7a74fa992e208544d34fa784620b227d2c375051d3e8e063810c9f4314ac29982889f3f13bc2e84f9d8dde2b0a7cdc63b14c918ae3158e749f331b8c37285050c12111c0124f4d89f6) (ReplayFast.packedGroup 6 0x42560df8024a127100c269859f0821316e1118c5a9a5f34bc1df5091885210ac372820f09113596214842b0dc6359268cc1c51a31423e26984baa11b1a4434a8508a117170c2165089881a0432843c0eb085d4216007802102b93e0e0058f82a10714b432485088f5315e42bd84ba8b2715ec28444e589ca164a3cfc7a90f3d420600a815c85d717cc175507f8132009283ec093013210b283dc0670e361eb283cc2771d4904a609480248beb17d41764f779eee37ec2164c138436018c60945598ab2153c284507797c609a26f9cdf3047d36361c98d8ca0e31714605907105b9376e28a8dda9adf06ac6b78d38a0eb004c0768267181517fe30185ff0dcd41ce32486e70c061222838c0ed056141be297826697d72fac1c4506d8bf217dc3734fd98de63f641df506b8292055464a50698dfa30ba644c0e31911419e2de824518e541960e787390f120eea320c6430c821422831c5671a65418637f83730449417e31c865e88f7059c23d505d8dfe3ac239ac7351f89416e2a9855d0d11416637b86caa0af0f746cf4ca5889e130a4c8c99104ee329282ac57b080d414e29a86e6a0a337440128c95009a0b82827c22f05c5413610f83c0a09716f43b682d0a09305bc0d35047806608fc336c66d027d411610f8e229b9b14146e64ce7843e339c0814dcd8a0e37340124e178a36385c2d850438bf61142820ceb5174140fe27684f70b6126464c88b94a067131c3078bd6a04f085c0578d70a01715e42d850078dc61b6c2f250038aa2156c3444d998dc61b6c2f441fb85261bd42db9003059e07ec0ff8d98a0071d943b187810f0e0e240fb8cc69fe715947f6c6fd0bd53ed628b84f70af219dc2b54f8f85aa3afa7b6cab91582132c4da4f4d94162844265898e8a8f16042a34f2f8b162f72765c6f11d953ca63258f289e1b19447974e138a26384a367c64b0d9d3b963288ee49d9f14e47674da78d2a369a3cec3d10f3905860b28160994b09b45ad4ad58d8a0c624c8c27116a51f9e7aa83408adb0d4c1aa897c88db2b5423689911eda02041d7856d0dca2e343ee87e71e863c341a04ad588da01bc040856d194a15b4236806f1e9a0fbc4c88f6d00f202041d786e30dbe1b2c1da8ee90b9214cc1179007171a1f9c56a8467204d3d3623689911e9a3db61f78fec9e9b11b47a6856d0aee02044c883af0dca3d5436484130b560f4c7b687dd1e863fca7b6c99117193d36236856d00f201bc0408991075e1b9405c8b8d0fba1f9c7a18db893233d344c88f7d08d93d362d389909dfb2e6c20e8b9c97cb3bf45f282b71641391e1388b5c95eb12b40e34991876611b41f78af50b9e26447c7846d1c8e0fac7dc840b17462e942eb8efd14712c3e15e82b9161d2bd61d983b515e9329631386e30dbe32944054af588da0fbc2b686e30dbe2bd41b0880b1e9a2e8c2eb902b14193d364c88ba495eb11b40408af51e9a0ebc7e0856d08da3afc1bf90331e1b3bac7aa4af5932211b41f7900707d601e403780811c8e13141a2856d0dca315c1bf8305201612647868fb51eda11341178af507aa009405c8ba51dfa257451c8993144a400c516503d8326084281acc71082540ae1388b54a033063439a83ba9d7f01347744ca7814212dc0e34991875e2642595c4611655329681a8ee8932311b40d2856d0dca32944c88627205526462d7899095a7406459c4991994e3afc2498ad3132140de58f8271160d26461d486c9076a0c447bb8990994f32942368ad300f206942b685af194e0ea463886c908253afe652846d15a63d540d2856d206532962368ad31eaa3a7403783ef0ada03e437186df0dca202c774836105aa326411185af0d920c445d08b1900622dcc5d18b39194a0adc0e589970a8a26524c8cba11d6a2ce45b98b19056e072c4c84eb59672118c5d34ad38ada11b40828107075e01bc1f58ad307de06943718eb5091a124c1b08ebf041605f409686c9076a12fc81b4ebf876611b408381051d6a124c246856d075e01bc1f58ad307de1b8c75f86c9076a10347dc8f5d1dee40de5d0903720772d5481cc271174540de4c78a010992282a75fc46d020e3e540828ebf04213ad62b6846d020a041c1d7806f07d62b4c0d286e506fe40ac1d49033041605cc0bd8499076611b408286e31d6a10347dc8f5d0d920c447f2847495a700d40d286e30dbe08bc40585331d823ba41968f9506c22b4a81ac62d0c4218bc7b6849895a71b2436283110b562b4c1ea84751f6940ce819837e93070d544c150338dca40c6182834295e72bcc1a3835514d940be2998262a05b05940b38a64a05718bc1848f0c9fe70d047948ff2a013056c01d50038dea3b8a7dac37f1ee336bc24c4f0d86fe3c1424c45478a66151a781c50f008a07e2771c13d1dc52e064e089cd069626f25b3c9c1128e0d5c4e64af585aa3e3a56bcaf504ea09b456b4af595ea09bc5b34b27964e0adc5c04efd85722f926e3cbb904f22ba2692c47d02692bce54a834f14ad276e4f889e10696283a21fc091087d20466d58c7688db11b408645978cf60fc2236c0c708da2bcc2f385630ada3d3c1d780f90dca165c4088efd06821f744ed83171b8d2f361aa834f142d2d9613a8ad09023165c57980f91c8e1b1c6e345978ada11b45798f0d1e9e179c2e28f410d3a1b8c36f86e5045e20446498c751f42)) (q (ReplayFast.packedGroup 6 0x3f12675c6f306ae3b8a445c8ef111623dc09c85a70d0e1be41c083d30822105426284dd014e44fc37991550e6e33ac3e4488b91ea23bc89b88f701660f441ea8687027223948a887cd0db21e143b4888b1a2222e46d788e90876359c6c04d11a26e454447b81390f9a1eec3e4872f0166239468a88e91b02123c429835102ca34426c0c86911b6453c219883c9a2b10ec23c488b8a0a13cc28084fb07a20f4c1ea912f229a22b441e8c65052622742d79091082223a42628a5a908f0f448a440b3816623da3e1c46d21d51c7637d8d14816702cc24588e88167125405988528e1b0d5c76e465b82ce3b72059c0b30e3a1ccc3c5865b0e1a1bcc70f47738de60d5c1df471d816618bc0b383d50cb61c3473f813722411c3689f80b28cb70d5c89f449f8a1a1c343e143c996e20ae45cb40dd96e20adc58b40b3892a02cc43480dd11de134489440dd90a623dc059886901ba23d438e813902b223ec375913d07a60f5426d84750c16104c1e480c5107a37ac10d848b11d2196c3f987bb0406127c6dd471d868a0d5c46982258e0208921e4c3d30822162c423914081bb02cc43485d309b6037209cc3d107aa18e431d913a81bb02cc434815911ea454447d88f70dd6214c1ea912908ea122c477860b11d21a0431c87cb0fda455c32d40b391f6214c47b8773107a02cc456914d11b6038c2de8ec681671dcc41e86eb042a44f41e483d107a60f54897836511b60d5c7ef8edd0f161e3c3c3878900ba1ccc39d87850efe1f9473f8139027644cc47a91511d8e07fc06e871d016623bc68c84cf0976231c6c086e11baa082c244863911d102ce265888b1b1607442c880b2a26707241e983d519720a440868d39014e231c68c9133197623ba3b9d13d07a237ac76386d722a223d48a588db0b7a22b41b283571d9a1dcc76e4fdf86ae38aa763c6eb042a44f41e883d307aa3b1c47784cf1b0212ec0d4820b0dc219fc2448fdf11d13b1e3758215227a0f441ea8681035a080c76387cd117218e489c4deb81b2035c6f54b7b852616445bd4e278b7a389a8abc357228145564348cb7118d05a60b48712a2a7346446351518b6a16dc6f5c8db225e22b23d1cdeb20991dc61378adc839f08640d681ce8ea31a0437786a68a5302bc6a643fb8c8e0cf2127c31d0bea1dc43a8824e800f001c3d183fa849f14a4127514fa11e007c26e80c51bc145361e883d31f71452e1e883d322550d961b28c5711a544ce89988faa293020c1f8514781a22f921b2c36511a60eb44345141875a234a887c33504cd0d9646983ab228108a6114836502de443c19f51458dca0b728a0d1410a0a13cc28084fb1139450e11483711d4545060e4801f0022034441e912f07a20f4c05788db163a107458d513f875e234a89ec3d107aa05940b3913b917244e66d788e8a26f23dc37888f4a26b122c329513390d2132c477513190d2133447247158e0a1c54034508f87a60f54346908ea25f173c1e883d301ea10c2896c56307e144ae2e18428a25306ec6c04bfb81ea2fea79ec2f121650d9e1b38647067e081c6244c9b8c8e0cf464d8f568f7b1ef479e51278c061142892cbef1afd06e611081b89e4708847915123801a002c0ef81c6a243136423a511f8dce12d422b511d8a36443222bc5ff08ad446e0508406a23312d423a51178aee15e437351159f2a3c72889c5ad0b421422888c4df1bc135261698d491cb5443e36e83c6a21b31b4284857d05bd0e5e19b8396a217146c2fd90a2a2131b6c3045107836e088c108810f016e2fda882c4a909bd440e2bb857d198544066c683c50dcd0a9e15385c9198543fe2fd84568c37186c3128508a1fb082416f50fb89be106287cc647068543de37e90a4a1eb0e9c60250f18afa43c2489c9150696244a879c6dd0dca17aa878ce5b055a026c17050ef8afa0b142d84c2982ce30a423d50ed8b863eea875c0e905c143a6075908aa1cf15f41628e76a1cb1bf42b18cae9947169c37c8ca2a1c705bc76c4f058ca23c127bbc4a91bc939c61338c7500a20b7a6b8c4cb1ae11f1e15580ef1eed093608985f302361f1c382824d1ce1438627f8456a1bf08a40d283c6a1bb1be486dc5a7185d43660748cd2a1af103426050d58c020c0a4c3ca59130d04a601b8128a1a72aa454d84331265434637781ad09963532867c64b05ea0d0a6cdccc90356366a866c75f0ec90e1e3698386a19740fc6124cef845633ba864c04d1019431e3808eb0a18b020c7d150c3a05e31d42f550c18556026c7c550bf86b63b927fec26d1ff92d965b28b52a17b12ac2284b3fa0462cfa85dcde51b5d35662a2827a8317062c10e8d588beb04842fa50b98a1e08ea2afc6e51d7e0d022aac5550abe1422776ceed042137862099055083125164a28de09db70d5476d4a99930e0d4c54c50b789ee13bc2b550b589fa13d42b5504f8462413a773c1731dce42ce323833ea1630bcc19d50af8a261654709494587722512856c21d043e241280ac347048a2d4a731c5151cc64052855c4c714b5359e2648d66a153081c1e347bf8f7e1eda853c5cd0dcd42964a585eaa12b070c84a507f806a41fa696cd2d0d49428e37e86f90c6134b669683c0a14315145d1509f87fa0f746b24d7387fa35ca7b0c34b1ec142761fe8410a1371464318459387a6146c2c9509987be172c84bc3fd0851) (ReplayFast.packedGroup 6 0x22a60ac81f4914f0eb444948a583663642445c0eb08592216119822f02ca059c4398f0510fd2146119822f1e0a239c0af816706760d7c428487d989e0b4243ac8bd035621820fbc6830dde373c0fb8d3490d3219c26588ec90a719fc34086831efd20f63c387630f1e035c10f8c73064f0c9c10148318992073a416c6ef209a34ec413480590be02bc41947df856a0074118800f228d1cd6454822f0462213c39a47c18dde413239ac8a90cc223cc41d88a90e6a1efe21988d88f7b3fbc3ef8e3e8f6b23b443384c911c11d4605790d08e6b03d42e7904e8d5b1efc52d46ab8c7e222a322c1511e45190e2658750870f1bb42c886a486530e1c1944023838a008a2cbc6ad0d9a1aaa282c2fd0739140663290cd057d13ee82f87b508f513ce332866f0dcd0f563e080330cd90f46321853a86cb004434986970ab1063626484cd157902ce10c82171259008e11982310d320e7200fc219042e20d200cce7d0775004601188d3002202cc24984970032007c28284f30a0213ec44e8853227a239410e8fc50f161ccc73f813d076221a2011c0110a0a13cc28084fb07562272008c3650032007c059818d00220dcc1b088d31172087439a8644802302cc00c82b50ba6007c27985010022189c2d888fb0b222f02008c18d0166124c472836502fe006400f802300220f5459f902302ba418446986f503150636059849311ca0d9489e817f0032007c011801107aa0f440c68671167e408c0ae906111a6124610e87351cfd06361e8818d110a017424843d1816601741e885968923007c68943658f7a214a0c6c18d016500660598019031b0ddc00f8b8c80332014442882d06ca23d400c88d3107a02cc37e8f488033006427d826707a212447508c91117222b4122818c8c8b007c6a344918166158c1e887bd1edd063600f80b307a20f5446d8c890ece1ccc3bd8dbd11d21244322848910a6057c10e818c900b03e440287bd190d20b602e8805906223d237fc78d07750d96059836106ca23d21b3c2c11b190d961b280b321ca158c649899111090d961b287bd11ea0d9c40280b286cf20f4416821f003e0174429913d20310d9605988d30dfe0d941b38c93215204e21b3c3670ad202ca1b3c28f0166234c37f864707de19f4186836690df18fc68a482d81660f44416401f803e1ef624b80b2803f007c42943d3814e0b2200fc86f0166007c1a2905d0f7a02cc1e888d3105a0f4a437c86f016615a443a836506a6221243ac01f0f7a02cc1a28c931e9e04e2437c7bd07a20fc2418c0b307a244b23dec01f068a02cc82e88d306a6020c44244318dee3faa1e9c34906a621d200fc7bd086205fc00f83ef01660d141e883d31062191c437842b0852083c36f90b3061a19f2437c83d02fe321c46d84331a0a23d2418cc87003213ec1348286886305fc64383ef06ca0d2477c88b8803f10c40bf8345003e140415887bd190e20c41b28d63069222e2432c0af108f0a4c58448318862007c28082b10a0a13cc27d8b73113a231c14988ac8f7b02cc1e887bd105b15a41f847bd910a05fc1a2826b06a6321c1b28c9308cb3ff45b2443188ca0d2445c843108ca0d1410e80b307523cf40af83d507a6346447788fb094e0e9c43444a7835a38a2218c46506a60d241a280b3086244bc25380d9116621f412882f107f5129e232834906a602cc2538875106215a442344a788ca0d241a98431068a02cc17883fb04a22212218c345094e1ef406980b3003e14041e883d301ae03644538f3d05e210c2402c565108d1ef625380d3068a02cc00f850107a20f4c402882d1e7a0bc43de8431841610c437183a519e120168a688ad0f7b038c46d44a7914a035c0718831229a22ca09cc647068102ce09c88c7075202ca24ec3a709bd10ee6848498816702cc21d88e488cb0e7c469443b893a129c26a88f708ca141427980b30c620f545e983d307a22f2c477843b11b60f441e983d5212223a2253c49d22520e9c45f449d894e141427980b30c6223dc1e883d307aa1ef440288bf093a183c43788f109922f445e3843b083a23ac84888de893b0f545eb8bd3093a219426688f0917f141427980b30c6204e447b88cb2066230a402c50509e602cc318813911ee0f441e983d51a32359446588bf1003183c5e547bd816604e41e983d522a6137a253c50509e602cc31883d3176623dc232c60f11f510861aa8fd4883f11b42f441398272119443441f783ee2faa09cc8050166107c89488e511de131c09c441f8166239426284d50273201447b880108421a0c09c88ef117206cc3de84a717be23d48a588db083e1bac34187c90ff63c825efc1390dd645443e587ed091e3ccc1a888528f7b183c37586830f792006210880511ee2004474813911de22e4445cd150f7e42aa210c0b311ca0f441ea8daf11ee201437586830a0a13cc059888b0c620f4c30788e9027223bc855843b0f0a2f845ef87cd0842454446d914b11e9201644588fa88cb222c47d81c9016644c4232880181662392232c1c90a0a13cc059888b0c62008c00883d508ca0574569446581661414279888b0c6223dc23286eb0d06183c35388050f2220041a283711c56234a400c60f0dd61a0c35387fb0f671dfc6e082e50631119634188f70dd6183c35388010f6604dc2324d818a8a30c2445d08f1115359e1ab8d11843a)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb446244178b6e16445f641b1803a003c068869d070a13d428184c510d20ff46ba841710aa16c2056c05f0d3a0e140d88501015a0edc0118868815b0e9c26287351042226c46888c5015a087c37783c11aea1e1c80088ec8a03017c0d883850a021b3401184d51aea349c33f87df0f7e224a3efc385043e34d42c58c0e8f7f1cd411888bd05262e0a366c8d111da087c37783c10f0e1dfc39a850709ea140c27e83a7118a367444e4501870a219c34e83b7004608cc11885010d9a19fc4298681073a22640d485288a031a741db81af11a2178c11982310dde34d4294858b03520e7436d88d483631a7427a8503046216c40d78be50fbe029c47987350b2222b428041af8a0e13d428184fd113905a63418061835635b202fc16900c2017c446416982d221c439a8233045e08c40bf881f10e606bc42c83a702a221dc1498b3516922dbc08d831d208e2dc428a831316f906be40f887300c222340b4887110521cd4119801d045e08c400781c9015e03443df839f06e221dc1498b0b160a0c74586406182d221c44148735003a08c400783a9076a21dc068886510b1017e41488450436221400b800f010e05a4438873501ae205c118884910b20eb41d3887910ee1f04149878f0f122b64101875f01fe017c03081b1035e0afc387874d201d2126414821b110a05a4438873501ae02bc3df839f1b5221da3dfc1c90d3a21e41db90d1004622020b4c7351052035c1d883b307560e9442c888d10f221dc00f8d3b03561e1c0b48845110a1c4a0b4c81f091e21cc0b4887e8f031cd44148245105d058e0b18384864f0c9c40347658d1a3b4a3a8c233045e223c43d88488d4b212403188708bc7085c43345bd87fa105a1c2c3850f7e23ca1c2cfab070a0ea41d983b511b2226c46288d11076087c39a8d9505261b346a187650f0234ac0d58866870b3eac2de83a7076223e43a888d8815b1cd414980d70f821e1c3b182cf0b7216ec2d9877f070a1e243f286830dde087c13585670bc6162c6c986a5015a145469e8df08ea320ec468889b118a087c3778d948b7b219c47c883b1f561d444318023074a16f43c7882d1f5623422dec2170e7616f444988cf015e132c65d45bd8b7a02bc86888ec90c734141db475191b2219c3a888f8831704f40c547519076085c3a883a511a21cd4416878f0f0e1d8c46288830356419c6f7885190a222da3a8c83b003a003c068889b0ea20edc0118867003a140c203873501ae08cc00b822f09fa08c410b80af16122c545838b1d083a2c6c1f38f05057609141918879111a129c4404751876e008c44a886311ba23343a888d69f570eac00e83ad001e03441cf883b0e6a08c444d88c510ca219a6cac735052636541e04fa19122008c44c483d876623e22dec3b700461cd406b84f50a06226442d88a3112a224c34081ad042e34ec2de86ef094e1e1c0af87c90c6620f4722888e8f7f1efc41d4c4589aa06ec6224f998a2e16c2745c0571d153e4e2ae85530a113e0626590269eff06dc0fa4f6f8146161c1574c458446311275dc0f3004932ae1ce821105a632aa39fc433122d0f6639f83d8917f1bcc45f834b0c763aea7b3cdc5081634622a6c6e50dbe19f22a5c0b9021513862a684e10a9514c629890528d5b1ab44374011802243da79ec01122193c8600891069e07004488e461b8022186a775c0112225360e0088d8282530044094455580221552770c01120fd3b76008908c9d9b00448414b6980222da2763c01121293ae600890a49d57004482841b7802206da74ac01120b5190600886409d1f00448354d1b8022346a73fc0112005156600885589b0f00446c34e7d80223e8273dc0111dd539160088e449c8700447214e2d80223eb2714c0111f6538860088f669c3f004473d4deb80223e020a5c0110295374e0088e949b870044747429f80220a7a6dcc0111b85368e0088db8829f00440a741578022055a61fc011187d31b60088c6c9b2300446d147ff80221ffa4a5c011129531be0088c6e8fa300443e84c5d80223172344c0110d112fde0088bf682db00440b64179802205e203bc01100ed009600880248a13004428443298f161e1c3bd877f0651362e74e80a49ac740e41178b5496f308bc1188b7904e22d226a3c0330be6376a68ac11b0be638b2678c3af1145215e42583b31176207c42b484b8a0e13d428184fd111e207c42543fb846608bc1b083fa903f08cc117835f10f50aee39a8293115e207c1d38023073e217445a82bb116133be3ba87ab0869207e45783a91175207608d85f31c41205640a881d21a2207a652c735059608cc11784fd0462329215dc2190996434415d8d30999b087480c4ca586763d5c10586e107393256782849899270dfc3ee80dc9913136c20c48b391661052643c4bf1bc1314637185ea97d708cc11790f897c3087c1df4bdf8e0233ba5e8ceb911cd236e28388da9197141c4654505837a14125e5c3611e79180e30190bc978f1c04617493f8a1e41e247dc21f1f8923de0b990b091eb06fc6524367812e0d9a478c01105961cd464a48ef8a0e3e62045c031011523ae1dc893e91d3085466648e78b023e4a472c2c11e81237e1ab8ecc91b7192c7d548d38dde3c82465c64b18a1231e13c8f0291870d246e948bf8de63aaa45ccc9d1dc122ce20c84d5080d22b614983a71189) (ReplayFast.packedGroup 6 0x17c15d411f81b602c405680070e6a00741178231001e047c06881ed074e2cc44268245103e0aea08fcb07160209b418880dc8207036c05880ad000e00741178231001e040c1d380d1160e2c8c136831301b9040e39a822f117a213440f88af202a09141898b5e81bf046c0038735003a08bc00785f305de1dd43bb872d01be03440e48235027d037e5838237048e1d0a011c81b1046008c1d3881481b702c405680070e6a20ec1358233002e08bc118800f02fe018c0438ad915ba2b4414a8465046e0ae415b824706260c445748ac915d62b34206881d079a2b8a058c0ad0e6a20ec06b801f070a106c11982311032228c4488fa1074e0e7c42d85e31126434426581ad0dde20b425380a901561e8c3c787890f0a1f9466f8c670c860a7423085f116de058462f40ad800e1cd441d801f04d600741178231001e0e0405880ad03920edc068886501b60174352837108c9036e1188735000e20ec056801d0162003c0e480d110ca007c1c083b704d6005c11780db048a2b44043837106fa2d4c1a788a081b708c439a8007107602b400e80b1001e07240688865003e0e041db826b002e08bc425888f02fe0d6c0438fe0815b02c40038735107609ac00b822f0462003c06d80ad01be0a4c5a48ad9048a09b40438b71103e0dc445840df82c6216a056c007107602c406d873501ae087c06f80a702061c94393878d059e1f0405640db80ba018c1378735046608bc1188b4916a22d9414983130622036c42540df8162007c1c083b9076e001c39a826b0466005c1178231001e037c5a48b5115a20a4c043817f02a2212c598901505ce0c4c1ea8b5e81bf001c39a82451076087c058801f04d608cc00b8231001e09b41dd878f0f0e1dfc08f808715b22b74149838301bd047e1c083b9076e1cd4118817f103e054442588bb05262c3c6ce81f7116a131479140b1800e1cd441d80d7003e0ad41d583b10bc602c44368861105a1e3c3c387270ec6047c08180a71f4e162c2d4886b0b6e3fa413882d0823f1cd4119822f00c6210c40f885d202a0914189831116a2036e5af8b3105ce0f52058c0b107562342058c83b07560ec42f180070e6a02c47d3858b1ac614f42d488f30b6e3fa2058c83b07560ec42f1801f11f2029c0d580070e6a20ec06b86ef105a35343c78787099a1cec393877f0e2607340818d391b82047c015804100c60a5c0a0872910421c1200fc3b3003e001c1358735002e08bc118800f07520ed442d885f05262d24122826f01b6217202fc81f010d007e003801d045e003c0e483b3075e0ea4068801f00be06ac43a8833112220140588b070e4a09b437f405f800e09ac39a8017045e08c400783b30752017c415883305262d243c0826f01b7207c0438ad880bf1a741d983af0752017c393801d0392003c06880070e6a08bc11880d70162219406d83b30d3a02b43c387630e6a035c11780df059a31cc14c85b717ea227c2d38b5c81bf1cd406b8233045e0914425888f1e0a362444b40db99f62c1a058c73501ae00740e4800f01a2001c1178891100a1fbc1378b0680bf00740e4800f01a2001c39a822f0f1e017c06b80ad015e0c9c58388bd04da0eea056c1af19620eec1a3885680bf1e3c3c18735105620d402f8832800f1cd405681b110820ebc1d483b5076620d44198827105608640d580070f061e3c02fccb31a55001e0d880ad10820ea44198233045e1cec3dd805f000e0b9c090882f1e0a207c1fd8837104a36ec41f405f836202b442083b310561cd41d48833052608cc1188b6e800f06c40568841076620ac1da8827046208cc409801d001e03441d7883504321cd41d48833052606ac18f80df01b6001c02f80b10e1e1dd43828745045e0af46f8823f09c60bb41908b27063a2d3a190c1b1015a21041d9882b0e6a0ea4419829304621b145be405f9616073409b803302362b543828b110e8a403a003c735063e036c06f8201036202b442083af076620ac1da8827075220cc0d58293106a086400e800f01a2204c02f8231068a0c4c1ae83bb105e1e24194875f05ce0ba400381d1039a2c4c15f8033190a1fe2003c1b1015a21041d48833076620ac1da882703561cd41d7883504320d141dd87870efe34ac3428d9d1072017c1ae882f063e080419482e701b6037c1498813070a106c11880b1000e0ff45ba431f836202b442083af076620ac1da8827075220cc0d588350432017c193831f06ea0d74412882f02ca080a18fc1b1015a21041da8827075220cc0d583af076620ac1938735052620d410c8233045e08c4280882f063e2d2c5bf832104050c7e117823104060c8c18f8b4c8a0306c40568841076a209c1d4883303560ebc1d9882b064e20d410c8233045e0cec0af8202836314040d883b510cd0b3e14980d70ed61e3c16741b18362226c28083a9118a02bc0d88501076a007400780d10e6a08c442345e3843e085c4304501815a23e2167c2cf0da24132193c73505261dac3c182cf0daa34aa0d8c0ad107906be678889282c70ec445340ad9076017c0568d0511e602b41d288c5015a058c1d885e3035e1e3c66388d0835f0ec42f187350b6e035c4688cc710fa0ec42f186830dda1cd42db80d7198e1e4443381ab04060c9c4284163875602b602f80ad075a058c0d8839f035e1bb447941af835e23cc39a85b70b22)) (q (ReplayFast.packedGroup 6 0x14246dc801f026932ae4f48683142132165b580e701ca310c3684c3b985e3d3c36e86f918752c2e06285a7076e145c2a88bb70af201bc5854c698c020c62633c6f10cbd317e3758ac080ef04145ff80768d2f0e74349869698a314bc83b4c4382a6388261dc33f183f0bc41db4bf985aa0a125fac0e502ad2fb6182831102692f5637388af987622ba5dbc0c30af2140a3f0c7e10ff12ea660f90c089671d8442980e504210e561ca84b322452e0e88b85b094d70d445354b7f8d323b425bac4150832100c26f45e58df217922f1c4ff09ee178a06dc7610afa3c5c06d40ad806a3b0c0564b658b56167c43548b59b2e140e05c80c5004a0edc0de88b489eb140c27a85b0969f082c1078f551e42365c5a74859802621625a8c5ff18ed2d3e1ce83b6969b10042164b4b8bce04346ad8d970b4e2d245a58f7307392d2e1db8e9f218d2d2636d8c50968f311434d4b4386c60a3a5a0cbe304c12cc65838288963b088c0fa4b1b8e061b9a589c6e1071e0d0a588cc7d20ed14164f38504961f18ec7b04b0b9ab60e72583cded07e1224635c8890960308245804b0586ba0a3a580cf1709ee41da571c4d518d1296643586e693cf1b841c7833e930f0bc4655496b86c2017c33e42dd85ba0b7c02888c491f7014413340c1818220ca476c8ed07e123ce818834091db12347dd48dd8c8e0d8421848d999a60eda46bc2cb0e6a1b9c170886b0a6e099a46ac475093123462e282cb0e6a1bf432086e6919f0d7c68448cd8692279a464c3a70446439c08748c598fa099a45dc6e718fa21ac13341298dfa1b742d2804d05961cd403c802511760cfc63f84f902520c6409a8469214504a6094814d204122ee165873506220dfc09a825d1175230619a86e6917b08b41bf8333042122ee450811e916f04d401248b585ee0e72458c305073915e62bc88af8d261422326cd450c9a1422456c6eb1f0122a618b8fe6914f131c54848a3a1ea439a366ca570d9a2a52450c447089a126244fc0cb007512062408210913b35ec64b48998bfe11d244bc61b0a991a5e34b8508912b3b747b1489389523922448c6c30dcd223e7de8498910b07ac116488183e6301243ec39103ba0eda43dd105082921d687e83c690db195c5ea486b8c9e192c28448679dba218e76384c08907120c64b48618b061b9a42fc2cb0e6a0e2c152805f0631217687882dc90b7053418c4859803605f242bc6e7073a1804329485587261b9a429c391013e396a428c20d041e23c46928c54909b0ea4638484b8d6e1b04373466b8cd619e43734849862220b2423c16d0d491b361a88970834f082410786cd034d026e04d80f690873dbc20a48418dfa017c41fc6410cf920f60c88199042120ee24283f0812b025406848398a6e443a41bc6010672445c2844835817211e2419c267036e2fdc108482f8dc21b6c33e482d881a2ff46ad8f4f0172030c1f88059192e009423e82f7026920ae04b882b1ad5161e04b858718e23d9c203482b812e203c0f08055187d20a60be8210904f08845fc48258c823172411c6bb20d92086867837e903b09f4679481b902e0fc240cc22b021d205e1ae8dec902b010c2938e0a902715a479b480580be15323f7c1b70421049e09380248ab316942cd855900211f8e0248efa85fb3b7439342a985fa0aa40124005800a1d323efcec7097d1efe35b8e988f4711b462e47a19b720294012472d8dba1b942f44005805e1cb439080048f0729644b589868f032ddc15c8bb68eef14547524775817200921e7c3cb079e2ea2167c5bf059d1dc662184068ed7374c2f447438226397a394c8a9076d12e625c87278b06101a1b2c3650dcd1c9620284bc8e2b043c74e81351b711c3e0e081bd00491c160b981348dff303c36ac40d21d11b461048d208d9b051c0a988f08d4b089c07482108d0b018c10d83531a3a23ea30ac35f1fa5178e4f2857d082916ee26683848b7336fc0b984588acb2d0c5a0845d168d14363118f028a0303d460a44c9866a0ccc7c59100894f2eec13c8aea88f30d74714446184ea40720a5c22302950e163758f1e87072ff46ab4329883a011483d8434864f08bc35786bb0b3e31f428442e78a1a0b9c30a43219ede333a18fcde31ca50bbe278856a85db00b46e442e78f421f8a167c59b0bd10aee26d8498852b146c14a429d8572389214bce4b080d0a562be86c5058616c2136c0311bb5091e0a68024846f124c24a837e846b155c28441f7831a26ca0d8c4c7099226e42d389b4835f010438a419f80663d120b1c433153505062579118827f0d542a287bc824318fc23c411f8b361694284410388da189c37b868d0d96037e37380dd8b3e16ac32040db8016004c04f8087033e40f2058c433155102b601a8d5e80bf18a430e850880473fcc2b28e071295007e38085fe803b0d1486387dc801f0b040f38c04800f001c39a883b003e08cc11780ad001e0eac1d283b11192206c45e885f0dde34ec3c38763003a22bc80a824506260c445a88c7316be2cc428a85bb0b72207200ec233045e3c1440f88c1109a059c03183531a3d003e0568007003a08bc118800f0162036c02f8023073e0eb442680d1100a0dc4583826d01b9017e1188b72804702c415b80b100be1cd414a80db015a007c011810301be047a02fc0070e6a09ac1198017045e003c5a882450ee2) (ReplayFast.packedGroup 6 0x32bc2d285eb0b823afc42089699322220a2acc83f0c3a1562109c6a5003a0ca4109840f06220c4c82086fd0652169c15a80c50bd617041db8caf1b2e16945a5806f09262edc473cd6314010bae4b482eb14c9084e352801d0dfa32bc5a585eb1d7e19cc8128e9d16920d1419485a70b160ad42e980f911ce084c11188b106c20a444fc8a4316aa295c12289f093f30eec21b87890f5a1d7c3a782bf006240ec11f48e79eaa007437e86a50bd632bc15a88e71d4127ae0b28ccc919f1bf487980110a3619f2414c95113e20d244f0481f93da0d244ef44b397fe0572094cc331051007600e9143065216942cd85a7003a0ad409489f9018a12cc40f886a89670edc17888ce82530ca42d3801d044e04a43528b4b056a27e406280b907e22fbc6488f4f0966356c1138e8b169207de1db839d04662dc20d8c9eb036207da4f5caad13d62a924fcc1290219140e4f88a0f13d2263c3798ebc871f1184689401d825200741c7835b0a0527ae26581b11359140e094801d0d4a140c27e864f11f223cc4a6c53907e1211e0868d5b018a365c4584693968e0eda281c129003a0e3c18283290d4a140c11780171e0a043420690e91871140e094801d071e0c4418283290b4a166c2d386a5056a21ac47c850911e6043406283b70d26356c1ce882d1b2d0e3e19485a50b36169c5a582b5218e27ac43588f9129a3624479825d04be211c1c7810d0186140a1c7c38f18d60edc1858c4493d708bc1198ca506760edc0628108929b142479488f99cf6042246cc47111b1007619485a51696007409486a51692356c72987011d6208ac6998c4d162217041828313202e0fc4623847d1106374a46cc46f0631130626084c308ce31da32dc1b7037a0eda0e0c0a5036e07041db42eb82ce333215bc94d13d627f432d89f88253020409480b9020a041c01a86a516960adc117804d004a2ffc6d582eb1a66235e2e28ebe85d702e40128329018a1a945a485a716960ad41db8503071606f409a87051c9a00745c642b7825202e40828107006a1a9478482b71a6601bc3808eb116960c4c17587159ac6220a175cd87004a36ac6e942b7865204a46488d97018a00d435290f31692169c5a582b5076e01bc2818233073a082c4798e5e82533c647aa86a521e62d2c15b81290b8a3afc4794129856e01e40378f551d3a1a9487983290b4e2d2c15a8d330bd623cc38a832d06260bac65c90d9076e0a8c1f5812885d70cb4194859b16960ad476782eb1e2e3a82175c31b1d3a1a945a483290b4e0ad42e980f919a60edc45883811ede2e6c5d38b9d170e0bac20e8cee8e2b08bc19485a7056a0cfc6d182f101ca236215bc0790d4a3c245a5801d11ae171475f8b8d06fe2064115830506222d2c38a8883206e0adc5bc47159eaa252c6dc88a10e29235e5a5801d0d4a34cc729486997ee3c8474b83b705e22d3a352c5630d490d9632083648f6b12543da8ba08d4b0ca4352822b1c420fbc08880e7169631346748f4f1ab6178475885df0a2e030c2cd8305062215446588b0b11051a9671080c506520ad47108e6d11ae02046ad8f4f0d4a2dac0738d97081a145c1db840f199e15445db8ba110d223e25b8c8b112c9235e71080c511ad2c2e62c8ae091af39b47108329056a0edc1f78d5b1e9e235c5b882f116160e741178b1296e32d2c72f48d7865238842f0859b0bbe145c5a58d9706ce03a464888d704b6397a5a9cb7116a62e440488b8e992723cc6494ea196320adc5b94e6d8b4e0ca619485e699f70edc178839c8f3f143c016879e979f2fdc0b6837e902b09cc40a4847871633ec860470f8e1e0eda3d3c4ed09f218c23cfc279179d1d0e0508ec7080d0ca62b18ba507d20ca470543f58d4a32b2194c2b51c423a842ad855106523dbc2c38e4918e227940748f75089233d424c43299c42030c07c85d306520fbc15a8e21018a025c78d85e90df2356c7a7872d0f8a211c5ce856f076e10441c0838b067e0c4c3a184df09361e9c21a879f07e91d0e23387430f4f10745cd4743886a2e7c5c38ba70e861e9a423c22f169631d44238e5f803a394e1bf8b8c8653382c72983e919220ad47b785d301f200b45aa826f17360ca45ce4e5387de2b82726c0b902da39ec1bf40918aea02421fbc3b7060a2dfa048c091083a0fdc7264e4b97ee23ca2c1c5830d3538a6284886b0c023d5a712c5850dcd260e4c189709c430fbc0864b278cce1bf411883651806161473b4b0d964e0af415c8b0c9c173ea45d24e0785e20d0a621c52d0ca525961138c4312c9027e04f82b1055e06f42e28eaa8dab1b54681419f8a4e067a6f1c5990b461a2452c4b4b810634046f18cb9056a159c0628b4a883f1be420f4df18df211b42f54def8df2168c75c4de38462340c6808d9721ce32440418de304fe21246484de38106159c1474dc9823639b26ddc33f1b121b743728bf080ef041c03b4da9843624326cecf951ccd36567c18e669b270e7c72d4d8990d60cfa6bac86b1a11357e1f786d09aaf0dd418c4d4d91321262056c035181202b26a1d1010016004c00d906f1b0534f615890710a5e41d2692c20f195102b63c980ac9a430a941c58d1d90d60d0a44cd06d1131341e2c4850898a3314414248b191620eda67dc223076d33c626a8c6a8f7f1efc8654cbb8a2e2e0a3dfc7bf184932ce0378d069963))) (q (q (ReplayFast.packedGroup 6 0x255a461c829116b28444a88a0113e23d6c4c7481b8dde34ba3dacded05111b564a58d068c9b2b941378b5889932f5c6458564803b00740638dac883f3e8c00e436d9a1a00720fbc8db0a11007600e856703ed0d964ae8a3b06ae289200ec01d1e6e07da140c5630bcd027e32686e6803b027c00e828104fa09fc1b48b6b01d22c1a140c09f003a0a0429787b48503027c00e8081129a1ed200ec09f003a1c041158cb306ca09f413f8b430502356c5a48b1086cb08ac380809f045e107c41c8cb90b8a03a465784c91a85007600e8d23013e00741178df106da0d9220fccad19d22d2463e401d813e007420f81f704fa09fc086881b02860fc436a8c9709161a9240dc09f04fe09f440d441f8dfa0d841bb90e52185027e04f837503ed0fd637c8de30bd10db623686f90aa2378c20f43658ac60dfa04fc3f519220db42b3809f003a26ec2b1836486db0db41fac09f003a0d744e5436d9ea20db4648810d1ab6179c5a48d9707ea08ac11188b087eb32441b6828907e91d466b88a3487eb04440738cff013e00744dd83650dfa23b42f5436d810607da1b2c09f003a0dfc1b28bdf13850d9600e809f128e26f40b289cd06fe18ec1cf83af075a26fc4e789890d061bac10a81ab1c4d07de00e89cb013f09ac04f88b506da07dc29790e307e907de45a81f7013e0db4863836502fe00747ff8b7106361d441138f1919ea357c7a78cb31f2a00e4093833a83ef0db445a809f04d607dc29785ed07eb089c6ad83f48f6b089c80d8cf483ef027c1af81f68a9f17842cd811f10d618041a141f783ee027c8a1809f1e320d9400e841f018a12544fc41f7813e450c1b68551013e22d45b580e7192204346cb8f4f044e3e546ad85a7081e03140fb83f7076e1ed46c8436d916a027c64f88c304d63b3c45a83f086cb027c113826b132e0d942a7836d0b8a32b21b6c8b5013e0d941b68cb901d22c9c685436d86ca153c4cb809f04d6089c6564365916a0e3c1358997013e0db41b249978ac6230e80b88b58102027a434c31907520c0a2acc22f0dc221ac40540e397c6099204fcb8f013e038c79c809f0ab204346ad80e3018a17147a086e319f51e862ad85088ab3038c00e85591eaa226c73d4559813e17141358ebf0dca038c867834304663c3c4a5409f81c6027c3808f34813f22d40718559013e1e8408680b90186007444d88690aa2156c06288c304b6265c01249fd88ce11c4382499799723d3c6ad801d18760edc1528bed0a12111c35248c3916a038c2ac809f0f42043400e80c51ab614f46cc80a711851dc63b88508918726845a383b705e20e747b784110d4a133c24589971dfe27f245ac0e3013e1e84086801d113615442ad80c50bc2047c3258bd5076d21a62a8810d018602e47a790cf07d23ebc08f80250e5a0bcc1a147a187de027e04f83f104d6027c2f3810d202e1564699801d168e344c44d8ecf19723a5c4248e5a813f01e403785e7013e0074699889b21e62d24071886904ba22d4071807900de007444d870f0bce162c3d083b705e2179c1db801d11361c3c5a4839d0ec2022446146a58d4a2892461c01d01f22c645a58ba28f4300740718f211b7228940a48b1d188a13144ae8a3d146a0874698409f803a34cc44d8559168e038c135809f0f410a8e237910b1ee1027e03c806f19e603a479085e7220632e404f85eb0dd234cc879805d003a0edc151802517ee368c5f68f091e7a11343feca2512ba3c5451847a18bce01e403790f301c63c243d08107020a02e410947a19eaa3a748678e07068614243fe82f30af61e82434c8f3041e21a47aa45598dfa158c2f585c3091a156477a90168ab3038c87285630dfa17ac1358ebf06c22642071c5591186315c1cf83af17be007451d8a19147a28ac50a8a1f0c761bac07182450d06412a461c56304d60d944c883730ab30074512855904d60ee4461837f003a2de45c886f904d60fbc7ff90db21852e4637c826b1946430c4c848c3918615625c7c5a7083d230e2b18df08ab3156446143658dfa08bc8618cb90b8a41a48818caf17e20d9469e4559803a158c8728493091a09ac1dc86fd0bd616cc2ac8b7986a60d1c4ac48c3803a257451d8a191186090c1228c91142928fe10c83be946f3b3c1f843bd8c721bcc76483bc932f28a451b899721a228fa5b8cbcd14520d1c50d4b4f98323c1c6d7830b076e31146f24b4b80620c7a4e0c9c1139a1c344a34b47968e28a41a98960968f0d541ac895a8e1f06dc3874b0f9382251c1a489bc95e316fc2e0880494cb371422a8b7e94bb31f413149fd944a30c451d49f9947a289450c899314762c3c516477d9a2a090237fcbd107ed160e373911f0bfe05042c146a5947a257451d8a2d1ef6264a2acca3d144a257451685591eb60e9c4c94559947a289450a89cb1462286450f86ef048a1df225ec8f30dc222c21cdcec70979029610580a517ed0ca65bf84de825f0e6c097830284272fdc0128211025e0d0a00ec01d0dfa3d2410942eb96b22ddc5d880911755084e109801d0dfa1a941758017021a17ac37f88ec85d70ca4352801d0b360bac37e85a50ab127ae4fb834d14b9211e578827917890bae10986a5003a1bf46578846821727ac1754109818a088c0848ce102163a145fa48478652169c15a8b49108d084e00e8b4b06521a942cd82130dfa) (ReplayFast.packedGroup 6 0x1c0c63e869b0ffa009420289968ffb2fb422287598896126225cc2b5009a08bc07c825d19863bac371860900f222845d1802501120c7a14dc37f066a004481f8cf3220616c4278870305360f3e074837f009a08bc66186e300f23a747908cfa863f2c6459c802f063d0e5664e8ece815302a4196c95717190b6638185831b5e2352002c50f16322ce45d081cb0009058656a8319207e146c14a8e1719e6402c2378b670a19036e5cd8b9d16aa02445b940a985b20dfc18d83ef1686001c1898305062202a42d685a1174621ac4798bcf004e2e1c59c8ba720563fe2054c2d906fe0c1478283eb07de2d0c003801100ba02a45b283a911e6396c0af82051d963a845d189c10a8a289c4af8bf1146502a616c837f060a3c1424c831106260d141f583ef0902004402e80db174602a420984750af628ec2d884f108b20ff451c8545097102a623384db1476272c1e7895d0a8a2c645c38b39174e0cb448e8995015200bc0b040db85b20dfc1828f0509320c44189834507d60fbc240801100ba036c20984750af616c4278845907fa2a7c3ac839481b70dfc782834500220174204839501b62a7c3acd0a109731cfc15b40db9b3e10a421580db0dca083c649439593020cb40b38ab2865b333454942fd88aa2b4a16cc04d010e0fac5a1801105b216842d7870305fa207475f84f918fa0ec41d2869b212e3e4445e84b9072a104a17ec01105b216bc38185ad06fe0ccc196833512da0fac2408b43000e097477582c31b3e0b2c15a800706260ec41d2822d05fa182464c81c708862e3a17ec2fd173a2ce45b98759174d0b661bf833500220b6440e8ebf0d13212c81f42d986fe0cd41f583ef168600446cf82d90e061ff47c788551cb50b661bf825d065a0cd4003859f0b56142434486210c12212c36483b505b2104c6f084b711791ff66cf8a9f1d42272c8508a388e230e9c57146fd809a375c074880c8d2721ac4a645c185e20bd477583b68aeb0d5454f4481801a32021fccecf0a7222e21c9cb65054711b4425429b9f1e1b9c1c9869282530a6c38883f880230db45a18f7d16960fbc2d2859b169243cc09482a307de04a4008832f87d61954102cb9b17462d5458c852504e23fc2008cf7d00220fbc8798b490b4a0db45a18007065e2fd43808d331d7217042e190550902081425b83c7093b0c14793448188123024643432f87de04a4879848116960fbc0948f7d002210248798b490b4e0db419788f304163a4c67d401182520fbc8798b491efa2d2c2cd85a506da2d0c00882a38ec2396c2e288d1181634cc1078e0717e90046151836d000e0fbc7be85a5002217bc094849c854704a47be85a507de0db400382a317ea1c0475c85ef093b0fac5d18b9b173a2d545b9850f0796149420e80470aea0f62151c12907de43cc15184818e020d6c7e5432f968600dc043894d060e3b12151c12906da2d2c2098f7d0b4a001c151894b219e05ec24c8deb1d420cba151c3ef169243cc37381291696104c7be83eb0a760a8c08f8f0d219e12642338ea10c120cbe588832f171904a67be8b4b06da2d0c3fe876105a604a41f58c1482533df424e840906da0134043800d07de2d2487988d70dce1bf45a18b4b0ffa1d841698e5b1a6641540e28dc5181209741d3822d090204a2604d0550812166c2d2836d000e047c3b88b8e893b0db41f78b4921e6235c37386fd16862d2c7be87fd0ec2396c699841307d612745fac37f1f3d127637e85a70546097408f82ff0c12119c24c844909390aa611882a8864f16ac1934bf186ae3c525efc0e51b15156636e855891030b04440487d858221f2580c2d316010a76289829c8a9703942a54bd79ba2360a5e9c6511c851c963308c6e8c2b1bc462f41c383861c92302c16f0c29047e00e811e825f181409748538586214a47ac69111e9007600e80068cc319840034bd180fe01d404180070049168e2d1859906da001c2844bcd8a6e1b9a5e2c35320c92ede15e90ae975715dc7da4b919e86368a3fec36d07de235c699896d1efa169c5a48b4b0ffa10245c88c9d1d9e375c5b38c1497233df43fe840906da0134043802707de235c2f586fd1a6625b42d38b4b168641547878b491d422e445d58ca9041a321c5d8c4691bd12eae13284f90c6211a46e28bf3076d2e465889041171a0dfc8128b9103922daa5c8cb39000b2c640028240971f112424c4b6b9e6233ea5b3c20d041207d467d4b5997fa3b3a3fec36d009a021c20983eb001a0fbc46b85eb0dfa1ba46998f7d0b4e2d2c02e8b5904ca375c27c8b671d422c44352848b0ff92d9e15d8e8d1b5d2d6620984c50dfa169c5a4858b06da32a41068ea116222e344588a2509aa42b451a8d3114792d2e2d48f7c968f0d644974b4380163022593cba5163b0af458c4b11968e2d9a583c87b0c122dd428446d586da001c36a49f98e0230824f5c3a51bf610524e6cba7170e351c59c47b1882a101c2fac4cf0831110622087b10be9259e19f8f4317ed255e4b3895693773624117833a82c317cc0b04997804a36e46c5498988be2f4a4c1ca0513da0d5c4a749778bbe17842978e2892cf260c1a983591529255e4f88a0f06ae25424a6cf431a351c3668f870d1f391b3673986cc883f0d2452f436d86da107a40fc81f129d251e1a9834712cd0db61f7836c91db27ac4bb48cd919a)) (q (ReplayFast.packedGroup 6 0x1bdc33e48199eba41b23f3c57f10c11df6870840686030c041a143cf856a0f3a2bcc5790c110b668538ec119310ace21584291b3e082410782b2853f315c41082d881171bdc41f4079a24a367a008c6f517e100161f583ef01161f9c1d683af000a00441d5877d171a2e8c32a86570f7e210c14f807900de3ac462b822b10323d5436e90c101ca2e445f28a6b12bd210e1cf87e6853f106420a8c71053e2e9c1fe8e6a903f2334476480d8c8e2e423f3c3eb07de1f9c32a808b0ef90f461e88b0e8efb2e345d1880d0ef904e6025804d0272264476b481d8c9e33ca3fec49918323ddc6d747e787de022c002801102c32e340b087bf85422e8a0b0c7bf12a605844f947bf9db62a623becb9b04ee3bc239fc39f18e10f465bc8a17069a256a197cc1f0631022e002832f01160d8400882c906260c4433d849307d62e8c5d283d10bae2aa41538ad28e2b1b8c23688b0833f2ee459e819f16b91ad62eb8e46865f0fbc35a808b06c2001438a83eb065d1c5663f86fd0a6619ac76f8d8c8d6b022c0028b4309020c4418983610d6a0fac1f7832f865e2e8a35acc7f09f214cc249848d18ee19ac5698d8d17ca28b22f1c6e50dc6182470f44a988321ec443d43d19746367c6eb832f974a2c645cd903b1cd10a862eb8ba481170a84197835b07560e7c1e18dd707a203e41f78f552182022a1e8c2a1065e0d6c6eb839f07560c440028b4305562f9401783ef07d62e8c5d28b9b207638d2197c2a106220c14189800506fe0c6c19789eb10850f3e7b78be4865f2f9419742a7882a224c20c42a18542315c1bf831b06220c1418982a7056a0cbe0179025174e2e1c3be8b38854f0a8462b837f00f201bc3308313000a3d541f783eb0a3a367c19782a710d623cc76f8c57198611b41e7432f9eaa3a7462b837f0cc20c4418280250ffa1c144508f6b19860c7e724841485430a841d5839f062600146bd8b4300220fbc28e829f0bc60ac214fcbe517460a7c54f42a1800a0c4c18283eb063e0b2415083b30762367c1bf8b430cc2004438183ef0a3a105420c87b110d6392425790a7160d0c7e6cf837f065e0c7a177c4f905dd0cbe5a183ef0a3a105420c85e31c921ec42548f70863f367c0088be5153e0a7c102c3ef1745043e3048eea8153207c4a38a55069a25ea044cff71151001608783ef01f2081400282c301150016087820507620ad41f78ba30152001403c806f01f2124c16186fd0c8e2e440448f83063d043e0548b8d000a043c337866507de0c5c0178ba3000e195488b805f0a3e3502087c48107d60fbc002848d092602a410282b50caa15341978c77021e0f444b68ad304da2e9c2f88b9e865f17bc05480050926081415a865504da0cbc1d88c82865f0c643038ad2821f001c775820481530fbc087800506c2081432a82c30dfa02a2087c3ef021d09b658c826d174d043e10282c3021e13e41978481000a0d84008896d2192375c07a83130926123463b869b95a6434a102c3ef04091706218903e81172c645b9903b0115156627885b0840b001410288dd0ab20cbe19780048ab31bdc63f85391bae202c6cf868f0d1a1ad42098de118e21bf45a14205800a004427a903f0ab23d540378079040a124c82e85c10d3615f402f854d21d643c43b08f1703a623247c1469b827226445c68ea1161d170682e8c7f04ca2f2c0748f21076d15660028205065e2d0c008903f000a25b402682650ab2217c72d4559993a2e345d1827709690816008903f021f00141b08c7f065d02a61f58204800b001405483af0022043c1d590cb18ae0e7c69b903f19e6264475089ca821f02a41d580a906b6001462b8dd70456043c07287611d3a3d5474083af002213d403c83eb1b721ff482a80da800b02a41d58004856f10cc53a40058152001415b83af0022156470b90cb0b810ade5a182b68b832e345d18ba70cae3a8451d4559802202a400283af207e432c2ac8991000e2e345d18593174e195c507459388de188c2c984128ab300440548005075e40fc865804d04ca0e7c6bd8b8d153e2e8c25a83590a8a260225ccdc51bc112d6506873f13f512ae70f842e85b331b4170402f963200bc59c400581522d0c00282b78756364a002c0a9075e001214fca390a8a1cfc4e1400586220c4c054835b0756004481f8c7f21960fac5d18ea101b61024820880d00090a6e25a84ab082505861ab8a1281530a6c0548f9e829703c414f40a982960a6c05485ad0b4205843f3886b07de1c520b0c5a10b5a0ecc1d282c3002208bc026855907d601e47aa8b911e5226ec00d8bdf1dd60c3418584090a660b620a5c29b1f3e0a6c054801102961b042d5859f05461efc2ac896910d5052e14d80a9002213d481f814b076e1704783849900f23a747aa88d913ce0cec209839d1f1e33cc0b080a3029a3aaa0a5c01109ea0a6c054814b09720fac5a7429b86fe02a414d82b70b5a16841f78f5511e61c5443542b7860a0dfc14d80a900220adc2cf85ab08da0ea436082a310d643c43df8d631d4221c215bc011219613d41bf8f05068a01741f58e9d1eaa23cc37086e521d6421c25c8cfb1ede2e8c8158efd056d12e60a5849885370c44182831306fe02a4008833506660a8c14d85ad05860e942d089f509721a6c40e485598d631f234dc04d00f21a6a406c03116311a6e74e84f9045e) (ReplayFast.packedGroup 6 0x1c2c42788c9051a2e343ee8ee509320db400390f306820cf4105820705ea0bc46f783b705761ca2464c399051a2e3442787dd1dca1264385836d051a1f747728007169243cc19e82f505e237bc207830b061a0edc23a8c1b081a338a427c3990e020a345c690f31f961dbc4fd470b8bce0e662b3839908ca272a1ccc3990aa21c2c2f085170bbe2e3442787dd1d420db4003857d11ae43c2427c5df1d420e7c87843998e162e3423285510bc2145c2ef836d000e23243ee8399109e26a21cccd970732439a4d4c59b1c5123262f085170bbe0db400383c7040e25442a788c88e172e342b3870b08ca1cb44d48415079e2f1c4ab470b971a1cb423289a90e16382a4d4cb111d661c047e5470b92ae1c045e3870a933b389473b4941815e23ae475899d12820d444d449fb919225424f9c20f014927ae2228bf287330a9452c886b07320cf24e0c0cf1911266610b89049307132c55d45958a261654120456d930615b44bd83591515265e2ff8450920f41b484d490392060d4c5a3490392060d5448349958b8a052a4c4c9f90e5a33dc4ed496d819a00ea4b4c5c517ad25861fe84de92bf03dc5ff495b802a221a4accb711701251e63e80e2923b170c1b6907d1ad5244e4898918922b10bc0798ce891ff04343bac0c30ee90d361a68961069e2562476ce990a112366435834091ab173c46a48d790d62f5246ac0f505c5233647f891906ae2452464c9e106a2283a459c52f1ce122a604c8726913b018c4bd489384ea2b92446c013002a2bd474548878026071c5f1487990d60cf2439cf5718e9218657482bd15910c0e28c856a825704ac1814619818600ea309c89d1d9d138e30c84e30c25217e5ac8c96904316443768f80903f133c6b9424782b6091a406ce1f1115202e5f18ce88dfb132c49b46b581d23c5a2b2ce1f085115667e283bf0a4f3b2c55f44fb98e22ff2257c419082a12bc39344b39b3e3782254c4ff0ab1120626c8418853f22cc25442718a1e09c42938df684272b0449e8433154107ae4c981ab143d067e2db85b5133105862a284fa827300bc12041078c461422056c3f709bd02a65fe8c96810f07ac0ef8210809f084c5ca404b881a036a008cec7098500161f7804b0022013c00281071b6d01be0548b52809f012c00280c7000a012c0828107002200d40278493096600440438493009601bc0b0848d000a0db432a8035132202b433786650c52189c5c1819f01722e3440683d11dae164440f40ad800a04140838035015a0c640958774810f0c44008804b000a0414083806f06da058401a8493091a19cc05c8087015a00946d58ad30d6902b628388e710222b4a043c40f20820a7a027c85f0097013c1d5804f0022124c00280350902012c067815c809702b40278b4b000a00d40438011171a012c5d182a1027102b60028035010e00440b0804f169619cc24986550096067c5d180ad0bae102c8208aa889db079c2b24161800a00d40268087018e00440028035009a021c082810706da124c24683eb02c2375c37e8c7f1b3e025c7c784ed09ee13e429b82b110223d9c2c380c50b12104444884de8b13212c87741618b12001401a804d02c116260028035009a021c33c83610dfa202c04b8d8c82c3021c0828107045e3b9c3ba4049a1761262008c04910f200441d5816080230044002804900de16244108dd710f20414083836d1f3e0ebc61f8bff1322218427a887290c3221c0024821820a041c61f882080230014024806f10f200d44308010910f00d43ba4879862216221a6ceb7069a286a3f1c6e521d516262c4801100920eac0028c57073e377c1d78eb10dba1b7c3f1803500de21846eb89911c16272a439c8711112211443983510791218675886dd01722e423f1c105020e01bc1b6803509ea40fc20680b9004a33cc4458dab0cb60f9c06d45898092001406385888cb705e41f584888b1301240088c5706b6375c1d78005020a041c037836d006a0c4c1cf8ddf0b1202e432d80251b562b4c3f1840b08ea1ad65d18aa90d6a28023f1c3eb01b5196e1b687352076221c438887716f622322c4c0110626012462b835b1bae0ebc0028105020e01bc1b6803509ea02e42078025208236ac23a829fa07628020b0c00506da0b1c0b040118092001406380110659084e2eb8b96802301240378010837b0fac6d7401186fe0014082810706da00d402e8313060a1f8c78280b910c214740088bcf042600940de82110dba1b8432d840b0d95004681d8010837b0dfc5e78213004a084414f86e10dca21ac0de8ddf0b1121861bf88611ac60042430cbcf042600941088b650cb51f8e117833310720844763870f08da0a8c1d48891082231c416f8ecf19e613dc3f1485f818a0012008c889110e211443f801110f102465d78b5f16fa02445d947e3882210bc88d404980920eac02740ad809a1f8c81d84b48097103c025404f815a0012025c40d112501260028fd710be3e7c0028035010e0124026804b009e0d0437290f3085e264425a485f800a00d4043804b10be2d0c068804904220e940028035010e2d0c068804f009a012c240800710c2071a449c04d009e104416280da90c30dfc160831311e60b1c06d851d080621aa42fc005006a021c024804b0acb077410844c98992159423189889087146c88b86af0b61208637e8ea88cfb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd02001c719000601a258ac50f1c2215224afcf8312be0572388c6b90e2125ae1fd896a8be32fec2f840f381e635524f5c0511629134626889ea960308345804a7581063e8a16bc58105ad088e1ae8a74824f08cc09341c180260702060c2230181307e3758fce906708bc41943d987960f62605c01b1a912f1610c8bc4919f233c2f34af3846234824b5c64712d520de11988368a1b1984286410389a6040a4edcaf313b5228e16088a2898f131c4d64a35947a28d426589929813145c11a4bff8b9e26de5f9871e91fb23f44db49f390d627ca29dc55707d614ea5fac55707e214e41444bf387c2250a5f8ca391457246c2198a2a97bf0fc45f79016814b02945d34bb387d62eca5edce15050914ee13e853a97af104c63880a31ede371482a802507c2367a5e5c413177315ec7cc4bb5881a26fc7f2472b8392032c05e8025022a1caa5d9c3e9051d2ebe6bf8f1708552cce5998ace975304cc56942d785ae3c5a5c7c36920912e2666082be970313e43258f5693e727cc7224a998dba2a6251bca370edd2d36002838e95fb0e3c4fa846495972b2c11c874d0e3201a457e8af8924721ac722434f86aa0d3c4914b0987be172c214449f8be6127a1cacbfd1d9e0e522f8c429085601447cb42e785ce17c42f98b8895b32b6407f8b08962b0b4c13041d581fe2c8c58a8b1f03aa30d2484c1e303b230ca3dac1a50009029686982130c1e2a7a025c0a5034a001413e8909009602943da845b034a0014188827d04d624245a6831317011ed605281a5000a09f4484804b014a16bc48481a5000a09f41888ac1169a09ac2d68b8f1bd21ed25c7c0a512120694002827d06222d34135831309922e065c78ba0969b102416180da80970b140254ac186ee2b024c1c44517d9250e5a5842e92130fac052471f804a2d2c5a64083810611260408004878b0f14381429ba08228020a0c95b04c90296052867b0282103416280a507d20a6c5f480da853702941f48141081a0b1413f80da82830eac086829b000e16bc052867b0e06145c1f48449216e2fa46128f3b046e2964161831306220e9406d814118d5112614d80a504d62c642ab80070b264094161871f16e50a6e00385af014a19ec381851707d2112485b8be9184a3cec3d3829b02fe4094176cae105da2d5214dc49906fe2bd46d7829b14b1112605285af0aae09ac1f480070cf61c0c28b837506260ec418884990b423bac76684490f6b2e848208b8e856737ec15944498812137c34884491e221b9a38fcb810e3d02961d580a482c326dc30a81611286086c4d887b5131d05860b08908921712d464b901691fb260c56147b580c630a20b0c90b11fa0584487436386c61ed25cbcc5505c12e3e58c9025060a2ce46e48b86970303fc5704b7b973e2e9c22e8ba0815302a41f84b798b9e296222fcba108be2e7a2dcc4f9183616e2052c2c301492dc65d1827915c12d0e16a881683b7076c57840a5858e029240bc8171d9d02c6371839c814b043418980a50b160ecc1d88311074a02c41ba8377161f12641f8847d15a62c3a058c0b107e10e56215842901e63ba2058c0b115a63ad423e83f9202e28444c789f1195602cc69a40b1926628040589017072a2a6a2c1cbe306663c72180c96300c62752052c313060216842d683b309261c0c2458495062200ec1d28305000e2d0c144837f10d602941a18409041605dc5fb817308ea0fc466b8fbb0b052d0e24983f1102e2d0a180c5ad092a124c24583110076327477a828906fe45141804b6791e20b7a392cbb504f22b92180c72505b6083c18088f096c3132c55c8a9d086624da5afc48b192d2d662198a8292f324144bc8433130102960528342969f24f449b84cb121917462e886e6969703bc75d4b4780a210ba5a1c9f5146d274e31d8e1c83cb16dc2da89d283b707940ed82108ba331f42e84aed95da09bc5b04b3385da2cca597ce9918492cae3469126961f12644998aa907ba058a583c5150a1e2f6a42ac85504c92bf657b845d15f929ae54d8a4707fa29aa453c8a7152d2bd664a837e898f26e426389b2917f151445f4af18012420214dc29b009104be1318b41025e31f2571c131194d2b061bc8004954326d4486843313552a6637086e5013d23566cf8bef11a929d61af800494d723545f78bfa94c326b405789328a9f3b7426143418a9e125c1a04a55935231ea519cb0316562cba50dc0131cb527e6266898e8a9f153c146834113f21dbc8798cf713b62e321a5ca8714be0d2c55549c99b4e3a442844989944a28ec1a58a1892d311c420c49038aa2047a2d1c86b19ed153e1a082850a9e16a44c4454f850a11941a089f906da001c2a8855b0b4606640c88151028e054c4b48b8d120627242ef854f13b527264fc872d082a33dc1e78b808b4715441428341092a168c4c4c4651311168e2ef85e1023e168c634498993122e324e3c16d18f526fe0068eae92c310644b08414937b3c5c5d449a9819602f40b649078322240e7ca8d6a869b0d3475945a38bbe41b42d18906919b240c46648d794c20d24545472986a20d5c52a46ab937a273c4df89c513921aac4e3434186821ca4464c36d000e2bc47f648598dde34b2427c95d144a0d2450c47298ac60d02052c20f20120292385c5710b290e6642c8f9486830d042d485e70ace0cb41d583418732) (ReplayFast.packedGroup 6 0x2c1c5ef8381122e2804599805f172e13e463b8115137e0754570405f937a0ca4820401f8b4a0fc402580070bd6170c2e290ed002600547458761003e06ec22983051ba5007e00980e107ee444200cc0190bbe17842a885170ba6001c188830500be06dc782837f075a166c08f8ecd0916225400f84df0992137c50081b10c99017e00c83e9060a0c4400c85df0bc2154428b804b000e017c094835b0b36047c4358bd5076e0aec44c8af48253017c18885df06fe0e7c08f801f21e2126423a840901b5017e18885df0bc2145c00381290a12017c1ad833517aa0edc15d8d4c80bf0dfc13390c3075a038402f41b78a2e3b04094850907d241ca094c57d222e0cd445940f7812603da00cc3f10096001c094837f00320b0c15b8307029205540ac8af509320ccc767805908fa171474781b7042207845eb8b66856f04a41bf83f1080a126432883e308fa0cdc08f8c53056d1016161801902520dfc1f8804b000e122c2cd85a510d60e9c202840d017a032c42f8e4a880b3a4c20988f318e20fe2044c089174d0b0e1618129060a2bd40258129076e0c14161837f07e20cd429c8007093211f42d28579023d0cde1bf849915ea0f8c173c2f5023d0b0e00c812906fe0fc4025800709160c441db84750b36169443581a111e6083c0b9817721da0b9c2068ccf21160b0a173c4130076009438f8405058716e41f341a187e2012c0038ecf00b214e40548c55081a22f401d870e803304a41888305081e00ec00c84db07e2126457a83e310763b3c428808680330fc400381a1098a0dfc1f883d7068a162c003848b1342166c2d28409099e21ac42f88f302be405c16186d305ce00643c58d2914110b9e4fb868113dd0b0e40d89f0856f2d2430441a186fe16942cd886b15ea126426f8539112a047a094c3f10096001c2d281a107860eb41cf83051a66374c0948e8b01c22b8c20941a18b4a0fc400383c3075a0e7c1828d331ba62234094cdd308fa43b2087c51b1c2e40fc25491351705022659c8ff9170d017e188839f06b600ec42e82670026005472d8b66809716bc094810f0ad20b1c16180070b5216842d6804b051e01d403f805f193a30ec284808908121d0c30e8c9d107e20bc2a68be7190e2d9c2278406811316842d680070b52012c094805f187614240878569051e01fc249861d058e104c16185a9009615345b388f50762137a02fc5a9034204a4087856900960a3c03f8085092610242d0865504d60ad4003808900be147c58a8ba281130ec41d285a900960a1c00385ad0b42190432a826b058e20bc15b830b01123efc775851f174e2e8c5bd82e6856f0c645e684c90955068616384130252043c2b485a900960a3c03f808500ea16b42d084931766012c143865504d60b1c161800707560ec415b89f3110a09a44af851f005e37d45d1410f825230fc08781a1171a001c042828f0aae3bac2fe85f71a1217ec2fc851b07560ec418b849512ea153c25f8ba1098e06341a541a1825230fc5c6810f0756146c5ed81a1075604a416380070b260964366415b8426183c869410f821e04a461f8bdb176609ac16382c3056a001c1d283b102b6327419b817f010a123c7d28bf50a2e168477582b70d9e10241fe8269007a0054229888715960664255cba1163226b40e58b38866f0eac0878129187e2e342d681a0856f17c4215826d841e248a0d0c4990d9a16845e9415b821e16a4052410f825230fc5ed8495025230fc5d98007034211c4235815b0616053413689430dca1b8c2e5810e84db0c2c09b83ab076226841d28c3f0b5204a42c580070b4216b461c825704b221ac1238eeb0c12070c33f8aa1153e084c30a8b610d521cf40d68a7d056e249a0d0cc3f06320eac09480070b4216b40d083371245068624a8c38825f2fd445c83f0825316bc0978c3f0586001c1f781a10b4212ac24b85531f26124c33a8671058e0b0c15a83ab076204a446182f51936327425a4129934217bc33386710caa145c29e858b000e11942ce82cb193a2e341368aa104261334449840909be126c76e8c030b662bf456c812917392bf649c8fe9125916767b48c74895704bc00382c3187e0684612852d0a2e0fbc57e8be9058e12ac67b83ab13b6317a255cafd058e0eac63441a187de145c2ce85510bc2177c1a088b312ee20dc654820f1b7504be2d7812f0956125c002412f875612ac002807d00e616a461f82c3000e125424781a1033616842d6812f14020bf41868d750b47276c5c642fd85fa0c62097c703000a001c4c8812f061a168a097c31908aa04bc64e869a825f001c0978ebf15a60bcc38f90d28b471e9c6ba8c7e895712ac24b83ab095630fc1c782c70586123c62f85a10b5a168a4fcc9f91421168e00383f107f2168c4ed44ab876231ac186851b07560ecc61f838f0b52001c63784930c3a230c8598eeb041e12ac5fd4c6b87560ecc61f838f058631bc249848d140216842d68c6b118531be1d58c3f071e0b1c6344c6b800e0fc41fc887906160bf2634c91712ae1d6a62fc75b122d206e40d8a10988b17147744c3f8b52012a30dc61b0c82429a61dc55704aa0a1a61cc6cd17192fee1c784b484bf097c5c84bcd9bce09647954aff84c640bc6358bcc917322e459843639a6617141b1427784ea09dc57f454f8812153c26f44ab87be12aa034c3f11d9e)) (q (ReplayFast.packedGroup 6 0x1d413e828300ba012c135836f060a0c44023904115a61b2423f87030812445c0528baf01b5011e23b8129021e0d1400390d3174e28b45d1802f0836176c0e4805f0dc6058434e8b9b16aa2e1c023849e82c3367c38788b11d361d8202fc1c90b16001c4a1842f02ea034c106813508fe112c425805f198a24ca097c01900a60a0c094827d0216174c23b826b07d6043a094c50f1745043e5cd8b5507b61e6c3e987971745042e00c8377016104063628e16816302c400c8053010a1262058c0b10c5e006402980b1010a012c3648283160e116c135836f06ba0ed41828311045a00bc08083991b1d04060948ba0816300641bb83130096040402983eb003201fc03a8085078a0a0c583903f0952116c13e805d04d60d14003836f06ba0c14188870f0ca600bc88b81c901663a7c0588ba102163a6c6c78128821704b408589788163162c26284cf0812043c2148baf0161043e109812d1a6225fc816870c8203043c003801900a60a0c87986230201043e00c8053050643cc5a483eb08b601fc03a826b0096001c1b7830506221c3c080860908ce111c22180251d36043c45180bd1161043e5838b490826392445881c9005d04062d2811f129614ea048c59f013d014e08080530032188435786bb0a36001c2cf8c090a1231f4144405380320dd41b7810100a60ddc1da89a101220c44364830504d6012c8128b0f208214f41f48ba1005e434c5558e9b025203440138a871f9a0222048c01906ea0dbc080805306ee0ed418889a10d92116c1d486b70d820c1434e835d04d6012c1a2800717ea40945d0802f021e35ec5988d3707d2158413f859f1d3614242f78129081a034404880271be504a659c81cb1631043e5fa848b0b16001c65f859f0a122a7c09688990b66043c29e8f12821f30c43de8a668203012c029801906ee04041ae836f0e06043a080c01906ea0ddc08080530622012c25480070252410458790d307d230246e1857b085104a600c837506ee040424c805306de1c0c1888305009612a41358007025207248128b0f005e3024569847f222d04a62048e9f09be2dfc68c857d08fa3e641f841018622122c094810108e904b64968b5915250406029804b207e00641bb835d0952194c1b78703025a0e9c5c18517020231c4097412d80a6012c81f801906ee0d74254865306de1c0c1888375000e08b45c1851707e20404598812f081a3154051885300761e72094c053009640fc00c837706ba12a4245865306de1c0c2048b830a2e040659880a9051101865108a1714461ab450e405f95162a344958a85115a269202bc7b70ebe0afa029c01906ee00642b382890032159c1f88539023e0d8c5a490f30b4e0dd440b805308fa1272029c3f10a7201640258007192e02a424c8c551af61034200862305f20e9c1238609045a00ec387879c805f2ce47418b868033006433d80190ce600641bc804b00320d84002849307e212340178bef000a405c5008311208100be364836117de19e41b98005005e12a480b8a0112160c441b98ad30c0631dc22888850cd604b469386fe805f00bc2f585c30b8a3eec500801300ae014c3b081db15a6221404383f71fc500be5f78005202d006618987b50032017c36f86e3165e00bc030835f033a12540d04061803200bc02f86df0dc62cbc18883af060a0dfc18d8b0f07e2122c030901716722b840158088805f017c025801909521b7c3718b2f07e200bc1af819d092a123c0d18bdf140212d45698427102100be02f80190dbe1b8c5978311005e2c3a030cb4307f100be00c83050622017c02584a90dbe1b8c59783f107ae16cc372848b0202405c25a84250b9e01841bf831b0686082c0b984c108b211d4207802f011101865078615068a0eb41ad839f02c2245c10b89d5141232ac4f089e901ae06ac6bb405f8f6a006402f8061092a0674247812903620bbc63b8451037e134c66d904121a506c6030819d092a0d7c02f81a18d922f7c14d412980320d7c24a819d15a6280436086b7165e2f7a030c05f000e1b041d786b706fe2d94373405f8032012c81f90cb0952017c1b8835f033a125424787030ca60184569904108a2135461b83b680c32f7c500405f8096006486583f100be11f424c804b0032432c1f8805f08fa2c1c18883d7095240fc1a2800708b6119c0809017172e272c25a83e10252103459c842d0e5608344df8161176a116433f8699122e28344ea806113d104a62098f6f1d410406188804b0032432c1f88bef0c260d6c1d381a080bf012c00c90cb0622040402f840f099204a480b8a0082530064206839521a5017e00c804b207e432c08083f100be432c80b831115a6280202fc31100760c1402580071d822fbc40b805906b6214438782df0e0a0844442805e82030c441f8800708ea122c204840f10be00ec80b84b5136e10b4106820f17d9017e01d8bd680330c4c00c401f95c203fc58c40198b4e1ed400c848f0032007c2a885e10bbe017c29e835f06e205fc0d1819d025240945708b0b122e04040d88b33208217fc3018653182d06c650289df1f9a27b2094c2671166214c5f1405f86be0dc411b401f8032065c1af83f1033a001c00f8b0717be245c57080ff1632103c2768b392082014c395401f803205fc1b8835f033a125424781a3003e1b7c2cd819707e22fbc0258305076e) (ReplayFast.packedGroup 6 0x11644458a7080af0ea402b410b851e217a02bc6c10d6e00f4041859f0b5602e4061840d07e2122c02b822f0c0631f405481f71bd9015e01e808307e20f5c24580c3017216ac2cf84930d821adc16380a70b1602043b780570d2614c462384fd1719015e39a8ff5021621dc43f8889108a0a4c02b847a807b1b0419084d90106167c1c98427096e02e424986b70a2e0db474c8b2f0a1209ac14180f908da0ebc44c8247007a13f421281f915dd13f604086cc884f0db427e84270926340461244278d6e0c841c9840d0e6a0b2c283836d07d218447dc8fc10dcd0e4e2cf851701060db47a78393084e21ac2498f3b1095109e5f590b487270a0c7b288d8864308bc1c9836d010608bc3e8852f01f204341518321084e09a41358613807a40940fc8ae08c23122c2498c428c072d7c7678b7917dd17c610a8f588bd70bd45c045db875e0dfa2dcd06f143622ca2d9c46b18f116be28a802d04ea08fa2d6c037033640a22cec1990b391686323867c8b3b020448345998e42309a2c9cbe320dd11de04080c508ed06d67f18221093105160a281b48b0742b41df45798d7a1ac43138e990ad5153e4dd8267068114ee021826f07a900be820802e8a3f0a1c002451d856213dc2c08c5c8a1720bc36544fb84d62d321a8c5150c2208fa087c351021d131e37c85190d5e16642ef882311d91306245821a804f0db401344bb845612b607484ac80db02040368004896f02046808476895b020400281108957020424c449f941a1bc4507449d810211de002810c888f2eac7cc44278dba109a216c471190d109e06e8b2e884b14545e14405845a3bb2200c9f914010f8e018823c87b70b4c41543d5805a1c5a1e1c36d00310e666f68b4704d10d8e5c5827915b9029610680a486b72cec13c8acc866f2b2413c8b1e82eb0cd40ba43299afe173c46042ed947a1d444c942a58dba4422141c311013d050e2c282ae813f0dbc0a1856914ea050c13f836d054a145c2ab8d011ab63d3c05c80c3018a103c20682ed196a167c35b86c10a2e02041f4805b0506126423682a3013e11fc26488e0850711d42458f2b050623bc2ff42838a12008414142eda1de402c45842a5828609fc13583e917ba03e45708adb03f10a0e24c84592241050e1828142836f06dc51640918d821adc04842558da63cca0a1c14306ba2cc20a1cfa306de0ddc040836d0cc20a240868d5b1e9e095412982f902860a0c20780b9018600945f682a51d5a0bb20a1c10d0512050c3308fa306de0ca4190882d076d0ca6086828904a609547a78d5b0cc23e8c1b783770172030c0128bed054a0ea42368d4f19850a9608682f90286356c330836d076e22c438182a505aa17fc28e850886430ea423690e719850c7e1908b7e860f2e8c57088c717350be6371836719850bb61f88499111e0f9445b42c38a22142c5dd40ad8eca1c9c3654081810202b215bc1f3208102b66d080ac85370cec40e8d08852f3c146df83e6815b29d405642838d860f12056c081015909f622a8318844f13ec46a421ba1763062056c4970159076e628828e82632b4c4e240ad815a076c086822702221b446ad8c4b1e9e00e407280e7024e04c45a0846511062592056c371044e04440738d5b189606740ed849506da086c67482ef216e123c78b835f18860c4c056827796162802056d0410e2a02b210dcd5b044e312c0ed817f06be2d0409482ec83b7089c1ba8f65190907562568410815b224405641cb845e016401241b7947a13344c9418d898e36d40c68aa4836309dc42341a1861a1a5a0beca99091105d62a386e682630cec19f8537195904be098812e82c31b8436d8842825f028425b8296821f29bc4cf84cb14d1042e6b188708203371463882b10d2a12ea07ac7330f72339472b847a808f42b4023821b1259029610781351695017e10a899880a739fc80340278032340c0134047a15a25c2013c047046e017c01380bd000e00646d28493179e1254002848b057610440ac81c900a6116c2f3872d0aa20e9c638830509da23cc3ff8115204a2b845d3802f1c16072459c891b00c60f5202fc0191912009a023c3ad004f125424580530032001c02f86dd0db61b7c37c8701008e0fbc2b385510ab608dc07a89bf01c2009c2088099048e11d408080a5052d040640f84b708061dc2013c31b045a001c238846708163f2428486d5180a009c18283b710fa0a940718b0b011103d600c841900be1c040238567046e156c2a8853d0db61b743748493092a122c029801908ce105407a8c711e4a279207acbe512ba272c48d8a31182628ea02fc4950916014c00c8007008e159c2ad80f501c2017c11b830502020edc2f486e50dc617147a08ee91e95040673f8eac80bf03844df8007178e0d6c0be8305073e0f0c2f48c0f1ba637ac02f911481eb006420c80470ab6001c1828deb0bd1014e00c8f7d1a0a124c24a8019008e1cb41d5837f06360c14188896d16722b8401580a500a60222052c3e901e9014e24a849306fe00644e0855100a60e941888305045a1cb400383b3059202fc5fb88f3014a2654654820d13fa1c142228ba11c82018c5a740f59aa2305407a820f19d223ca029c2c100a502962c18141099e11d402fcae30821014e2fa831e808f179c00cc12f0216012c246848b0202042c245848d00a60fac097801900fe))) (q (q (ReplayFast.packedGroup 6 0xeec5cc8adf0f161dec0168515047e38bc4bd874b1b663812015c08105064364154825104a60ee41358649083e2e6459b8adf018602e4015802502662e4c17b83b70d3a398a324c28306310aa614182a88c8f225c41242a981d20aa220fc41f12f50d765438c57148d0b6e074825106ba0aa687582a905b517461a48c4f0ba119062898cd88c5b25144a089008c0709ac3da42af851e180c2b486030ace426c2fb85f91c32025c1608e77055e2fe41cf8b1a8c272a9c5578a8921a226ba301c519012e0b0430186710f4e386484d856b1bd239dc15785f90bee305c1f48d9f0b0e3d9c7e84611a0de0d02255c2c1012e125c70c82af1cee1e9c04084ab01c2363c3088631073e184c14784831afe3e32309c61309060d04177461397f241b42b387028c23020404b84ab1b1e125c70c82af0a320a3c28c808101c21e9c1c784011742102c5fe8f8c8957125c70c84aa8c0719c484d84ff09570e9c73b443780320a3a1c5cc6d1985097e29b825e859b2ba40c28b3c858f1b84457407780ee1122154c08317f10a5e310862d0a1107e611087ee834333e469c4169891e11520a1c1a1076d04166cf8f6f058d03e62e18d9f1229039e0b48d3f1c2503966e7873d0ff604dc3d940b5816a1ca44bd40b591ae25f2021c36d00860ad470586b501d2041416b80e5028603e4301836d01d20ad470582d70d6a03940a1804301f209fc1078b01016a3064859820d1ede08c40618db9095627f420840b581d20ad470586b501ca2c0415580e7016903e627784f7180615aa05ac0c30551010e5ec80e501d2041407382b51c16184c07c804315d22b9c2eb864715a202d43e987ab086d010e15a8e0b0d6a13dc082820903f20a5c16680430c822d72166c61103f10a5e082802d01f2175c40a879f01ca03a407382b50c261ad427b82ab052203ac10780d301020db41c5864705122d5c14b895313ae0f9c4f182cd0ece1dec6d9848d1425191e35a84f7041219061fd8b05160107e607280e9020a039c15a8e0b0c261ad427b82ab01d608241c581f9008a010c5d68b5b07ce0fec580835d1831184e1358e37202d07e607c81f88c2303e47db4603850a138e189828288c724fc3a587d90cae118c35184e28bc714bc43945d18dea28fa2cbc0ff1641162631d8e4e89cb1394706457d8c1e4112014c0ff00521c6c39180650002309a199c333168112467678ce907e10d262db82d0846f08dc82e89a3056a29cc1db836d14fe02044b78493091a29dc53c813d02ce12441a9834913d2294c2b488dc846f268c1b9808106ee0d844b78215068a0db453f8a731f8a1e2c3998a5302ca0d1410a8189027a08dc53b44ad8ca21a2a241c4f90d9e099a001c0330eee3774001874c87f712b465642c587f60b120b5c64b1f91005e00b8482821f141c087414582d605122a5c0830a95015e1b680568ac308bc4bb41c180160702060c22f0181143e1358a36890700245f9410f89f2043a202c3fd11150b5628484030da90b163238478852b1bac31d86d8846b401c1b680070df21b2c30f8b6882fb158411a405780ae101414a80810afa08c425b809701063d3c01e82c505062f6c5d9828f04a6145c2b48c0901861264012844d02f90b162028057096e439c041868f058a10345fe850f05aa165c1f884830b11165e6018be88a1f10143e18056858b16ac02bc40500ae0b140418c4080af015c5d084fd881e12da02bc4c500ae105e873903480af40fc2be8f99080a105c14a80f90462020c1f8810d00ae10345fe84fd10be0f9c80b861289fb020c040848b0802405c42484fa88bb11c47c14417a1b210166cb84b685db0fa45cd42238dda105a0fac51b009616c20e1c2230631063e041804a82d3143c2eb8c01176d043e3248894816323f40878e408133083410481f48127083c19f88fa80ab05642388d6b0132104405885a50b4e247423581c30126038401c8c05012a001c2458019031e178c1a081690ace177c2a885e10d2e01520c7c15908e235ac04c84110032122c05885a50b36169c049859d01c200e4602809508e611ac0038c0d07de0c2c6e98d33076e101434b825910f105a62f183410ace177c2a885e1106e099a058c48b02b211c46b58099082205a42d5859f0926024c01c859d01c20254239846b000e02c418583af0d821adc22e840516ca21e452c860918da17420b4c15908e235ac04c8411007226fc23581c3000e05a41c989b717e22a8410984fd174105a6245849302b211c46b580990822162c01c89bf0b3a11ac0e18c05012a001c053830b031e26dc5ff86e3073a2e8472088fd0c2a0bb47b6859702d2268c48689b3114a266a2cbca81157a24f44528a5082d3132c37e8a4b02d229ea176c993042a0bb20c7cd6b01321044058858b014e04dc54f8bf11542084c27e8bbf031e1cec401886d0b2d13f67b684fd0df905e60bc817c8bc70fc41a0853907cd13f621989ab10422a7202ac2df10aa004c02a880e88f7325c19e445d8bc641f222ccbc3177e11745de442793ea42dc43c442594ea012a1c9c6df0dca177c65d4321800e26dc25a43078102001c4d442c788520b5c21542939daa1052123c6750cce32ea0fbc08109f5027e01e84b680af0a0c147403d8d821adc01e84d9010603e402b846d075e0c4404f8475091608dc15188990c9e0c1c6ad90d7081a) (ReplayFast.packedGroup 6 0x1254247822918fe26441908a0117520c62114c0050102450c2e7822919e611546cf869a845f146c11786c5031e3d1c0b084a909e618c424a8004845f00140d285a707de08bc28d83eb092e12545d88e792076093c5c6422f809a146c00281a5045e17040cd8497092a120c35d86af03862b5419c88c4845f08bc27c826709fe17f46ba4483890618c2315cffb162d1896040828306fd186e69d8d4b11d10b6e16d810c857f02bc15f45c18b823ba22f6ce1f210d149e236856c87830f0466385268b0b16042c286768b9713346b745a18c4a186a2ccc41908e21ff420a45358aa21e8206fc6f701bd14364a185c70b962012108c413082a1b2426f40a18cca19bc5c1409d813a0284108406d802600243c9806d1d8630ca1cac6f30de2289a101cbf1072a40ec4e540d381a6080a23dc6eb0fd61a9a220cecf205e10ba052c565085617ec2fe80a487872a8409e8978869f116c8208c6316f5070e35781c2868f15a42d040a987e202a46f6432b91b6076a18ec0b3134d0abe36382ae83c717b45c641d983b2078c108430f8de6197c3fa879117c10bc637986ef15890b9e6fc877685c336bc73242bd85721c2a000c2bd00010b4e28b828e8567069c170422592260d3c11242ad9b3e0aca155c31d088109764ad826683772d040dd8afe844b246449783471249070e35d86e6823f0f0c2f440ed8e263962065c24518e61b5c195400181fe144c1f189730e9a00042cc40bd817a055468640bd819605540e0834501da02f414382590386047c60c41c3851e0a1c12c81c3023f0bd408f85e68387070c0ac849883d330641f3853508f502f605e81c181da0d1411286cc817b03b41a280bd02b20c3c60c8498817b05542f383a70196055477c8d370a3602f41868345051e08941b68007076a166c4dd820f02e63a4c20481c117a102f61a2815501960a3c1b68007006a02f4879847881db0d140aa836d000e03b427c84ff09e22102076c36d000e0d140aa88ce8197055406583451191032e002834506820d140658155000a01a2065c345044a18ac1d88b1104b609742e281e905be083c0768f29023e0d14315815517ca372c0658b9083d305542f383450c560b4c12e82e7183212640ac850d063105561d88567068a08942b1862b000a0d0458881550b8a16fc2ef8ee9074e0ab40bb80510c9505562b18567068a0894588862b000a0d0429781e904ca004c0bb805102aa0bc4155864b0a2e178441b464b89da2f920aac567000a0d141a0852f03d209942b1862b02ee05541b68007067e0c6436e82cf05ed07a62b383450ac600141a0852f0c5607a432586dd023e17a20f4c5670ac618ac00283450682096c0aa81e905be03b444f8b9083d3159c2b1862b000a0d141a0825b0a5e0b4c3408c17074e31c420a84110196025c0f488328d03159c002834502aa0d04297836d000e1b6c2c282f7063218043d041558ac6078c2b38345000a0d04315815907d2055429781490ffe12640bd84c103760842315c3ad0fb917960c28950846b159c2d385e50c5608d233ecd530e8119e61e180e88ce716ac2cf86468cdb015c661464f85060a12324c36d000e1c7a31fcfc70cbd18de01690108c6b1bf449e414f832206647ca80070b3a203c028814e8c3301546ca424f970e2e7c5aa824f1735177604b8d8e86630cc419c82848b9f33dc28f43ff87fe15922e6cc7d04c901c60388fd28a6f0ce429b8267002a43522e4c36d000e252a2e0c2cb0e6a31b22c7cd7b0f8d046e289811b0229131e35786bb098e2cba113c227128d0c9e19382868b1b0a1c147804d1f1115b635f86b30dcd15660198b38824f049c4b3451585a620ca275cbe304cd0b7652e853704ce286c16e445f88be2ce224ec5c5170240bc1a04405875a264a1efc3df0ce20f0c1b68007080a233a218c4690f31101630e83de87c313b41db43df8ac60db47f680190a990d7604982df0bc50bde28c906d0a110b660b08f4709e6385a154c0dd086109ce29b85c0846f1464338856a844f20e416c413f843e404a08ac0330cda0902038c081000e01ec03881f882073b3c81d40e987d203e4060c3ef068102de53a802b80562804516835d005602041548103148e25ec55683531a2216443c587890f1a1ccc3bd875f0fb602dc54d85b51fde04fc55580c1091a2a8a060c53d010225ec1a9811501821b7c2e685c912d6297c6de827319c9030607480c1014e1272060cccb057d02de040897b06a634443c4875f155a164407480831b3e2ff42e783df07c20fcc11389ad18b6029c05b80c1057e0a441714227810225ec1a98d110f1e1e145568cdf080a2a92081c10305ee1cd474a846d1805040e1dc82f70e6a0d740158a2d05521bd404084eb148e25ec55183531a221e1c46e8a5f0c7e040c5528227153616d43e48687075208da113c3a9044d13ae24682f68843173c52343b98106368217bc08106ba00ac1b68a2d05521a741dc856d022a15643c587ed0f1a1f6c55585450dea108463386d70c6a18dc2ee858f0b1a238c27542db80860442154c36d155109460418618847f009422587de822b08744bd402b86ba1cd4523802b06262e34041810d05b60d141dc8081016a18743148627055e0e2a015c4b70e6a0d7452390c501064364154825104860a0c1dc8081134200ac01c8f2d1fee0454135841f170a)) (q (ReplayFast.packedGroup 6 0x35c2058c09f01060fc40c68a7501060c4c141809f00ae10041fb8c4d0205027e04f8313013e020c1b682830162027c1b6808305061b0435b8b2f0cd20a8a058cc3f088d027e058846d013e300c370884a813f02c405a809f01060db423686dd0dc22cbc0408f650122126205ac2a30163145c041836d14ea40fc1c984f5201612dc06180b91806309433680b104563de46ad86dd08f2076a058c36d14ea020c28b80b1207e12dc06284f500ae356c0a140b194ea0e4c1b6903f0106145c8058c03184a19b425b80b9018603142078bb9111612a427a853d0b160fa405883b7199e055c05a8109091608343878e2d0ca502d604080a706da1264783847f069e02d430986f5150d055e1b68a75177212dc20780c50a2e0e4c06180b92016300c81f8c250cda0fa40588703170502d6053808106da055c1a78613016a067c10a897a833f116405b85b70f7a2a346b88a8482af02041b688eb08b2184c4d2819f0f7902c61b684f5207e015c040822b1ef232cc36e886708f209a4058410986da402c27a903f0106015c08483b719f61c0c2458856826719c43d3823681e70ed484240ef840e3912037c0110af6012c7cc83f1006e012c008857b1f320fc4114840907fa103481f801900de01d403f8007085e08247bf820f1d362f446cf8bdb073213047778085078e312436e84991f8604cc23a406f809600442bd8f9907e23a6c114807f00ea367c00c86e50dbe1b8c5c8858c8023012c00c800701e610ac214820d041203bc36f85c700de3e642a683f105ca01fc5e880850672103c01b801102ae0d1a008c4290a9a1b8c079800706d61d64008436b88521534372842b041e0c646f28fdd09310d1e1e38eee867310a4372842b041e08246b284131b3a0ce424584891bca0c6219cc49908ea306c18c406f885210ac1078209041a2c246cf806f0916124c364804b0672367420943398d9232d4372801908ea306c172833f20ee00645ed42e58dc61b7c1148b2f07e101be584801900960ed4214842b04121b7c1e386c9041a32d4077820f1b3e041400385ab042215946ce8d8f20821b44794907703b601ba13dc95b0b99097e27b90e2837b283c4f8895112ae06f407a878a80f70eac02589c104be0fcc20889f1131e133c03d8a0a84bf012c4e085d3096a27c44c78071141605141d98a10828b34ec6fe8cde80f7105420880a709b243445084071899e427202ec05d13e2021402e89f102a201c41ba86d080e301744f8807b0102001c4d4807080bb09ac24b807b0442020402e834513b605bc3028f95006a08a41f7903b009a097c1f58b9104ca367c6e5812c80bb09ac0a88221028a01745ca83ef12ea41242c9846480bb05141358497152a01ec29e8545152601742f3822915bd01760a88081000e017452a4145892e2a540408019028a14f42a285e71525051613d8497152a123c5478639076a18fc3f4877904de36f40a2427b892a180c24b8a95091e2a3c543835f14ae0b9413d833384862c2a172c6390eae1d543dd87f110de048431f8a910872135a0a2c35f14ad01ee24a8a8702a20e9c1da8a73152e01ec7918a91114e05143c28a5b02e3123c54741458d06200c1c28497152901ee24b81df098a0ed454b83a714e61a0c1d88a25066612545438151152a0e1440187fb0f0a1dfc26a8a910366129452d8cfd187a34ac21c8a8f05220b94521814502e2306441388f118f601ec11489db16190cce24a8a87068a0e9c1da835f06f229cc54b8a57152a1a0c307863b0666131423d43338c1e054479188a708f502b637d80ac85d70f7c2f340b196a602c417542f18dee168216ac36b068d0b1e2e18648829f02040a742c58dba14da038c37500e103e62b380f885371b6c16342738cc20e2a11ac20b066508c62248c0c845f1bd417841c18ace19e20dec21d0ee5005e00a8016821f13c4087402fa04a00ba044c5590111007600e82d4831f158463a415d86aa36020a6d0b5084d027e362809e829308c428e41258dee142a048c5ab0121048e0b7829a806f001c01b819b00320c5c185814d031e048c1da8149121207c401283eb07de049474d849918320ce40e08b8c824b001c464882f0a1a12a46bc834f21a5048e0cd814d031e0c5c00c8007006e08a42d68af102ba36547c183eb07de2f6c0928123058a2324417827304d2367c0de8c8709be102400841bd800e19ca091c037033605340ae8125045200645ed83eb1f06063c6ca8af10b5a001c0de81230d921adc3608c0718fa12cc1348b6508f106f61f78037033608a41cf84991cb6196c0de86dd0dc21b9443a858c824700dc0cd814d02ba0494091822900322f6c1f58f83031e36542d683b7045e1d840828c0b110a12e2117c3b71b2a0c2c1ce89e7163218b45c6414d831e124c117815908d611c418583170032001c01b822907d601d41f78bdb029a1b9436f86e30aee14cc30487df0a122e8c5d38ba1171a195c65f88fc829b05640a6830b062e001c4a18483046a0ce2241c0070672418c5a483b70e1e0e7219ccba3174e39745c6422f80aa0534238822919ba2f42114c229045e0fbc3da80050336125c24a848f06420bf45438b8d06aa2aaa190ca0f049f2e345d18657174d00ae2648475005508a60c7822f0f6a00148a1837d21be1b04865903f000a066c86f86df0dba02048a183eb00fa) (ReplayFast.packedGroup 6 0x188c09540c589f20d0424e80c48257016c00386710256131c2128903219504ae1f7805b000e19c428c8495061a0c4c09585090a6a14bc0a6846513f62e32095c67106260c34237841107de13dc85b857f06820316396835c80b7078c189836d07d2020c04086710a32182c29e8143216a028411b8f3b05de27d485b81cd004217b4208852d018a030c05c894d080e126c0b48bb10f4e161c6e2845b08e6016c0af820b040e083c25f82e3025619fc09a8ad71ffe0d345b18aed19da0aac57b413581020db45078a0d093e07944fd865d0b121fcc4ee89d9129227442f8898a80b7016c3a18025061a04d20b4c0810c5e05a4346849900b608fa0a1c1431a0105a6040862f0932121c2934143862e19c428c808307d20c4c0f1804b0aae356c7b280b901860314040816902f211bc311841113ca09cc0a18d5b1e9e06ca0bccbb1093238640bc41699eca020414b862f0c42424c24c821b061a0ebc040900d082227940b486cd0791078e06390c5039b0db40508021083106ce11583c7061a1b7419f81da834342d426341638ace33a404f8013095d04ee297856721c605540f140ed9856090206fc1e3067d036606c83b501950366065822314ee2aa40768a871266087c0038aad0d06125c4bd80d903fe07f40d98aa501be13540d081630c1621642c5813a8343006409d41639b4e0684693816283431a4441785550d0a280206fc7c10f121f9434186f5014e037c2198ce70c162a6c0318a010ad2349c1bb882e81bf0e1c0678a2c81b3088c53b8aad01da032c3418a8712661f043c3877f07120a4455483b101b2291c21980de827716f40b140df993a2a6a065c0ed150e24cc1118a77135a2aa466487870efe037c5568d3905220edc21282b50f1e1cec3c487e5043e001c065813b034207ec30586290c862a9476e909921a506860d5813707a6073209dc1a1155224cc0768a87044629dc06f83b7056a032c4d68aad000e07ec869861d0c52387c27940cb935a33243c3877f155a34e41488dc10f121f940d5865506ee0d841bc80cb1402297c4bd8aa5031a2f1417486430276376a0fdccc90f661e1a0d0c0ed0446037c1db8425135a24cc0768a871552088c53b8cc90f1e1cec0d5821f026e07343c3877f01be068455640cb8f0e1d8c3c5877b068a0ddc1b083791402297c4bd8165019610cc53540df81da2a1c554822314ee24cc4d681ab0dea001c31383b3145a29842948433098a2a6c0fd90590b16037c3ae842083f72aa433f81fb1b363614523422381da088c0bf83a705060ea45564283935a24cc5438aa90d3a34ec3c4875f074a28b42c88a61104210cc15f8aa515360a4434c81c519a233ec458841f162e103c1e44223892e25ea076c223148e0eac0768a2c844741844d68aa9075e2ab41d58223073e29da111c1ab0d060362076d061135a24cc55483af155a2084552843319aa2a6a06cc9331ada28b206ac1ab06b2018c37582170c72059c6728c1318523044076872f0a7e150c30680d501b21dfc6ea83d90ae634e210acd690f0d08468318d171f2d017e02f8da884131abc17841cb8baa1a7c40341c380f209840288440837b3b8420841b183da36520cfc821157505a64a28b8c8097159c010804b000e15a400c8519062e1b140fa84a91c2e12541f483ef07fe159c0b4417388662a720b4cb8d15c22ce40c2897882af07144c34109a03e2b9a079caab06aa280205ac4ef09fe15ec2b240b1810e1062050c46f0a3215e4099409f8ace3b3c07c40918d160a5a00cc021003100f624a8168804329d4058809f0106015c010848b07e2024425b840d018a030c05c803d076e02840e580a902e61412050c09f096e020c058876f01220314010849301022684245828b037a282201ec4b700421b1401e4091813e020c01083f109160db41d781088043027c041802101620a3a010c02106da02c404f8083016a0244204840f0142135434c80f309760eda079c4c50a1e272c50680dd9422275411189e881430ee4108409186da008404180b10122385c254809f0b16028404f808306da00841f88091010212641f2888f09ea422420980c3073502d6041809106da008427a84a9013e0fc427e80b501ba10340618ef707ca218a06ec09f01060204670888f097d02d627e809f010602c4010836d0122385c254858b01434224041808106da104c05380c5069e02dc165850f016a283a048c02106da024427e80b120ba008405083b9010602c42468057076e29940c6836d0952027c1a781b114010286058808305a6020c04f83f106da008427a84a90b6215ec4068083013e123464b82888123146c05040218162027c04185ab0b3e02440108ff501ba022c3238f870385008604f8091091a13f404081570042141c07988e718ee1b1426441578dee167c2d580b1013e020c1b6808b0c8e058429883f0812302c4040849902ae1adc36086c508da02446a2802101e621a20abc651054502c60ab83af0161055e05882a308da1adc041831302ae19ac31241578162020c1898283013e2d9419a9017110502c60418313050611dc041810d14ea0db4041831305060c44128809f01620fc4245849309ea015c040840d0172217c0ab8bcf1ab612f41bf415794ea0db4041809f07e2122c084d03f188d02c627e80b1174102d6501898d140e253c4ff86f1042a)))) (q (q (q (ReplayFast.packedGroup 6 0x5a653a814f85b6272a021c02103ee29d404189cb008604441b681f70042030c23b8a0d010602041038109009e20a409b849321663fdc4a882cd030a175c59d41378102255a094c3a513d1042e02983e081ef00ec50640f18bae1d243a387d70e12139204ac0270931014e1d980090df20ed41b6805309a6038426c810b01e2159c2ad812921ba33a41a0801f181e03dc1b689bf000e00242478e3308a60254891838d0ed504a61f780f0821700ec029836d076a134c4df80e109b2159c2ad856304620fa408385db0c21041e24c86f906da001c6d7817b095a012422b8c451a3903c67af805380121be41b6800700a630b473e85e881df0d4c65040df882222a420c40a98c1e3f6204dc47d2241024e04188f9067501de150900480eb1be43b240698012340a02cc009185d015e1f7803b8012179a01bc021006d00c6212800902fa145c0b4856a80471a0c2dd401b847242e40188b2c801708a41f840098b3616941b680070032006c2b385df0bc203042a88535003e18040048d7511f622cc18c88531079002600c85a50b3616a400d85df0bc203041b680070a6a159c2ff8601003e070418c8009182e22ec52c82dd002622cc1d38e6710a610b45784009803216942cd85a90036159c2ef83ef0bc203042a8818f06da001c29a8601003e002418c86e10536024c2dc82df01e2037c0938417017a1172004c36d000e002400588bb0a9e3634692401b8032008c5d9803b004643cc2d4801904520d04034853900b22fbc00d848f1f1a06646848c5507f20e5c6bd401b8b3616941b680070046006411483410a7214245a4806911a217145f78059007643cc2d4809b0036002c02b82b105fe02a40f44057845200641a08c9d16be01da00dc1270036028c5b3403b80462d242cd85a506da001c00c807500ae08a41a08069007614e402c8bef0b8a234428488cb00360b1c5b38f8d0146026a02bc07500460f7c114805680eb019c011c01907e208a4143808500ea0db401b90f30b52166c2d385a5000e008c0778b8d06da02f408340ef8e020f1c0778210820f001c3668bd3065e09640838498815310241ee80190152081c0858ea30659042e2048fdb0153166c2d2836d000e00641a085390a1216a44dd82ff082e0a3c1fc409b87d2166c2d2836d000e00641a0853900b201dc24583e710be02a4136908a80ef166c2d2836d000e00641a085390a12016424c848500ee019e00c8bb280af0fa400c85a9081a015c0338499090a0a3c2cd85a506da001c00c83410a72142402c80778a9e0bd4133406787d200641a0848b0215015e1f4834100b214e47c6814f0da2422a026c49703fa0d141758ba31736149432a812909f615243e787d30e0e1c640268ae1051e0114718802d141a10cc033404d8caa07f45d18b9b0a4a04dc59c834509f6147c0268057006e2e947348b19162a0ad4705882b07b6041404d405783fa0d140028e3b174619540948b9b0a4a13ec2a487d50e9e04dc59c80771632384c1f18ba500ae3a8203bc0b900ed07f65c68ac107e104de09b85591a8107ee00f903a83cf027420341e58c761f320f1c6dd08fe2d420edcb8d04de180c57041cd8cc60c0a0e3c61f095106ce4e585911421068637a8395145105e6289824082d314b4295868882bf167430c414d9ab6312c0ed41438106007c3274133825a15d425a40df81be0cf2095c01917c9034612a85ba819b18dc12040c587d20412052c1a1207d024610f891a80b71f141bf401f86260c5c28c805b000e007c1f480c5019a188c31083ef009619c4048803b02550246338851900b6001c00f83e9018a033431185f70bfa3a6c6cf855707de024409980a5001203441348daf087503461f78285003d02963118e9b000e236c05280d108160eac5c6845f069504ce44f81dd03ce0caa095ce9b12c2271c0bc40cd87fe05f2062c12b07de007c062804b06260a1416480cd017e0ecc18b81330ace0fa402d80070ce2146429e8703028611bc24a8623082205f43f38633153e04b446f8978828718c40bc881912ea05b41298dcc82670eac095c01f018a159c025805b1c162fc2062c0c5003e0fbc025812b082a11bc18982ae8257031400f85570ace19c428c89e51c92134c095854720da1c0c1d5873e82570c4c5ed40c58122007c1f4804b0255028610f8219121d024628c867117620ecc2fd84690ce214645d8801f00b6001c04880a121fe424c0be40a1876a26fa048c4690a3219c45d885fb003e012c02d80070122410c23f841508321af43f3817c8123007c02584d30831007e02d80070ce2146404883e9003e2ec423484c70142041415380c50822137426989bf21fd031604886710a32007c5d8884d0143007c338851907662ec200fc3e90122007c05080c50257104420c82c1020a161a062c671216e016c00384c7084a3e6200fc05b000e19c42a8801f098e10941c985e10b360bda00fc0c50c46154402d800709fe0fbc2fe8313093a0bdc37c85f70682178c5e383e9012219c45c6812b003e12ac24c8daf0d9904ae46686cf044903162a880910a3217244f2841108de428c2f44091812204ac1f786710a3218c473c81330bf217dc60b83130189024602d80070ce2131c048852d0e5a08da048c05b000e050c2a88090828719c428c8f3b0ad903ce0798a86826b20f40a381c68257) (ReplayFast.packedGroup 6 0xb8201cc31107de0d0401c81530e5a051a01cc09d0072159c1f7834107d215442b1812712d22bc2093c59904cd00e609a809d0ace0fbc1a085510ac600e40af81770dba1b7c0c8826504ce3a5c09341918ace00547cf8039132a0c2c7ab41778ace0fbc1a08551185e098c67481771e520b3c13441358ac602742b383ef06220d0409a83ab00aa0c440a9c56707de0d0404e856312d204d609a8498828f00e4297856703c2075c09d84eb1f2a2f8c09341358a5e0c2c60c906f1db223ec0ec8af0813b12540ce856702960fbc1a0852f02a2051c0a987ff107a071441e81990322054420a8419013a12c409a41c5838a0ea487d414b8ace06741f783410a5e05440af855b04ea1b7c36e91430072125c0a382830296168a141c56707de06741a0830b0bc509d661782630bd60b3c06341b3856a06cc5064273952e2b0c1de8ab684db087c03b411d8ab2036c5b94031973e2b4c08e4007800e00c2010c021078502460108090814300840504133804204ca05ac007016906c601081b080bf008402f40d9804203620dec0070379032e01080ca8413001c1044011804200420afc02102bd01be010806e80f7008403d42038042080a134c0070a69096600383fe84af008418e4255804218d2129c0210bb909460108d94847f00847374239800e0aa211bc021086d07e600381f882fb001c0be4055804201520fac02103e9022e003808a846700842c1415b8042056a023c021008d04b6010812c84630084515422d800e250a115c0070e3d08960108978844700844df4219800e2722070c02101c1084e010821284230084550420f8042434a105c00707e9081e010888483ff008444041fd804212d2007c021001d02ce01080b283f700845f841f7804242b20e8c0071db906a60038e9482eb001c23c416d80423c020b4c0071ba5053e0038dc2829b00846b5414380422a7a09bc00702d90446010822c821b008448841038042246a076c021123d03ae0108928818f001c28440c38042248205cc021126102de010893a815b008449a409b804224e2049c021122d020e010893281030084482407780422432021c021125900ae010893c804b008449b4007800e00861dc80830042138c010808100ee024c1bf84b701060db4063809b0e060edc7a78d5b004a0be41948cfb02ea1f8c7034025808600ac0818024805712dc03b80210102024c1bf83050136031c01580190816020c6ad8f4f076e0e041b690b71cc20e745898ecf1c162e6c5b98e09173900ae04184b700ee0084040809306fe0c1404d8d5b1e9e031c1db80b906260c4418d804300320db406190b7082200ac18f8e61080e0e743718b131d9e421a015c0210032020403b8093062612dc021837f06360c1418880c70136030c208904106da42dc85a80831ab61c0c05c82cb05f20ca401580b719f60fa420381751f5e11143ba409b896e031c010808100ee024c1bf8043075211b434e802106260c44182831b00320db404d83351122030c85b8bdd0ab239dc59c80ad01bf00645d240ad81b62ddc5b780ad16f9036e15c80ed0539030e01080190106371c253872506c60d6c056c5f30fc23a9a04dc0831615024e010867b0042010c1b0903b17de009203bc02106e612dc0638083045631340498d5b1016010c03b864d08160db485b8e6107d2036a049c083189a08ac02180831966124481d40778086131403b84b7017200840418c4d045600647a78d5b19663a04208849103f602b203bc0830456008400c82db012601dc25b80c7036d024e25b80c7146901de11580831e9e356c08884b70042031c061889b130636e2021c4b7018e024c03b804300420204236830506220c4c04d837f0636022204dc02100321bdc3b2866b0042006435c80de80ef12dc06380210172006407580771396102c1c18e0a80ef01dc021802114020c4404180812082117c00f8627111d01de0418f4f008612dc063802106da283400c808108b61364236862f1116421c4aa83a906220c14638809b07f20d0c2ed86550cf601dc4e64043942212dc0638081026e268434e80431e9a0db450684b7014e00841a2810d05220fda09bca750125010e01080190106010c1158168808712dc063836d141a00841a284b7014e010c14880811342043634e89f1139606cc5c48c60808712dc06380430127020c11580210032053a021c69d096e029c0108345010226844f8898f18c21e3c39d8cb703a227a40d481ad14161a641d288b0804b020c1f840218042020c7b28b8d0126010c04086cd008612dc05c80c3021a1944010808301020a3c0a1833104ae009400f885b0931043601080831d1223e419f82f311fd024e010808304563ac40868f65029a1b7406188348087204c010ca7500860fa409b81050126008470541378126008470580430042024c04182db04562e3409b855d14ea19d43338f4f021a02041b68367180607a47a0854715e611944144093971a29d4021801f0102024c58883d10cce124c2ae85531e861e8c1dc8a75010602041978af11f063e1409340938456010c049852f07f5024e1158a750106010c1f4801f0102024c18c823320ba0d3447b8faf0a960944012409394ea010c040836d0616417485a8093069907a673b8581133907061f481051c15063e5c6827515c1010e041810d03ee0084021822b0106)) (q (ReplayFast.packedGroup 6 0x13ac5f18cf1044d01460a880990c8a06d4264404b83e6410401bc0071552280481d84a71b8e1c9412186a31562298c45f8a8c80170de4005837506be007c29e8345044205440d28495006e0adc2a88a0103ba2b842758c58806f0ed400383b1164e043a005c375076a007c00381510e060bbc0058037034a123c24a827720822b4c701829280170dd4177835f003e0544247849500f2083c820800b15a500de1ba835f044208d45a081bb041a06e2012c0b304da095a008cac3157e067c05b400b89aa1142003c0110d3a001c005845b084a00642d5859f004a2f6c36086b718fa031c2f7803707de2e348128ba715c2185c6ec85ae806f09ac00c828f006e15641278351174d009600480190096071c193401180b6002c0038495003200941d68009084a01441128211042600440a18bb31742132c04a808b03ea11a43d48f6d02e6095204ac009006e01545e583f0811700645c6824f07de01be59c8067830a2b8202dc0250022002c003849500121094237839f081e131400c83ad00a2089402f81fb0422084c0a186150b162c6407280af01d50146004806e804b0094004812d004a002c24a80110012022c024c14306ae0892012c009004a019c00340118926002a003c425000e002400581c7002200642398495045213ec5c68ae10bca2ce2008c00902c2053c0e686630149001e00580110012124c17790b7000d004600c800b092a13ec249832080171094008805b0012002c1f48247004a050c0ad8ba680170144212801100b600242548019009208a4005809507ba02742d98b7b071e1024506820317fa07c426284df1a32037204ec42500220124005809507ba014402d801905f902560248229001200641c781fc8093025402884250022016c0048019046e2ecc01b8085004a41045c684091672013401083ad0e220c6478580490d99025602884250022016c0048e55012a07ec03383f1006e41042078ea0812b0024008806f80322ecc012405180a20fa41f58019046e0e3c50040518022014202dc0090a360b62028c009041e009603780b503e9004621280090032162c1da805b0d9202540128217015e014455480cb041e2aac04e86c51b3e04140088a47081a16dc432862b14ee14f41d18fe9150d0276004842500321b2404a805b004a02bc0288aa9076a032c555820f042e0f7455184990c7202c4543815d17662802028cb19076a0272012c6c9076a1094041809f0012026c04a801901060ebc0218cc90f1e1e14059858b07e601440408497091e02dc056863909460574012809307fa021405c85b51fd214f477a8fb080a3002404d80950d92020c1d7804319921e3c39d8425027a014405c80e310620092028c095010604f4004809b0d920ebc0218cc90f1e1e943c587330166162c2da8fe90a7a01441eb83f10d8a00dc82040518012026c2da859f08463a1c10080c3031201441ab80b6812b0ed41d78077135a1b2421280090422038c362801920822dec04a815f006e11f4246848f043623ac3ad40e3876a0ff466d909f1c7206fc218809481631bec610409f882602760af86c52081016e02d86c9084a28b4247800914720ed411886c5012b2dec8208e3d02be357202dc42512ba0ebc512808b00b60d941a985691395022e00c8b8c80b7006411c836480a300642d58209011500be00f828e80530fac6cf401d80120a0200bcb8d07de0d0400f83e9001200e4247855b0aa2159c246801502aa005c60c84c11b5e3cac0e886070b7e17a4380801d065e0b0415340178012098c5e386cc802b32f401d805b012a007c00b8051228605fc00a800907d2031460a912b1b3e03e41068d991162072420d830515c200bc00485d3079e00a458c402f88162c2c01740958ace03a202dc051002a016c01d83ed1abe305202dc051010a1ed200bc03b0012340c074801f00b60ecc00b405b8ab609a41f48258802f170c00b8057002a25b4115802700120bec1d88c0f054a113c04e4051801200ec2b3800f01d100a607f80290f5a10d200ac009007200ea007c67b0ace047c1bf830500b6007c013855b0aa202c4071809515ea003c0bd809f19d236641058013002a014409381070efa13b420a412784322dac07082a6801f0fa428080e3016219ec2b3811f060a016c00f80270aa20fbc01c853d012a2bd41bf825b02f63664105800f0222041c0ab83b6801f0d1444f810f1c160a9c04b800f0a29043e51e8a2d144a28ec30790450205041e0888d9904160edc26f86a5031a261c1c8878081c719ec2b3811f06fe016c00f802707de0d1401c83b1076625b40718995012a1134225818d09be22d41a78083113a2be2071c3a5003e0c141d8811f00b6009c2a8867b0ace2bd408880e302822b8c0ea40b18cf6159c08f8305003e009c2ad85510b8a17240588107074a2bd404a8111021e0502083c0b10ab617242e285c30b7e19ec2b3811f06fe0c1402d8551020e0ea409382651ea6239415341278026038414f41078ab6172436f867b0ace0dfc00f802707d20edc73a8765040e2bd4450895b020d02c62ad85c90cf6159c08f837f060a016c00f80270aa20fbc01c889f012a2bd445087ff02f613b4058411f860a007c013855b0cf60ebc38083ad023e172404a810f013b063426f8ba080b7156c00f805b060a05a202dc67b0ace016c00f802707d2) (ReplayFast.packedGroup 6 0x5c008c01900072e941888ba30bae2f641a28ae116722dc461a87450e961d1c3d787d90e1203c42708e0d0dd6139c29185210022182c3fc869f0c1e000c5d087cb0196060c23380f5006100461898ba680130024008404980120122010c0090041028600480a081a3002409940cb80122aa2064c00901b1031e0048a0c8183002451c40bd80120f0205dc009045d02e60048f6c816f00240ad40b5801204b2058c009044902be0048212815b002410840a980120bba04dc009041d026600481fc811700243c14087801207ea041c009216d01d60048eca80d300240a1405980122aca02bc0091369014e0048ab880a300244c040478012026a01dc009152500e60048a7e805b002452640278c8215bc5ce401595d61a8c5724013802a0184003801f00250056003801480272e9c5d28513056a004c0cd800504d608ec3a3870907d62e6c7078204802f011c2eb8ba2802b004c00a8ba7062a002400f838f051e28345d28001021100560048ba51646007c18a8337163e0a3c0654013974a004c5d086a315c200b428880db16e608fc20c4013974a2b840098b1915c20004188818e802700b45d2851103de102c0af8b9d056a15bc12085950e8a175c3ca8ba3047e2dcc21f841d05d9003e0828e48801300ec007826901161a2c009801f004e005c029800916e9003e1f7801f002a01d400b800f0026450c012801f004e0d142b1853d00a601a40048039091e02ec20c8051159e28cc07f8043005602b405480b6802b13fc009800f002a014c00481970346079c20a4013801e00e41f786d1003e021c0048053082a15442ad80150106016465482a713ca0a9402b82f50025015e0048053002a003c01c83ef0da2020c65482a7003e123c04380570ac614f40348b3f0175020e045801f007203041f7808700ae014c007856300d2178c01e8ad301e61d6c0414087a286003a02bc495001d004e2b1806913b5003e0298009001e105400a85f51c9201a4009856312ae120402b801f004e005c1f78adf161a02c2007c01300d2007c2b18551002e014c004800f01820fa420a8419022202bc3fe83a900ea0972009c009001e0ebc2b180af0012014c0348419010e1c0400f855b08e2030423383190026058c0b5839f013217243734057875600240078b8d0ac601a44ab401780ae002401d800f002d015e01d80172286002a00bc03b00ae0d0405a8053076a002420c801702763f4c15d4075801201d2009c05300d200241318261038613dc00987b0816b00542b18ef280ab2c4456f89cb0206018c4ae405380ae015402980090076450c00740538076158c00a8055003e14f41a2805300d2009c05a80b9004a00e41f481a3091e02ec064840b01a2076c05e8273004a031c54a88011505031e1a280a918c21e2c3bd8dbd018d034650489f1141e02a450840c98a7a01a405d8025003e002420884c9087204bc0688a0913e2032450840d1803e0d1429e80bb099210e40ed83450a7a02ec05e8273004a007c06489a7152a1334307835f0b262db2064c345015231843c587b90242031e1af8a6c817b2a3c0568ab50afa2ada05dcaab14022a1c041813f0c722a8a05cc0550076002400740b580aa00ec004800b001d015602a856305d60152058c993139628f45128a3b1c561e2c3c481030fda1f9403180d112ba1254516405b9fa602ec064813680ab015424a805a80ab016c1a0803b171a02f402a80690756255a02ac52f00a601a402a80e1003e33a41338087065d016e029805b007602be00b849880b7014c0349143015e02c44ba80b5068200ec00f805b0116178c05c840b09be00f426140b980d241040798b8c816b0c1c7e940b1815e01a4185803b0682022c2f140af8b8a3a5c8a1805300d20acc0d38ca9095602bc16081d30216097c15840af8012052c01d405d92e201744d3408181ce2f2203bc60f1c4501860f6815e808f0a3c1c780f6803b0ebc24b83b502220ecc1d4848d0926001c31386f7003a011c51c8a2d03f61d940308005016a35ec26286b9139609ec03b903b12ba19ec0778a2480c31bdc0038627075e0ecc00e876514720ed44c983a905aa0ddc05884c500c21bd44ae884f1dc5011e1d483b5075e125c2468493000e011c06c80b5098a026c03bc04300ee02040758cc9027a323a023c49301b2125c1d7804707520ed42468493000e189c37b80b5098a02bc4d189b1134e26d4663878f0eca1e1452d89b2815f001c249848d016a125c31380b9015e199c2ae80c715a6115480640c787660ea41da8f83029a05245f240af815e189c05c8007092612341d983b5092e03740638ad281bb3e0c0a68b188197175c50640c78c4e153437b8765132d02e60038493091a02d435c83af092e0ed408883b30c4e1bdc188866b01721d942298fe304460b5c09540b98c4e2b4a05ac6270dee1b2c0588b2b06221322058c6270dee1b2c0d48124814b0c04061409f8ba6068201cc0090071027637281e281331b94162409582a2167202fc17f00bd022e004872c810f00245e3405b80123662028c00710f5012e0228e00806f00dc005803a806f12540cb815106ea0de41af800b07620ed40258051006e021c5168a01025627ac81d405182a2002c1af837906ea12541d883b5074e012c1e2848f000e088402881df00b640ec04984d50d5606cc2cb886080b7))) (q (q (ReplayFast.packedGroup 6 0x561d58015004700244e54015802a1c741d58022802b0eac00a80238012257200ac37d075600741cf8005075616dc042848f06f600540b78fd3092a00240db8a2d147a28ec50f8a310c1e1bb479f4015891e00540048a1e802b0054011802d143229b47cd8028805b035c34186ed0b6e002451d8a311f36079414a87bb0ed212541a48c65145a092c12482990c1e394468781210a8210f421983d8804700240814015801228f2002c0050062290a002c009142a00b401b8a4f002a266c0048a151a761e243f28005148e008c01c4005892a00144b140338dea34ec307878b0f121fb43f286590da616ea002c009142a0014016c3b314a1001601b821d005a001452780c311560d5c6b3878b0f1e1e1c399873b002a266c7bd8a47006a292c26581ad028a43440e7808d0156122c0198ce5149100d60618007005a01c401a4037818600dc00ac3b1002900de0048a15006e294401686f5209a1e3c39d821f0926291c4cd84cd092e258c09e8c8d00730e94520403780120ecc50a403588662912002c26b000a00c61d5801580122852002c005002a124c5234015801228541d88013005a1bd44ea899b002a258c05283530315005624b8005802600b437a89d50186293c10f854506aa386c3c587530fda417c524848f000a0294199801480570b241d282ac8023003c0084019801e02dc018401586aa3562005c009076a002c51e80130182027c00a82330f1e1e143c587ed0f0e00ac00c80c1174a17541508087147607dc01a815900e2136c2458ba30822007c1f98c1f1c4611d436986390d4610e42508a2e806b28ec0fb8077145900ae005800500120152005c0150056002c5c6402b802a00240608007009e001c0158007174a05440bf81c900122cec01a830902362e2a01ac1511676005400480c1013e004c04883bf0f1e001c5d2817f03920b0c01b807d00e6064c08a81f90232045c0694015801200d40078014806b0ec458840138086004c4f8803500c6125c4b840358012289400980470072032424b897107662a5c01d813d099a02cc01a87310e7232341d28a72808f002451283b1134d00ee2468a8e8073124c0094015801218141d88958802700ec01c804713e20d140078495150e1184009801f002a2b4a023c03902fe017454a89f10a8a02d40239057151e18e463380b517fa0fcc66a8a91001228943f9878519be0ecc54b4047948616dc021803913e22a542a2804718e61d9c3f6807520be05c2023c9f1148600e41228a5706be2e3201cc04313e225c4031800515c100d60b3813d030d00ce07d87130302045c0d740298b6e1bb4341876d1af9006e5ee801b17810086007828c80372f245a2804b15f5005601e8318801f006c1358005001e00540108497171a0eac068400f803609ac002819500fa0fbc81d801507d600a400781c28043006c135822907de0082015c0090542030200dc00707de006c010c7bf003b0024060401b884a0fbc3df801507de2e3400e801b019e109403f808507d60134010841107560ecc02483fd01722e82010cb8d00420eac045402188162e3405f83ab02ea1b94214804880370fbc21283eb0f7e0ad45d18bd900361d1c384879701022ca200ec22907de005e3df80c6802b180c00c83eb07de2e945cd8ba31c1e1f543a780150622156200acbd9001208f2007c1230abe0bcc116400d8d4600cc17384e90c810026003800d056a2c9c004845b03622ce415a8b27001e07cc00680091c16094c01880c50041003e5d28e0b164e0d9c04b8009001a0ad422d81b12082007c2ac801d1746175c1388b551e3613cc1898e19002e0ac41d3825280132c9c15a800f03e6057c00482b5164e003c0f982531c150026004801500de2e3200acba5001a0074015400f964e0ad4030809500122e940078ba1171a2e8c5d384631671003e1f78039167200240338b8c80132c9c15a800f00da0fac01a8e0b00120d9c0828253082206f42688e48801f025415a8311006a0024008803907d211d4208800f08222e94006801d00e2110c20180af02fa164400a80db018d003e0078e0a8073003415a81c10161002659380a7174a003400e84c5081607cc2678009005726142c88050801300ac2c8805700a6011c868803b06e60024245839f06de016401c80d5018d00ae0578bfd00be26e40158abd14a206b406b867d02ce122c55b4035806a2e92041c585010502561898b8d174a00d400f834508de11a404d8b27056a382c04b81010129026e00f800d000a00c204ac28f07d6003c2084035801a007406585911559003600680071749003658e800d092a026c04e82b5018a00c41f58104801b116c04e809501ba410456981ff006a00342478497007a31dc6ab80a881bb116c04a801f006a117c247801f013a0ad43cc822301ba0ed42554035813a07fc01a803081bb06940084095856a02540038b26816f0fbc0094069816e01a206dc063008d02b600f8030803b001c15a801d0752353c04ec0071c15007600e82b5076a13641288223000e2e94056809b00420ae436386c307522cd4569809d03d102b600e82b5076a13641288007174a1a7415a86c707523cbc2c7811c8093012405a401d89b2131400382b517ca007405883a90b1d00760038be5076a0ad41d783a90b1e026c05680b519d6007403440d9842a331a018c007174a) (ReplayFast.packedGroup 5 0x3c5854003801e000a008c009001a03040008005021a0d7c219801c801b0c44000800d0756004c1d983b106260d1400780230f2200441608ae104f22e8c0078bdd001203343a281130e9e18dc5d280170cf60fa405d8b9b16722dcc08e8b87174e0f2c75382bd0ae2072c2f9863c80230b24000800d001e2b8413c8ba3010619ec1f484150056028c010400d800200140bf80c7068a002400783b106260eac1d2835f06f22f740098e3f15c21e2c3c3877b0a76000450783d500d600fc020821f1b621c4c4ec81ab1315000600c8001001e005c01783188003037c00c80250002004400f827f167209ac0078637201e1d243eb874506ea0dbc004800f0c6e144c00b8b87174e02240068b5506460c940f9840b101226845ce802701fa0f342b78c230d3e1a8412685d5011e3072006c009001900060078ae1163209ac000401786160c341828007003600a400b80050012125401e8130802f00a40028017014e003c02d83a507560ecc24b84950802140a014c00f0c6e2f74004823d0e9a1c645d9800f171a2ce45708dff173500365d3800d1741005e182801b000e005a00dc00f031d005e00b83e900122f7409c874d0e32003c01280290035005e007828f002d00a60008b25160637fc5944025801e2b8200ec9c302fe01e400e402180422e9a011c3bb1c7e0282002c029000a00940048404800b008c0028009139e00a61d58024800b009400283ab00120432002c009139625440b68025018e026403d8a01027a00b4002803101ae00a2018c1ab074227a2016c3a1193a27a414885ca8053031c03d8a0112a205b401285b711d21cdc3b1871305a205940b3824313c242fc504402592a2004c0048023018e009450889cb131e00a45078f7b00f62802014c02312a200945088013131e00244e583a513d206ac30d84930191009600483b11395008e00483b31395008600387b100d1005600e83b1002a004c00e80210126031c37a8a0f209a1e243f28a11092a100450088d3025100861d9801d8012272c24b8495002a0074004808500460ed44c9800500520014004801d076a0da40128103144a035c0168031004218cc36983a903d6036450f4021801228ec5128103003a027c1da8025000a16dc32c853d0042090c63987630f0e02f2018c0250fea1e4405e402d945a182c00c836915a6123c13e402982060dd406b8a251476262450c85d10c7635841874023802a00240118085005207240a8849704422e3c24a805d1312024451e8a3b143228b430789d28053002451e8015001228940048993000a00740118495145a0dd469d87870ec602142db8497020628ec6398d610065)) (q (ReplayFast.packedGroup 2 0x21a002c003001e2dc2001c011001200340608001000a04340bf835f06f20dc400580e10866270c001906f1afe0052008c00f0022006c00f8b70803700240078ac7001a2e9400881790e9a1c643a281130182005c001853d15c209bc33d83e917362e1c58c8b39174e176407f80451d4e03b43fb80648027) (ReplayFast.packedGroup 1 0x70032000400b800f015a0c62000c019001a2e942898009001e000c00280cd0e8a044c009801f0002002400b8b8716722e9c753831b0386))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28072 : (runProg 6 (evenMask 217) (s28072,get4 s28072 0) p28072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  intro h24 h34 h48 h82 h88 h90 h94 h98 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6361 u24 24) u34 34) u88 88) u98 98)
  have u95 := (R (R (R (R Z6362 u24 24) u34 34) u88 88) u98 98)
  have u47 := (R (R (R (R Z6363 u24 24) u34 34) u88 88) u98 98)
  have u111 := (R (R (R (R Z6364 u24 24) u34 34) u88 88) u98 98)
  have u18 := (R (R (R (R (R Z7205 u24 24) u34 34) u82 82) u88 88) u98 98)
  have u40 := (R (R (R (R (R Z7524 u24 24) u34 34) u88 88) u98 98) u104 104)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28072 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z735 15),(R (R Z5294 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u102 Z1901 102),(R u113 Z2953 113)⟩,⟨⟨(R u100 Z185 100),Z4234,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1006,(R (R Z5704 u48 48) u112 112),Z1006,Z1006⟩,(R u108 Z2219 108),(R u63 Z3127 63)⟩,⟨⟨(R u40 Z371 40),Z4738,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1277,(R (R Z6887 u24 24) u88 88),Z1277,Z1277⟩,(R u113 Z2535 113),(R u127 Z3299 127)⟩,⟨⟨Z567,(R (R Z5051 u48 48) u112 112),Z567,Z567⟩,⟨Z1447,Z7432,Z1447,Z1447⟩,(R u113 Z2739 113),Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3959 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),Z5367,(R u79 Z785 79),(R u79 Z785 79)⟩,Z1989,(R u90 Z2998 90)⟩,⟨⟨(R u65 Z238 65),Z4306,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1053,(R (R Z5834 u48 48) u112 112),Z1053,Z1053⟩,(R Z2316 u47 47),Z3188⟩,⟨⟨(R u1 Z426 1),(R (R Z4809 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1349,(R (R Z6957 u24 24) u88 88),Z1349,Z1349⟩,(R u49 Z2595 49),Z3378⟩,⟨⟨(R u108 Z609 108),Z5125,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 Z1528 94),(R (R (R (R Z7527 u24 24) u34 34) u88 88) u98 98),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u102 Z2789 102),Z3668⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R Z5450 u48 48) u112 112),(R (R u18 (R Z889 u17 17) 18) u26 26),(R (R u18 (R Z889 u17 17) 18) u26 26)⟩,Z2108,(R u127 Z3045 127)⟩,⟨⟨Z284,Z4490,Z284,Z284⟩,⟨(R u94 Z1110 94),(R (R Z5870 u48 48) u112 112),(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R Z2345 u111 111),(R u94 Z3218 94)⟩,⟨⟨(R Z483 u26 26),Z4910,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1392 u95 95),(R (R Z7131 u34 34) u98 98),(R Z1392 u95 95),(R Z1392 u95 95)⟩,Z2658,Z3462⟩,⟨⟨(R u79 Z658 79),Z5197,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R Z7650 u34 34) u98 98),(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,(R u127 Z2837 127),Z3739⟩⟩,⟨⟨⟨Z152,Z4146,Z152,Z152⟩,⟨Z964,Z5636,Z964,Z964⟩,Z2146,(R Z3097 u44 44)⟩,⟨⟨(R u15 Z318 15),(R (R Z4658 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R (R Z6796 u24 24) u34 34) u88 88) u98 98),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u49 Z2509 49),(R u127 Z3253 127)⟩,⟨⟨(R u15 Z513 15),Z4950,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1424 90),(R (R Z7322 u34 34) u98 98),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u100 Z2689 100),Z3531⟩,⟨⟨Z708,(R (R Z5243 u48 48) u112 112),Z708,Z708⟩,⟨(R u100 Z1798 100),Z7807,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2896,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z744 79),(R (R Z5299 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u102 Z1958 102),Z2961⟩,⟨⟨Z194,Z4246,Z194,Z194⟩,⟨(R (R Z1019 u82 82) u88 88),Z5735,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R Z2241 u111 111),(R u127 Z3151 127)⟩,⟨⟨(R Z400 u88 88),Z4751,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1318 90),(R (R Z6932 u24 24) u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2540 113),Z3320⟩,⟨⟨(R Z588 u44 44),Z5057,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z7495 u24 24) u88 88),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2750,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3982,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z790 79),Z5371,(R u79 Z790 79),(R u79 Z790 79)⟩,(R (R Z2024 u104 104) u111 111),(R u90 Z3006 90)⟩,⟨⟨Z249,(R (R Z4354 u48 48) u112 112),Z249,Z249⟩,⟨Z1069,(R (R Z5847 u48 48) u112 112),Z1069,Z1069⟩,Z2326,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z441 65),(R (R Z4845 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1364 u31 31),(R (R Z6992 u34 34) u98 98),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u49 Z2610 49),Z3412⟩,⟨⟨Z618,Z5146,Z618,Z618⟩,⟨(R u94 (R u90 Z1533 90) 94),(R (R Z7533 u24 24) u88 88),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u102 Z2795 102),Z3690⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4058,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R (R Z5495 u48 48) u112 112),Z934,Z934⟩,Z2121,(R u127 Z3056 127)⟩,⟨⟨Z290,Z4510,Z290,Z290⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z6717 u24 24) u88 88),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,Z2355,(R u94 Z3223 94)⟩,⟨⟨(R u90 Z491 90),Z4924,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1400,(R (R Z7293 u24 24) u88 88),Z1400,Z1400⟩,(R Z2671 u36 36),Z3491⟩,⟨⟨Z671,Z5203,Z671,Z671⟩,⟨Z1659,(R (R Z7739 u34 34) u98 98),Z1659,Z1659⟩,(R u127 Z2847 127),Z3771⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4176 u48 48) u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z969,(R (R Z5643 u48 48) u112 112),Z969,Z969⟩,(R u108 Z2165 108),Z3106⟩,⟨⟨(R u79 Z334 79),(R (R Z4680 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1248,(R (R Z6804 u24 24) u88 88),Z1248,Z1248⟩,(R u49 Z2518 49),Z3264⟩,⟨⟨(R u15 Z531 15),(R (R Z4987 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1428,(R (R Z7356 u34 34) u98 98),Z1428,Z1428⟩,(R u100 Z2693 100),Z3540⟩,⟨⟨Z712,(R (R Z5254 u48 48) u112 112),Z712,Z712⟩,(R u108 (R u100 Z1852 100) 108),(R (R Z2909 u88 88) u104 104),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5309 u48 48) u112 112),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z2987 u26 26)⟩,⟨⟨(R u1 Z213 1),Z4266,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,(R (R Z5743 u48 48) u112 112),Z1023,Z1023⟩,(R u108 Z2278 108),(R u127 Z3162 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4768,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6944,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u49 Z2546 49),Z3326⟩,⟨⟨(R u108 Z595 108),Z5081,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1481 94),(R (R Z7504 u24 24) u88 88),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2768,Z3619⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4000,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5404 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R Z2029 u111 111),Z3012⟩,⟨⟨Z264,Z4426,Z264,Z264⟩,⟨Z1074,Z5852,Z1074,Z1074⟩,Z2330,Z3209⟩,⟨⟨(R u65 Z450 65),(R (R Z4879 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,(R (R Z7054 u24 24) u88 88),Z1371,Z1371⟩,(R u113 Z2632 113),Z3433⟩,⟨⟨(R u15 Z632 15),(R (R Z5179 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 (R u90 Z1543 90) 94),(R (R Z7542 u24 24) u88 88),(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,Z2801,Z3704⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4106 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z948,(R (R Z5505 u48 48) u112 112),Z948,Z948⟩,Z2130,(R u127 Z3063 127)⟩,⟨⟨Z294,(R (R Z4538 u48 48) u112 112),Z294,Z294⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z6765 u24 24) u88 88),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,Z2381,(R u63 Z3234 63)⟩,⟨⟨(R u90 Z497 90),(R (R Z4933 u48 48) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1404,(R (R Z7307 u24 24) u88 88),Z1404,Z1404⟩,(R u100 Z2679 100),Z3500⟩,⟨⟨(R Z695 u30 30),Z5209,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7755 u34 34) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2855,Z3794⟩⟩,⟨⟨⟨Z175,Z4190,Z175,Z175⟩,⟨(R u18 Z974 18),Z5650,(R u18 Z974 18),(R u18 Z974 18)⟩,(R u108 Z2175 108),(R u108 Z3111 108)⟩,⟨⟨(R u79 Z343 79),Z4708,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),Z6825,(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2527 113),(R u63 Z3269 63)⟩,⟨⟨(R u79 Z545 79),(R (R Z5008 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1432 90),(R (R Z7399 u24 24) u88 88),(R u90 Z1432 90),(R u90 Z1432 90)⟩,(R u49 Z2707 49),Z3555⟩,⟨⟨(R u94 Z716 94),(R (R Z5264 u48 48) u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R u49 Z2920 49),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3911,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z761 15),(R (R Z5348 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R Z2991 u26 26)⟩,⟨⟨(R u65 Z227 65),Z4294,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1038,Z5750,Z1038,Z1038⟩,(R (R u108 Z2291 108) u112 112),(R u127 Z3166 127)⟩,⟨⟨(R u1 Z411 1),Z4782,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R (R (R Z6949 u24 24) u34 34) u88 88) u98 98),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,(R u113 Z2569 113),Z3357⟩,⟨⟨(R u108 Z604 108),Z5094,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1491,(R (R Z7511 u24 24) u88 88),Z1491,Z1491⟩,Z2781,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u26 26),(R (R Z5412 u48 48) u112 112),(R (R u18 (R Z885 u17 17) 18) u26 26),(R (R u18 (R Z885 u17 17) 18) u26 26)⟩,Z2083,(R u63 Z3024 63)⟩,⟨⟨(R u102 Z277 102),(R (R Z4456 u48 48) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u18 Z1083 18),(R (R Z5863 u48 48) u112 112),(R u18 Z1083 18),(R u18 Z1083 18)⟩,Z2341,(R u94 Z3213 94)⟩,⟨⟨Z460,(R (R Z4898 u48 48) u112 112),Z460,Z460⟩,⟨Z1382,(R (R (R (R Z7085 u24 24) u34 34) u88 88) u98 98),Z1382,Z1382⟩,(R u113 Z2636 113),Z3452⟩,⟨⟨(R u79 Z647 79),(R (R Z5189 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,(R (R Z7564 u24 24) u88 88),Z1606,Z1606⟩,(R u63 Z2821 63),Z3719⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z952,Z5605,Z952,Z952⟩,Z2135,(R Z3092 u44 44)⟩,⟨⟨(R u15 Z309 15),(R (R Z4634 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1174,(R (R Z6779 u24 24) u88 88),Z1174,Z1174⟩,(R u102 Z2391 102),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u90 Z504 90),Z4939,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1414,(R (R Z7316 u24 24) u88 88),Z1414,Z1414⟩,Z2684,Z3517⟩,⟨⟨(R u94 Z703 94),Z5235,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1788 u36 36),(R (R Z7766 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u40 Z2873 40),Z3823⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4210,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u18 Z986 18),(R (R Z5694 u48 48) u112 112),(R u18 Z986 18),(R u18 Z986 18)⟩,(R (R Z2212 u44 44) u47 47),(R u108 Z3116 108)⟩,⟨⟨Z353,(R (R Z4718 u48 48) u112 112),Z353,Z353⟩,⟨(R u90 Z1268 90),(R (R Z6844 u34 34) u98 98),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2531 113),(R u127 Z3292 127)⟩,⟨⟨(R u79 Z556 79),(R (R Z5032 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1436 90),(R (R Z7408 u24 24) u88 88),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u113 Z2731 113),Z3572⟩,⟨⟨(R u15 Z727 15),Z5286,(R u15 Z727 15),(R u15 Z727 15)⟩,(R Z1896 u38 38),(R u113 Z2943 113),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3878,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5295,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,(R u102 Z1905 102),(R u113 Z2955 113)⟩,⟨⟨(R u100 Z186 100),(R (R Z4238 u48 48) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1016,(R (R Z5728 u48 48) u112 112),Z1016,Z1016⟩,(R u108 Z2223 108),(R u63 Z3128 63)⟩,⟨⟨(R Z374 u24 24),Z4740,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1287,(R (R Z6891 u34 34) u98 98),Z1287,Z1287⟩,(R u113 Z2536 113),(R Z3316 u112 112)⟩,⟨⟨Z576,(R (R Z5052 u48 48) u112 112),Z576,Z576⟩,⟨Z1464,(R (R Z7449 u34 34) u98 98),Z1464,Z1464⟩,(R u113 Z2743 113),Z3595⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3971,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z5368,(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2003 u47 47),(R u90 Z3001 90)⟩,⟨⟨(R u65 Z239 65),Z4310,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1063,(R (R Z5839 u48 48) u112 112),Z1063,Z1063⟩,(R Z2317 u47 47),Z3194⟩,⟨⟨(R u65 Z434 65),Z4827,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z6958 u24 24) u88 88),Z1355,Z1355⟩,(R u49 Z2596 49),Z3380⟩,⟨⟨(R u108 Z610 108),(R (R Z5134 u48 48) u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1530 94),(R (R (R (R Z7528 u24 24) u34 34) u88 88) u98 98),(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z2790,Z3670⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z917,(R (R Z5460 u48 48) u112 112),Z917,Z917⟩,Z2115,(R u127 Z3049 127)⟩,⟨⟨(R u102 Z286 102),Z4496,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u94 Z1111 94),(R (R Z5871 u48 48) u112 112),(R u94 Z1111 94),(R u94 Z1111 94)⟩,(R Z2347 u111 111),(R u94 Z3219 94)⟩,⟨⟨(R Z484 u26 26),(R (R Z4917 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1393 u95 95),(R (R Z7133 u34 34) u98 98),(R Z1393 u95 95),(R Z1393 u95 95)⟩,Z2662,Z3465⟩,⟨⟨(R u79 Z659 79),Z5200,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1644 94),(R (R Z7651 u34 34) u98 98),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R u127 Z2840 127),Z3756⟩⟩,⟨⟨⟨Z158,Z4158,Z158,Z158⟩,⟨Z965,Z5637,Z965,Z965⟩,Z2155,Z3099⟩,⟨⟨(R u15 Z320 15),(R (R Z4659 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1181 u95 95),(R (R Z6798 u24 24) u88 88),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u49 Z2511 49),(R u127 Z3254 127)⟩,⟨⟨(R u15 Z517 15),(R (R Z4962 u48 48) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1425,(R (R Z7333 u34 34) u98 98),Z1425,Z1425⟩,(R u100 Z2690 100),Z3536⟩,⟨⟨(R u94 Z709 94),Z5244,(R u94 Z709 94),(R u94 Z709 94)⟩,(R u100 Z1799 100),(R Z2906 u104 104),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R (R Z5303 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u102 Z1959 102),Z2965⟩,⟨⟨(R u1 Z200 1),Z4248,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1020 u82 82),Z5736,(R Z1020 u82 82),(R Z1020 u82 82)⟩,(R u108 (R u100 Z2270 100) 108),(R u127 Z3152 127)⟩,⟨⟨(R Z401 u104 104),Z4762,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6933,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u49 Z2542 49),Z3323⟩,⟨⟨(R Z589 u44 44),Z5060,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1478 94),(R (R Z7498 u24 24) u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2753,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3986,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z792 79),(R (R Z5393 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,(R (R Z2025 u104 104) u111 111),Z3008⟩,⟨⟨Z258,(R (R Z4355 u48 48) u112 112),Z258,Z258⟩,⟨Z1070,(R (R Z5848 u48 48) u112 112),Z1070,Z1070⟩,Z2327,(R Z3202 u30 30)⟩,⟨⟨(R u65 Z446 65),Z4852,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1366 u31 31),(R (R Z6995 u34 34) u98 98),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u113 Z2621 113),Z3417⟩,⟨⟨(R u15 Z621 15),(R (R Z5168 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R u90 Z1537 90) 94),(R (R Z7535 u24 24) u88 88),(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,(R u102 Z2796 102),Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z935,(R (R Z5499 u48 48) u112 112),Z935,Z935⟩,Z2122,(R u127 Z3057 127)⟩,⟨⟨(R u102 Z291 102),Z4512,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1129,(R (R Z6721 u34 34) u98 98),Z1129,Z1129⟩,Z2358,Z3224⟩,⟨⟨Z492,Z4926,Z492,Z492⟩,⟨Z1401,Z7294,Z1401,Z1401⟩,(R Z2672 u36 36),Z3493⟩,⟨⟨Z689,(R (R Z5204 u48 48) u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7740 u34 34) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2849 127),Z3773⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4178,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z970,(R (R Z5647 u48 48) u112 112),Z970,Z970⟩,(R u108 Z2166 108),(R u108 Z3107 108)⟩,⟨⟨(R u79 Z335 79),Z4692,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z6805 u24 24) u88 88),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,(R u49 (R Z2524 u17 17) 49),(R u63 Z3265 63)⟩,⟨⟨(R u79 Z539 79),Z4988,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1429,(R (R Z7361 u34 34) u98 98),Z1429,Z1429⟩,Z2695,Z3542⟩,⟨⟨(R u94 Z713 94),Z5260,(R u94 Z713 94),(R u94 Z713 94)⟩,(R u108 (R u100 Z1853 100) 108),(R (R Z2910 u88 88) u104 104),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3895,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,Z5310,Z758,Z758⟩,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R Z2988 u26 26)⟩,⟨⟨(R u65 Z221 65),Z4270,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1025,(R (R Z5747 u48 48) u112 112),Z1025,Z1025⟩,(R u108 (R u100 Z2282 100) 108),(R u127 Z3163 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4771,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6945,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R u49 (R u18 Z2548 18) 49),Z3327⟩,⟨⟨Z599,(R (R Z5084 u48 48) u112 112),Z599,Z599⟩,⟨(R u94 Z1482 94),(R (R Z7506 u24 24) u88 88),(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R Z2774 u38 38),Z3620⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4002,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5405,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u40 Z2040 40),Z3018⟩,⟨⟨(R Z270 u38 38),Z4440,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1075,(R (R Z5857 u48 48) u112 112),Z1075,Z1075⟩,Z2331,(R u94 Z3210 94)⟩,⟨⟨(R u65 Z452 65),(R (R Z4885 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,(R (R Z7058 u34 34) u98 98),Z1375,Z1375⟩,(R u113 Z2633 113),Z3434⟩,⟨⟨(R u15 Z634 15),(R (R Z5183 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z7545 u24 24) u88 88),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,Z2806,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4108 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z949,(R (R Z5594 u48 48) u112 112),Z949,Z949⟩,Z2131,Z3068⟩,⟨⟨Z300,(R (R Z4540 u48 48) u112 112),Z300,Z300⟩,⟨Z1167,Z6767,Z1167,Z1167⟩,(R u102 Z2382 102),(R u63 Z3237 63)⟩,⟨⟨(R u90 Z499 90),Z4934,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1411,(R (R Z7308 u24 24) u88 88),Z1411,Z1411⟩,(R u100 Z2681 100),Z3510⟩,⟨⟨(R Z696 u30 30),Z5214,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7758 u34 34) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2859,Z3799⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4202,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z980,(R (R Z5659 u48 48) u112 112),Z980,Z980⟩,(R u108 Z2178 108),(R u108 Z3113 108)⟩,⟨⟨(R u79 Z344 79),(R (R Z4710 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1264 90),Z6826,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2528 113),(R u63 Z3271 63)⟩,⟨⟨(R u79 Z550 79),Z5009,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1433 90),(R (R (R (R Z7401 u24 24) u34 34) u88 88) u98 98),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u49 Z2713 49),Z3559⟩,⟨⟨(R u94 Z717 94),Z5265,(R u94 Z717 94),(R u94 Z717 94)⟩,Z1871,(R u49 Z2921 49),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3927,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z5350,(R u15 Z763 15),(R u15 Z763 15)⟩,Z1977,Z2992⟩,⟨⟨(R u65 Z232 65),(R (R Z4298 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1046 u17 17),(R (R Z5819 u48 48) u112 112),(R Z1046 u17 17),(R Z1046 u17 17)⟩,Z2295,Z3175⟩,⟨⟨(R u1 Z414 1),(R (R Z4795 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z6950 u24 24) u88 88),Z1341,Z1341⟩,(R u113 Z2572 113),Z3359⟩,⟨⟨(R u108 Z606 108),(R (R Z5098 u48 48) u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1492,(R (R (R (R Z7522 u24 24) u34 34) u88 88) u98 98),Z1492,Z1492⟩,(R u102 Z2782 102),Z3649⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z4034 u48 48) u112 112),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u26 26),(R (R Z5413 u48 48) u112 112),(R (R u18 (R Z886 u17 17) 18) u26 26),(R (R u18 (R Z886 u17 17) 18) u26 26)⟩,Z2084,(R u63 Z3025 63)⟩,⟨⟨Z281,Z4466,Z281,Z281⟩,⟨Z1086,(R (R Z5864 u48 48) u112 112),Z1086,Z1086⟩,(R Z2342 u111 111),Z3214⟩,⟨⟨Z470,(R (R Z4899 u48 48) u112 112),Z470,Z470⟩,⟨(R Z1388 u95 95),(R (R Z7092 u24 24) u88 88),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2645,Z3456⟩,⟨⟨(R u79 Z648 79),Z5193,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R Z7565 u24 24) u88 88),(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,(R u63 Z2824 63),Z3722⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,⟨Z960,Z5606,Z960,Z960⟩,Z2136,(R Z3094 u44 44)⟩,⟨⟨(R u15 Z314 15),(R (R Z4636 u48 48) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z6783 u34 34) u98 98),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,(R u102 Z2392 102),(R u127 Z3248 127)⟩,⟨⟨(R u90 Z505 90),Z4941,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1421 90),(R (R Z7317 u24 24) u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u100 Z2685 100),Z3524⟩,⟨⟨Z704,Z5236,Z704,Z704⟩,⟨(R Z1789 u36 36),(R (R Z7767 u34 34) u98 98),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u40 Z2876 40),Z3829⟩⟩,⟨⟨⟨Z181,Z4212,Z181,Z181⟩,⟨(R Z995 u24 24),(R (R Z5698 u48 48) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,(R (R Z2214 u44 44) u47 47),(R u108 Z3117 108)⟩,⟨⟨Z354,(R (R Z4720 u48 48) u112 112),Z354,Z354⟩,⟨(R u90 Z1271 90),(R (R Z6846 u34 34) u98 98),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2532 113),(R u127 Z3294 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5038 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1437,(R (R Z7409 u24 24) u88 88),Z1437,Z1437⟩,(R u113 Z2732 113),Z3575⟩,⟨⟨(R u15 Z728 15),(R (R Z5288 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,Z1897,(R u113 Z2946 113),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z742 79),Z5296,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u102 Z1906 102),(R u113 Z2956 113)⟩,⟨⟨(R u100 Z187 100),(R (R Z4240 u48 48) u112 112),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5733,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R u108 Z2224 108),(R u63 Z3139 63)⟩,⟨⟨Z380,(R (R Z4747 u48 48) u112 112),Z380,Z380⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6917,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u113 Z2537 113),Z3317⟩,⟨⟨Z579,(R (R Z5053 u48 48) u112 112),Z579,Z579⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z7489 u24 24) u88 88),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,(R u113 Z2744 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3974,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R (R Z5369 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2015,Z3002⟩,⟨⟨Z244,Z4320,Z244,Z244⟩,⟨Z1064,(R (R Z5843 u48 48) u112 112),Z1064,Z1064⟩,(R Z2318 u47 47),(R Z3199 u30 30)⟩,⟨⟨(R u65 Z437 65),Z4836,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R (R Z6972 u34 34) u98 98),Z1356,Z1356⟩,(R u49 Z2597 49),Z3395⟩,⟨⟨(R u108 Z611 108),Z5141,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 (R u90 Z1531 90) 94),(R (R (R (R Z7529 u24 24) u34 34) u88 88) u98 98),(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,(R u102 Z2791 102),Z3686⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4054,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,(R (R Z5484 u48 48) u112 112),Z922,Z922⟩,Z2116,(R u127 Z3050 127)⟩,⟨⟨(R u102 Z288 102),(R (R Z4498 u48 48) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1112,Z5872,Z1112,Z1112⟩,Z2348,(R u94 Z3221 94)⟩,⟨⟨Z486,Z4919,Z486,Z486⟩,⟨Z1394,(R (R Z7135 u34 34) u98 98),Z1394,Z1394⟩,Z2665,Z3488⟩,⟨⟨(R u79 Z660 79),Z5201,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1645 94),Z7682,(R u94 Z1645 94),(R u94 Z1645 94)⟩,(R u127 Z2841 127),Z3763⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4172,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z966,(R (R Z5639 u48 48) u112 112),Z966,Z966⟩,(R (R Z2162 u34 34) u44 44),(R u108 Z3100 108)⟩,⟨⟨(R u79 Z328 79),(R (R Z4660 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,(R (R Z6802 u24 24) u88 88),Z1235,Z1235⟩,(R u49 Z2514 49),(R u127 Z3257 127)⟩,⟨⟨(R u15 Z518 15),Z4980,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1426,Z7340,Z1426,Z1426⟩,Z2691,Z3538⟩,⟨⟨Z710,Z5245,Z710,Z710⟩,(R u100 Z1800 100),(R Z2907 u88 88),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R Z5307 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u102 Z1960 102),Z2966⟩,⟨⟨(R u1 Z201 1),Z4250,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1021 u88 88),Z5737,(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u108 (R u100 Z2276 100) 108),(R u127 Z3153 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4764 u48 48) u112 112),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6934,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u49 Z2543 49),Z3324⟩,⟨⟨(R Z590 u44 44),Z5066,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1479 94),(R (R (R (R Z7502 u24 24) u34 34) u88 88) u98 98),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2757,Z3617⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3992,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z810 u112 112),(R (R Z5399 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,(R (R Z2027 u104 104) u111 111),(R u90 Z3009 90)⟩,⟨⟨Z259,(R (R Z4356 u48 48) u112 112),Z259,Z259⟩,⟨Z1071,(R (R Z5849 u48 48) u112 112),Z1071,Z1071⟩,Z2328,(R Z3203 u30 30)⟩,⟨⟨(R u65 Z447 65),(R (R Z4855 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z6998 u34 34) u98 98),Z1369,Z1369⟩,(R u113 Z2622 113),Z3418⟩,⟨⟨(R u15 Z622 15),(R (R Z5174 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z7536 u24 24) u88 88),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u102 Z2798 102),Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z937,(R (R Z5503 u48 48) u112 112),Z937,Z937⟩,Z2125,(R u127 Z3061 127)⟩,⟨⟨(R u102 Z292 102),Z4522,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R Z6734 u24 24) u88 88),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,Z2367,(R u63 Z3232 63)⟩,⟨⟨(R u90 Z495 90),Z4929,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1402,Z7295,Z1402,Z1402⟩,(R Z2673 u36 36),Z3495⟩,⟨⟨(R Z692 u30 30),Z5206,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7746 u34 34) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2850 127),Z3774⟩⟩,⟨⟨⟨Z173,Z4186,Z173,Z173⟩,⟨(R u18 Z972 18),(R (R Z5648 u48 48) u112 112),(R u18 Z972 18),(R u18 Z972 18)⟩,Z2169,Z3108⟩,⟨⟨(R u79 Z340 79),(R (R Z4694 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z6808 u34 34) u98 98),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u113 Z2525 113),(R u63 Z3266 63)⟩,⟨⟨(R u79 Z543 79),Z4989,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1430,Z7394,Z1430,Z1430⟩,Z2700,Z3543⟩,⟨⟨(R u94 Z714 94),Z5261,(R u94 Z714 94),(R u94 Z714 94)⟩,(R u100 Z1854 100),(R (R Z2911 u88 88) u104 104),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R Z5323 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R Z2989 u26 26)⟩,⟨⟨(R u65 Z225 65),Z4282,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1027,(R (R Z5748 u48 48) u112 112),Z1027,Z1027⟩,(R u108 (R u100 Z2283 100) 108),(R u127 Z3164 127)⟩,⟨⟨Z406,Z4773,Z406,Z406⟩,⟨(R u90 Z1330 90),(R (R Z6946 u24 24) u88 88),(R u90 Z1330 90),(R u90 Z1330 90)⟩,(R u49 (R u18 Z2550 18) 49),Z3351⟩,⟨⟨(R u108 Z600 108),Z5085,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 Z1483 94),(R (R Z7509 u24 24) u88 88),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R Z2776 u38 38),Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z876 18),(R (R Z5408 u48 48) u112 112),(R u18 Z876 18),(R u18 Z876 18)⟩,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u63 Z3019 63)⟩,⟨⟨(R Z272 u38 38),Z4450,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1076,(R (R Z5858 u48 48) u112 112),Z1076,Z1076⟩,Z2338,Z3211⟩,⟨⟨Z455,(R (R Z4890 u48 48) u112 112),Z455,Z455⟩,⟨Z1376,(R (R Z7068 u24 24) u88 88),Z1376,Z1376⟩,(R u113 Z2634 113),Z3437⟩,⟨⟨(R u79 Z645 79),(R (R Z5187 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z7561 u24 24) u88 88),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u63 Z2814 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z950,Z5601,Z950,Z950⟩,Z2133,Z3071⟩,⟨⟨(R u15 Z305 15),Z4548,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1168,Z6776,Z1168,Z1168⟩,(R u102 Z2383 102),(R u63 Z3238 63)⟩,⟨⟨(R u90 Z502 90),Z4935,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1412,(R (R (R (R Z7310 u24 24) u34 34) u88 88) u98 98),Z1412,Z1412⟩,Z2682,Z3512⟩,⟨⟨(R Z697 u30 30),(R (R Z5218 u48 48) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7763 u34 34) u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u40 Z2862 40),Z3800⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4204,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u18 Z984 18),(R (R Z5683 u48 48) u112 112),(R u18 Z984 18),(R u18 Z984 18)⟩,(R Z2187 u98 98),(R u108 Z3114 108)⟩,⟨⟨(R u79 Z346 79),(R (R Z4712 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),Z6827,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2529 113),(R u63 Z3273 63)⟩,⟨⟨(R u79 Z551 79),Z5010,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1434 90),(R (R Z7403 u24 24) u88 88),(R u90 Z1434 90),(R u90 Z1434 90)⟩,(R u49 Z2719 49),Z3560⟩,⟨⟨Z719,Z5266,Z719,Z719⟩,(R Z1892 u38 38),(R u49 Z2932 49),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3931,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z5352,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u40 Z1978 40),(R u90 Z2995 90)⟩,⟨⟨(R u65 Z233 65),(R (R Z4300 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1048 u17 17),(R (R Z5828 u48 48) u112 112),(R Z1048 u17 17),(R Z1048 u17 17)⟩,Z2300,Z3177⟩,⟨⟨(R u1 Z415 1),Z4796,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R (R Z6951 u24 24) u88 88),Z1343,Z1343⟩,(R (R Z2593 u82 82) u98 98),Z3372⟩,⟨⟨(R u108 Z607 108),Z5116,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1499 u95 95),(R (R (R (R Z7523 u24 24) u34 34) u88 88) u98 98),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2783,Z3661⟩⟩,⟨⟨⟨Z88,(R (R Z4036 u48 48) u112 112),Z88,Z88⟩,⟨(R u18 (R Z887 u17 17) 18),(R (R Z5414 u48 48) u112 112),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,Z2086,(R u63 Z3036 63)⟩,⟨⟨(R u102 Z282 102),Z4470,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u18 Z1095 18),(R (R Z5865 u48 48) u112 112),(R u18 Z1095 18),(R u18 Z1095 18)⟩,(R Z2343 u111 111),Z3215⟩,⟨⟨Z472,(R (R Z4900 u48 48) u112 112),Z472,Z472⟩,⟨(R Z1389 u95 95),(R (R Z7093 u24 24) u88 88),(R Z1389 u95 95),(R Z1389 u95 95)⟩,Z2647,Z3458⟩,⟨⟨(R u79 Z656 79),Z5195,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R Z7646 u34 34) u98 98),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,(R u63 Z2826 63),Z3733⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,⟨Z961,Z5607,Z961,Z961⟩,Z2142,(R Z3095 u44 44)⟩,⟨⟨(R u15 Z315 15),Z4646,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z6793 u24 24) u88 88),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u102 Z2394 102),(R u127 Z3249 127)⟩,⟨⟨Z507,(R (R Z4948 u48 48) u112 112),Z507,Z507⟩,⟨(R u90 Z1422 90),(R (R Z7318 u24 24) u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u100 Z2687 100),Z3527⟩,⟨⟨(R u94 Z705 94),Z5239,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1796 100),(R (R Z7768 u34 34) u98 98),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2881 u24 24),Z3830⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4224,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1004,Z5699,Z1004,Z1004⟩,(R u108 Z2217 108),Z3119⟩,⟨⟨(R u40 Z360 40),Z4733,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1273,(R (R Z6847 u34 34) u98 98),Z1273,Z1273⟩,(R u113 Z2533 113),(R u127 Z3295 127)⟩,⟨⟨Z562,Z5040,Z562,Z562⟩,⟨Z1439,(R (R Z7410 u24 24) u88 88),Z1439,Z1439⟩,(R u113 Z2733 113),Z3579⟩,⟨⟨(R u15 Z731 15),Z5290,(R u15 Z731 15),(R u15 Z731 15)⟩,(R u102 Z1899 102),(R u113 Z2947 113),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3880,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z743 79),Z5297,(R u79 Z743 79),(R u79 Z743 79)⟩,Z1923,(R u113 Z2958 113)⟩,⟨⟨Z188,Z4242,Z188,Z188⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5734 u48 48) u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R u108 Z2225 108),(R u63 Z3140 63)⟩,⟨⟨Z390,Z4749,Z390,Z390⟩,⟨(R u90 Z1317 90),(R (R Z6918 u24 24) u88 88),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u113 Z2538 113),Z3318⟩,⟨⟨(R Z587 u44 44),Z5054,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R (R (R Z7491 u24 24) u34 34) u88 88) u98 98),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,(R u113 Z2745 113),Z3614⟩⟩,⟨⟨⟨Z35,Z3978,Z35,Z35⟩,⟨(R u79 Z789 79),Z5370,(R u79 Z789 79),(R u79 Z789 79)⟩,Z2022,(R u90 Z3004 90)⟩,⟨⟨Z247,Z4340,Z247,Z247⟩,⟨Z1065,Z5844,Z1065,Z1065⟩,(R Z2319 u47 47),(R Z3200 u30 30)⟩,⟨⟨(R u65 Z440 65),Z4844,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1361,Z6980,Z1361,Z1361⟩,(R u49 Z2598 49),Z3397⟩,⟨⟨Z612,(R (R Z5144 u48 48) u112 112),Z612,Z612⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R (R (R Z7530 u24 24) u34 34) u88 88) u98 98),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u102 Z2793 102),Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z924,(R (R Z5490 u48 48) u112 112),Z924,Z924⟩,Z2119,(R u127 Z3051 127)⟩,⟨⟨(R u102 Z289 102),(R (R Z4500 u48 48) u112 112),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u94 Z1122 94),Z6713,(R u94 Z1122 94),(R u94 Z1122 94)⟩,Z2354,(R u94 Z3222 94)⟩,⟨⟨(R u90 Z488 90),Z4921,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1399,(R (R Z7136 u34 34) u98 98),Z1399,Z1399⟩,(R Z2670 u36 36),Z3489⟩,⟨⟨Z669,Z5202,Z669,Z669⟩,⟨(R (R Z1657 u88 88) u95 95),(R (R Z7737 u34 34) u98 98),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,(R u127 Z2846 127),Z3765⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4174 u48 48) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z967,Z5640,Z967,Z967⟩,(R u108 Z2163 108),(R u108 Z3105 108)⟩,⟨⟨(R u79 Z331 79),(R (R Z4678 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1247,(R (R Z6803 u24 24) u88 88),Z1247,Z1247⟩,(R u49 Z2515 49),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u15 Z519 15),Z4984,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,Z7341,Z1427,Z1427⟩,(R u100 Z2692 100),Z3539⟩,⟨⟨(R u94 Z711 94),Z5246,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1817,(R (R Z2908 u88 88) u104 104),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),(R (R Z5308 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u102 Z1970 102),Z2977⟩,⟨⟨(R u1 Z212 1),Z4262,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5739 u48 48) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,(R u108 (R u100 Z2277 100) 108),(R u127 Z3154 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4765,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),(R (R Z6936 u34 34) u98 98),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 (R u18 Z2545 18) 49),Z3325⟩,⟨⟨(R Z591 u44 44),(R (R Z5069 u48 48) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1480 94),(R (R Z7503 u24 24) u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2766,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5403,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R (R Z2028 u104 104) u111 111),(R u90 Z3010 90)⟩,⟨⟨Z261,Z4422,Z261,Z261⟩,⟨Z1072,Z5851,Z1072,Z1072⟩,Z2329,Z3208⟩,⟨⟨(R u65 Z449 65),Z4857,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R (R Z7000 u34 34) u98 98),Z1370,Z1370⟩,(R u113 Z2624 113),Z3432⟩,⟨⟨(R u15 Z630 15),Z5175,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z7538 u24 24) u88 88),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u102 Z2799 102),Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4080,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z941 u17 17),(R (R Z5504 u48 48) u112 112),(R Z941 u17 17),(R Z941 u17 17)⟩,Z2128,(R u127 Z3062 127)⟩,⟨⟨(R u102 Z293 102),Z4534,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z6738 u34 34) u98 98),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R u102 Z2379 102),(R u63 Z3233 63)⟩,⟨⟨Z496,Z4930,Z496,Z496⟩,⟨Z1403,Z7305,Z1403,Z1403⟩,Z2678,Z3496⟩,⟨⟨(R Z694 u30 30),Z5207,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7747 u34 34) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2852 127),Z3793⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4188,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u18 Z973 18),(R (R Z5649 u48 48) u112 112),(R u18 Z973 18),(R u18 Z973 18)⟩,(R u108 Z2174 108),(R u108 Z3109 108)⟩,⟨⟨(R u79 Z341 79),(R (R Z4696 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z6819 u34 34) u98 98),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u113 Z2526 113),(R u63 Z3268 63)⟩,⟨⟨(R u79 Z544 79),(R (R Z4998 u48 48) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1431 90),(R (R Z7398 u24 24) u88 88),(R u90 Z1431 90),(R u90 Z1431 90)⟩,(R u49 Z2706 49),Z3553⟩,⟨⟨Z715,Z5263,Z715,Z715⟩,(R u108 (R u100 Z1864 100) 108),Z2912,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),Z5341,(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R u102 Z1974 102) u104 104),(R Z2990 u26 26)⟩,⟨⟨(R u65 Z226 65),Z4290,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1037,(R (R Z5749 u48 48) u112 112),Z1037,Z1037⟩,(R u108 (R u100 Z2288 100) 108),(R u127 Z3165 127)⟩,⟨⟨(R u1 Z408 1),(R (R Z4780 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z6947 u24 24) u88 88),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u113 Z2568 113),Z3352⟩,⟨⟨(R u108 Z601 108),Z5086,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1490,(R (R Z7510 u24 24) u88 88),Z1490,Z1490⟩,(R Z2778 u38 38),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4026,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z877 18),Z5410,(R u18 Z877 18),(R u18 Z877 18)⟩,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R u63 Z3023 63)⟩,⟨⟨Z275,(R (R Z4454 u48 48) u112 112),Z275,Z275⟩,⟨(R u18 Z1082 18),(R (R Z5859 u48 48) u112 112),(R u18 Z1082 18),(R u18 Z1082 18)⟩,Z2339,(R u94 Z3212 94)⟩,⟨⟨Z459,(R (R Z4894 u48 48) u112 112),Z459,Z459⟩,⟨Z1381,(R (R Z7083 u24 24) u88 88),Z1381,Z1381⟩,(R u113 Z2635 113),Z3451⟩,⟨⟨(R u79 Z646 79),(R (R Z5188 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1550 94),(R (R Z7562 u24 24) u88 88),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u63 Z2815 63),Z3718⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z951,(R (R Z5604 u48 48) u112 112),Z951,Z951⟩,Z2134,Z3086⟩,⟨⟨(R u15 Z308 15),Z4630,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1171,Z6777,Z1171,Z1171⟩,Z2384,(R u63 Z3241 63)⟩,⟨⟨Z503,Z4936,Z503,Z503⟩,⟨Z1413,(R (R Z7311 u24 24) u88 88),Z1413,Z1413⟩,(R u100 Z2683 100),Z3514⟩,⟨⟨Z702,Z5219,Z702,Z702⟩,⟨Z1765,(R (R Z7765 u34 34) u98 98),Z1765,Z1765⟩,(R u40 Z2871 40),Z3813⟩⟩,⟨⟨⟨Z179,Z4206,Z179,Z179⟩,⟨(R u18 Z985 18),(R (R Z5689 u48 48) u112 112),(R u18 Z985 18),(R u18 Z985 18)⟩,Z2189,Z3115⟩,⟨⟨Z349,(R (R Z4716 u48 48) u112 112),Z349,Z349⟩,⟨(R u90 Z1267 90),(R (R Z6842 u34 34) u98 98),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2530 113),(R u127 Z3291 127)⟩,⟨⟨(R u79 Z555 79),Z5011,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1435 90),(R (R Z7407 u24 24) u88 88),(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R u113 Z2727 113),Z3561⟩,⟨⟨(R u15 Z726 15),Z5267,(R u15 Z726 15),(R u15 Z726 15)⟩,(R Z1894 u38 38),(R u113 Z2940 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3955,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R (R Z5359 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u40 Z1980 40),Z2997⟩,⟨⟨(R u65 Z237 65),Z4302,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1052,(R (R Z5833 u48 48) u112 112),Z1052,Z1052⟩,Z2302,Z3182⟩,⟨⟨(R u1 Z420 1),Z4797,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1344,(R (R Z6956 u24 24) u88 88),Z1344,Z1344⟩,Z2594,Z3375⟩,⟨⟨Z608,(R (R Z5123 u48 48) u112 112),Z608,Z608⟩,⟨(R u94 (R u90 Z1527 90) 94),(R (R (R (R Z7525 u24 24) u34 34) u88 88) u98 98),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u102 Z2787 102),Z3663⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),Z5417,(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,Z2107,(R u63 Z3037 63)⟩,⟨⟨(R u102 Z283 102),Z4484,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z5869 u48 48) u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,(R Z2344 u111 111),(R u94 Z3216 94)⟩,⟨⟨(R Z480 u26 26),Z4908,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1390 u95 95),(R (R Z7108 u34 34) u98 98),(R Z1390 u95 95),(R Z1390 u95 95)⟩,Z2656,Z3460⟩,⟨⟨(R u79 Z657 79),Z5196,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1629 u30 30) u31 31),(R (R Z7648 u34 34) u98 98),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,(R u127 Z2834 127),Z3735⟩⟩,⟨⟨⟨Z146,Z4142,Z146,Z146⟩,⟨Z963,(R (R Z5634 u48 48) u112 112),Z963,Z963⟩,Z2143,(R Z3096 u44 44)⟩,⟨⟨(R u15 Z317 15),Z4648,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z6794 u24 24) u88 88),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R Z2397 u112 112),(R u127 Z3250 127)⟩,⟨⟨Z512,Z4949,Z512,Z512⟩,⟨(R u90 Z1423 90),(R (R Z7319 u24 24) u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2688,Z3528⟩,⟨⟨(R u94 Z707 94),Z5240,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1797 100),Z7786,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2886,Z3832⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4230,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1005,(R (R Z5702 u48 48) u112 112),Z1005,Z1005⟩,(R u108 Z2218 108),Z3124⟩,⟨⟨(R u40 Z366 40),Z4734,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1274,Z6878,Z1274,Z1274⟩,(R u113 Z2534 113),(R u127 Z3297 127)⟩,⟨⟨Z565,(R (R Z5047 u48 48) u112 112),Z565,Z565⟩,⟨Z1445,Z7411,Z1445,Z1445⟩,(R u113 Z2738 113),Z3589⟩,⟨⟨(R u15 Z732 15),Z5293,(R u15 Z732 15),(R u15 Z732 15)⟩,(R u102 Z1900 102),(R u113 Z2952 113),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28072 ok28072)
