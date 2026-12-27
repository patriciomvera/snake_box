import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335312) (lf 882806688208945208) (lf 57349)) (node (lf 15906349197) (lf 1008916278163537948) (lf 15906349197) (lf 15906349197)) (node (lf 999919527894007962) (lf 105012756414476) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727731888189) (lf 101161244229640) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 13624369291) (lf 136350381572160) (lf 9003074068540780544074) (lf 13624369291)) (node (lf 11511308769138242404376) (lf 1135009372759359546) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 16443580645) (lf 1098983323579875366) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 828739303424589836) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 1135020364117164048) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 15033172032) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 1098986074036666436) (lf 1957999) (lf 1957999)) (node (lf 3473723) (lf 101160975794196) (lf 3473723) (lf 3473723))) (node (node (lf 1319055) (lf 1008916277895102488) (lf 1319055) (lf 1319055)) (node (lf 8191291231262545068174) (lf 981902374027870294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7986896951) (lf 134153237332060) (lf 7986896951) (lf 7986896951)) (node (lf 3318163) (lf 891803991590617126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 89620399128600) (lf 1044936275599786040) (lf 1335435)) (node (lf 133602945179827) (lf 8265123215508996046876) (lf 133602945179827) (lf 133602945179827)) (node (lf 778327) (lf 122607492284436) (lf 778327) (lf 778327)) (node (lf 9445872513900345131196) (lf 107758045659144) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5301739535) (lf 1117010366271782998) (lf 1062977062656868444) (lf 5301739535)) (node (lf 32439015923739) (lf 16644472952) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911047) (lf 860290894866645042) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 7748569336651822268428) (lf 3326221) (lf 3326221))) (node (node (lf 101165808427158) (lf 702645112269930520) (lf 101165808427158) (lf 101165808427158)) (node (lf 12027736546106338197510) (lf 13826064462) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577312605488510992464) (lf 111056580591679) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3260741) (lf 909834881834975252) (lf 3260741) (lf 3260741))) (node (node (lf 6509830173) (lf 8043744270026546003992) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 122606686879752) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 891789696731021320) (lf 66528440295513) (lf 66528440295513)) (node (lf 3309929) (lf 8707746001783609655338) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 12080930880) (lf 8707800054874742849596) (lf 1105927)) (node (lf 103366442524850) (lf 117653516058670) (lf 103366442524850) (lf 103366442524850)) (node (lf 843877) (lf 114362027737108) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 134148203937800) (lf 2105591) (lf 2105591))) (node (node (lf 3422724115) (lf 837755296490422288) (lf 3422724115) (lf 3422724115)) (node (lf 1423205656265465914) (lf 13423263798) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16712016101) (lf 101160975851576) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 846767993437601812) (lf 3522847) (lf 3522847))) (node (node (lf 14698111123) (lf 927840489486008344) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 1135030264822464608) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880243) (lf 122609505894480) (lf 16577880243) (lf 16577880243)) (node (lf 3457359) (lf 1062960569982205972) (lf 3457359) (lf 3457359))) (node (node (lf 19596607492) (lf 85769423536156) (lf 19596607492) (lf 19596607492)) (node (lf 1999058) (lf 12818513928) (lf 1999058) (lf 1999058)) (node (lf 141303956283625) (lf 111055640625160) (lf 141303956283625) (lf 141303956283625)) (node (lf 3277173) (lf 8560136024794692288562) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1188963496369373188) (lf 1116992774085738550) (lf 8560226106682844512324) (lf 1188963496369373188)) (node (lf 101717107957927) (lf 1117010363385823278) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990891) (lf 129749620613140) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 1044912086343385100) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237015) (lf 102258876825616) (lf 1237015) (lf 1237015)) (node (lf 516155) (lf 1135017069743407162) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 891820491177246788) (lf 16846250187) (lf 16846250187)) (node (lf 3359023) (lf 1062942977795899412) (lf 3359023) (lf 3359023))) (node (node (lf 846764701413228684) (lf 900822190256504856) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 120410416439435) (lf 15033303136) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104664576181) (lf 6174736447) (lf 139104664576181) (lf 139104664576181)) (node (lf 3490135) (lf 1099005860212703252) (lf 3490135) (lf 3490135))) (node (node (lf 32438747488267) (lf 837755296893321244) (lf 32438747488267) (lf 32438747488267)) (node (lf 53332287348761) (lf 860280996711710732) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255332411) (lf 93464662720520) (lf 8255332411) (lf 8255332411)) (node (lf 3383707) (lf 1044932977064869938) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155655) (lf 10939662352) (lf 7674755362948341383224) (lf 155655)) (node (lf 61026049810447) (lf 113260167282716) (lf 61026049810447) (lf 61026049810447)) (node (lf 68725987057755) (lf 122604942491660) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 882808885621522440) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944059559947) (lf 136352864952440) (lf 1062963868517204048) (lf 15944059559947)) (node (lf 136901614297269) (lf 123157382692928) (lf 136901614297269) (lf 136901614297269)) (node (lf 16443547845) (lf 882798991828877354) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 7674692288364302270476) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 136347495825424) (lf 48929945346057) (lf 48929945346057)) (node (lf 178125514752004) (lf 981897974504865856) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584210991) (lf 945864779774967878) (lf 7584210991) (lf 7584210991)) (node (lf 3277117) (lf 1098979471933243412) (lf 3277117) (lf 3277117))) (node (node (lf 1269903) (lf 117657945423896) (lf 1269903) (lf 1269903)) (node (lf 1712209) (lf 1117010363386036310) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1062977062656868447) (lf 16712130791) (lf 16712130791)) (node (lf 3490145) (lf 1044926379995103270) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 819744752848519196) (lf 882808886963765308) (lf 872488965)) (node (lf 102816619585683) (lf 102266661453870) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827031) (lf 122608163454996) (lf 1827031) (lf 1827031)) (node (lf 1153060609204256956) (lf 1098986069003108360) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 13892706443) (lf 136350381572208) (lf 13892706443) (lf 13892706443)) (node (lf 103916399648939) (lf 1008923976355545174) (lf 103916399648939) (lf 103916399648939)) (node (lf 15503777959) (lf 909832140035276850) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 9002947933666353479692) (lf 3490065) (lf 3490065))) (node (node (lf 1269787) (lf 819738698689396760) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 1638512) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990771) (lf 122609103241290) (lf 1990771) (lf 1990771)) (node (lf 3211591) (lf 1044942872669356052) (lf 3211591) (lf 3211591))) (node (node (lf 4362346513) (lf 8265123213309972791320) (lf 4362346513) (lf 4362346513)) (node (lf 12470512451469747699730) (lf 101161445556232) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 76971719622664) (lf 66528306077753) (lf 66528306077753)) (node (lf 3244397) (lf 7748542331546732412970) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4764803079) (lf 117659825102934) (lf 103360267747388) (lf 4764803079)) (node (lf 134153036562613) (lf 1638446) (lf 134153036562613) (lf 134153036562613)) (node (lf 942183) (lf 115455096930324) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 1062977062656868360) (lf 2056439) (lf 2056439))) (node (node (lf 5570453523) (lf 138546786975760) (lf 5570453523) (lf 5570453523)) (node (lf 103916399665309) (lf 136351656640566) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925227) (lf 1044957721445335096) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 936839987327189012) (lf 3260709) (lf 3260709))) (node (node (lf 8043618171440365453450) (lf 98966247964696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107132035269) (lf 13825343566) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727597867123) (lf 1062963868517261392) (lf 68727597867123) (lf 68727597867123)) (node (lf 3260753) (lf 114355383959572) (lf 3260753) (lf 3260753))) (node (node (lf 30239724199943) (lf 98966516006940) (lf 30239724199943) (lf 30239724199943)) (node (lf 48934106587207) (lf 14966030344) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284712) (lf 127550328307720) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 3375481) (lf 882803389405626418) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1006739467) (lf 927843788759089210) (lf 1062957271447470148) (lf 1006739467)) (node (lf 7010591510958326464662) (lf 1135043453861691438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 134155384815636) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 7305658327697637818380) (lf 8658034753) (lf 8658034753))) (node (node (lf 5838675991) (lf 138546787123216) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 138550948364346) (lf 1564855) (lf 1564855)) (node (lf 1941613) (lf 936856481008582724) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 891810587452260372) (lf 3506479) (lf 3506479))) (node (node (lf 103364630364300) (lf 9297996766251510611992) (lf 103364630364300) (lf 103364630364300)) (node (lf 981897982089117834) (lf 16912449648) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712114405) (lf 127550328922200) (lf 16712114405) (lf 16712114405)) (node (lf 3277145) (lf 6936804525309719674918) (lf 3277145) (lf 3277145))) (node (node (lf 12550758539) (lf 837755300114546716) (lf 12550758539) (lf 12550758539)) (node (lf 1549291054346977304) (lf 846753702135431180) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980599003) (lf 909824986230177800) (lf 16980599003) (lf 16980599003)) (node (lf 3506559) (lf 8707908135768241799218) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1106053) (lf 837759151089598488) (lf 936849883737489464) (lf 1106053)) (node (lf 1466419) (lf 10469900316) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067610) (lf 1062926485121916940) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658288700) (lf 103359999082504) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1206980094170578948) (lf 1335408) (lf 115454895652946) (lf 1206980094170578948)) (node (lf 16711622837) (lf 1638580) (lf 16711622837) (lf 16711622837)) (node (lf 7047274567) (lf 105014769713194) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 7453367388276404027404) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 6862891440528599253016) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369576645) (lf 981902372551442496) (lf 15369576645) (lf 15369576645)) (node (lf 131407344877774) (lf 108858027245638) (lf 131407344877774) (lf 131407344877774)) (node (lf 3440961) (lf 936852081955274772) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 136349643374616) (lf 1564823) (lf 1564823)) (node (lf 62128917192721) (lf 107764958093380) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 1099005867393450088) (lf 16577880247) (lf 16577880247)) (node (lf 3195235) (lf 9002812842170206535722) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1409392645) (lf 10469531676) (lf 9002893916859104002108) (lf 1409392645)) (node (lf 8929061901273753084066) (lf 117659824472110) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 106390194929471084095537232) (lf 122608700391444) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056863) (lf 1062960569982205960) (lf 1056863) (lf 1056863))) (node (node (lf 18143082815497) (lf 83567178874896) (lf 18143082815497) (lf 18143082815497)) (node (lf 9224227824150620029082) (lf 837769590544482358) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642341) (lf 1044957721042681906) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277077) (lf 1062926485121859596) (lf 3277077) (lf 3277077))) (node (node (lf 3959644179) (lf 1008889885857529880) (lf 3959644179) (lf 3959644179)) (node (lf 127007083520135) (lf 981897981886939214) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986896979) (lf 1062960569982378058) (lf 7986896979) (lf 7986896979)) (node (lf 3342663) (lf 108857557303316) (lf 3342663) (lf 3342663))) (node (node (lf 15100813469) (lf 9150593950447406153752) (lf 15100813469) (lf 15100813469)) (node (lf 14430134419) (lf 108864469516296) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950943288) (lf 1098955282677071880) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3285391) (lf 6936804531906789441586) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 837769597188259894) (lf 1044938474623041596) (lf 11208351879)) (node (lf 31339772698647) (lf 14362001454) (lf 31339772698647) (lf 31339772698647)) (node (lf 1892581) (lf 14965997588) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 846753699786293260) (lf 2023663) (lf 2023663))) (node (node (lf 945853788618670227) (lf 13423247376) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139100906021021) (lf 9150593966940080570422) (lf 139100906021021) (lf 139100906021021)) (node (lf 8255266859) (lf 909830485197799484) (lf 8255266859) (lf 8255266859)) (node (lf 3211559) (lf 1098969576328445972) (lf 3211559) (lf 3211559))) (node (node (lf 51131384569883) (lf 900819991233216536) (lf 51131384569883) (lf 51131384569883)) (node (lf 127557309112516) (lf 123159664394326) (lf 127557309112516) (lf 127557309112516)) (node (lf 1675407239156768882) (lf 115461539463250) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3195219) (lf 6174736404) (lf 3195219) (lf 3195219))) (node (node (lf 15503646887) (lf 981883685282988060) (lf 15503646887) (lf 15503646887)) (node (lf 118211661586583) (lf 129755190755336) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 846767993437601800) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 3539321) (lf 9002893911361545863218) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2885902347) (lf 102265521045562) (lf 9003074065242245660740) (lf 2885902347)) (node (lf 9076653868811560468630) (lf 12215287862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 860261) (lf 846767995786592294) (lf 860261) (lf 860261)) (node (lf 17249050873) (lf 765688908372852748) (lf 17249050873) (lf 17249050873))) (node (node (lf 10268893331) (lf 14362001424) (lf 10268893331) (lf 10268893331)) (node (lf 11806492703664705601568) (lf 1638464) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314408036) (lf 107764958068804) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 1062947375842476052) (lf 3359031) (lf 3359031))) (node (node (lf 778273) (lf 963853888912883736) (lf 778273) (lf 778273)) (node (lf 1695823) (lf 8265123242996786741326) (lf 1695823) (lf 1695823)) (node (lf 16980549813) (lf 129749620613208) (lf 16980549813) (lf 16980549813)) (node (lf 3391835) (lf 7674692302657953431590) (lf 3391835) (lf 3391835))) (node (node (lf 1053944578863022218) (lf 927827290380304412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398278219) (lf 891789698409218060) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 1062947375842476040) (lf 16846250203) (lf 16846250203)) (node (lf 10939662403) (lf 846777890921480248) (lf 10939662403) (lf 10939662403))))) (node (node (node (node (lf 1138823) (lf 10201096216) (lf 101161244491832) (lf 1138823)) (node (lf 1378164161762451474) (lf 8043708243428550230044) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1567320846489067548) (lf 91265840758804) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 141304224719085) (lf 1098981670956531720) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85771370446980) (lf 1008919579315667022) (lf 134148203970648) (lf 85771370446980)) (node (lf 33539064487979) (lf 14362771542) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 1044928579018416170) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 8707745985290935238668) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107210772) (lf 7600761203478323494936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1630279) (lf 1117015860944044096) (lf 1630279) (lf 1630279)) (node (lf 70926084186217) (lf 1062958370959122502) (lf 70926084186217) (lf 70926084186217)) (node (lf 3547567) (lf 1044938474622779412) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 8265069170114444247064) (lf 1318945) (lf 1318945)) (node (lf 14027440328) (lf 76972189384712) (lf 14027440328) (lf 14027440328)) (node (lf 9150697582724241866934) (lf 801717702841434120) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3178857) (lf 7674728333653995716650) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630683653) (lf 100067639058486) (lf 8560199080687033729084) (lf 4630683653)) (node (lf 103916265447603) (lf 12482723886) (lf 103916265447603) (lf 103916265447603)) (node (lf 140752589668560) (lf 111063492804628) (lf 140752589668560) (lf 140752589668560)) (node (lf 974943) (lf 115454895603720) (lf 974943) (lf 974943))) (node (node (lf 10035389081661512728584) (lf 1008889885857349648) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 35738222026781) (lf 927841584031465526) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904835915977) (lf 846777891391242296) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 8707908114877520871436) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 837768496938434584) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 1117010368754810966) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7718199347) (lf 114355585351760) (lf 7718199347) (lf 7718199347)) (node (lf 3260747) (lf 936859778536783892) (lf 3260747) (lf 3260747))) (node (node (lf 1400995) (lf 98966515859484) (lf 1400995) (lf 1400995)) (node (lf 8929206034056095482002) (lf 111057050353672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955257345633878072) (lf 101158828015624) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 3506545) (lf 7231970451485188653106) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13745036271623) (lf 927841589735833654) (lf 7674755369545411149892) (lf 13745036271623)) (node (lf 65424633258023) (lf 16643981358) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876131) (lf 127556167467028) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 936825693675880460) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1243008891927830546) (lf 12080513040) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16980091037) (lf 927843783054721082) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 103360469106748) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 891806189405683732) (lf 3162411) (lf 3162411))) (node (node (lf 51131384569877) (lf 8264961083723387158552) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328513094792527882) (lf 123159932829786) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104933028083) (lf 1044950569250971730) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342675) (lf 127550328897556) (lf 3342675) (lf 3342675))) (node (node (lf 15637880999) (lf 6863008536317934354460) (lf 15637880999) (lf 15637880999)) (node (lf 1108007568553951382) (lf 105012755857420) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615723) (lf 882798990016725000) (lf 8389615723) (lf 8389615723)) (node (lf 3391869) (lf 7748569357542543196210) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624254603) (lf 1597504) (lf 936859779073704010) (lf 13624254603)) (node (lf 66524279136281) (lf 102266661503034) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 105014501277734) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 6936804511016068513804) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 16643981328) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 138551887888448) (lf 614467) (lf 614467)) (node (lf 1639378441600868452) (lf 1044942872669577284) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211577) (lf 891813885987192852) (lf 3211577) (lf 3211577))) (node (node (lf 778255) (lf 1116976278525181976) (lf 778255) (lf 778255)) (node (lf 114912858300615) (lf 1008919573745631310) (lf 114912858300615) (lf 114912858300615)) (node (lf 8121147507) (lf 127550328922204) (lf 8121147507) (lf 8121147507)) (node (lf 3244381) (lf 7674728331454972461094) (lf 3244381) (lf 3244381))) (node (node (lf 15906349227) (lf 13423050780) (lf 15906349227) (lf 15906349227)) (node (lf 104576584825608357357895706) (lf 936825694683004940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 891813885987192840) (lf 2072701) (lf 2072701)) (node (lf 100066497314832) (lf 9002857885863061717048) (lf 100066497314832) (lf 100066497314832)))))) (node (node (node (node (node (lf 90117) (lf 113260637044752) (lf 891813887195267128) (lf 90117)) (node (lf 129754989936780) (lf 109961632677916) (lf 129754989936780) (lf 129754989936780)) (node (lf 1126021967331868826) (lf 76972190007308) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889558125) (lf 1044936275599491080) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13624500363) (lf 1638563) (lf 945870276863344720) (lf 13624500363)) (node (lf 1405189058732695576) (lf 13423247424) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 15638241477) (lf 1098969576328912934) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 8560117989505461846028) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 1008923970718318608) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 917568) (lf 1728707) (lf 1728707)) (node (lf 7584211051) (lf 1098986069003329604) (lf 7584211051) (lf 7584211051)) (node (lf 3506491) (lf 101161244229652) (lf 3506491) (lf 3506491))) (node (node (lf 1564833) (lf 1117002668952191000) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125297806) (lf 9150566962934502342742) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798647) (lf 134148203995228) (lf 7986798647) (lf 7986798647)) (node (lf 3375457) (lf 909818390100131878) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335443) (lf 1116982327987077144) (lf 1098979471933538360) (lf 1335443)) (node (lf 102816485367955) (lf 1134992876326748188) (lf 102816485367955) (lf 102816485367955)) (node (lf 778319) (lf 105015708942356) (lf 778319) (lf 778319)) (node (lf 1153060609606975676) (lf 107758314094600) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3154239499) (lf 119857707090010) (lf 1099005860212703324) (lf 3154239499)) (node (lf 67623924949035) (lf 16912908412) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 846774592856358962) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 936825694213242892) (lf 3375377) (lf 3375377))) (node (node (lf 12349284502) (lf 9150287705672744402968) (lf 12349284502) (lf 12349284502)) (node (lf 12027736550504384708614) (lf 14362935382) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323242064) (lf 111063492919370) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3293509) (lf 936856480001851412) (lf 3293509) (lf 3293509))) (node (node (lf 2214797329) (lf 8265105198911463276568) (lf 2214797329) (lf 2214797329)) (node (lf 63228026216531) (lf 105014769303560) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295481) (lf 909804095508938760) (lf 66528440295481) (lf 66528440295481)) (node (lf 3342697) (lf 9002893906963499352106) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1006706695) (lf 13423247523) (lf 9002947960054632546364) (lf 1006706695)) (node (lf 1098981675520925874) (lf 123151745286190) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 876645) (lf 114355585286164) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 127550328897544) (lf 2105583) (lf 2105583))) (node (node (lf 5570207763) (lf 85766202163216) (lf 5570207763) (lf 5570207763)) (node (lf 1423205656064114716) (lf 1117002670965456950) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638241481) (lf 105015709204536) (lf 15638241481) (lf 15638241481)) (node (lf 3178789) (lf 882796790993436692) (lf 3178789) (lf 3178789))) (node (node (lf 12550627467) (lf 963869286505037848) (lf 12550627467) (lf 12550627467)) (node (lf 114912455614661) (lf 117661569302606) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846315699) (lf 1044949475577888848) (lf 16846315699) (lf 16846315699)) (node (lf 3490127) (lf 1098989367538040852) (lf 3490127) (lf 3490127))) (node (node (lf 19596607492) (lf 1116978477548290076) (lf 19596607492) (lf 19596607492)) (node (lf 16376283332) (lf 6376062984) (lf 16376283332) (lf 16376283332)) (node (lf 141303956283577) (lf 114354578161672) (lf 141303956283577) (lf 141303956283577)) (node (lf 3309941) (lf 8707709977384637136946) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1188963496839159814) (lf 102265520652346) (lf 8707800059272789360708) (lf 1188963496839159814)) (node (lf 135802102669491) (lf 1117015860944044078) (lf 135802102669491) (lf 135802102669491)) (node (lf 1925283) (lf 129757338238996) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 1062926485121302540) (lf 8658067521) (lf 8658067521))) (node (node (lf 1677910035) (lf 524304) (lf 1677910035) (lf 1677910035)) (node (lf 516151) (lf 119859250413626) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 891820484734795844) (lf 16846250155) (lf 16846250155)) (node (lf 3408175) (lf 1098971775351734292) (lf 3408175) (lf 3408175))) (node (node (lf 87971467575436) (lf 102264782405656) (lf 87971467575436) (lf 87971467575436)) (node (lf 129206509461643) (lf 136354475212896) (lf 129206509461643) (lf 129206509461643)) (node (lf 16443662517) (lf 12818546776) (lf 16443662517) (lf 16443662517)) (node (lf 3178841) (lf 1099008059235991572) (lf 3178841) (lf 3178841))) (node (node (lf 58827831894059) (lf 900822190524940316) (lf 58827831894059) (lf 58827831894059)) (node (lf 66526426882073) (lf 765688908842614796) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255135803) (lf 828760191729549320) (lf 8255135803) (lf 8255135803)) (node (lf 3408255) (lf 1062947375842787378) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548871) (lf 136350381572112) (lf 909828285704781880) (lf 548871)) (node (lf 11142328850567594852390) (lf 117658213859356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332555816989) (lf 1044940126306500620) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 891816085010481160) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944059559941) (lf 14362632278) (lf 1062963868517236816) (lf 15944059559941)) (node (lf 12416639129) (lf 12080513088) (lf 12416639129) (lf 12416639129)) (node (lf 1099008067021611204) (lf 909832139498405930) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3318163) (lf 846753701665669132) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 702645107840745496) (lf 18143619751945) (lf 18143619751945)) (node (lf 1459221259480481796) (lf 1008919572671742016) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449731119) (lf 108864469663814) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 882808885621522452) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 119856968712216) (lf 1564827) (lf 1564827)) (node (lf 62128917192783) (lf 9298167939321234718810) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130775) (lf 1062977070374420584) (lf 16712130775) (lf 16712130775)) (node (lf 3514795) (lf 1098969576328855590) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 837759151358033948) (lf 882808887232200764) (lf 1409359877)) (node (lf 133603213631667) (lf 12080119854) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827023) (lf 107756703440916) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 108857557303304) (lf 1056891) (lf 1056891))) (node (node (lf 13892706439) (lf 702645106632753168) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 117659824685142) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 945860937054306354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 945832893468000268) (lf 3522833) (lf 3522833))) (node (node (lf 1946378259) (lf 83567179055128) (lf 1946378259) (lf 1946378259)) (node (lf 113812943986823) (lf 16644636792) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255348851) (lf 1044946177043005514) (lf 8255348851) (lf 8255348851)) (node (lf 3227975) (lf 1062957271447273492) (lf 3227975) (lf 3227975))) (node (node (lf 6509830161) (lf 9150566928849641881624) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668770955282) (lf 105015977410568) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 76971988058120) (lf 66528305946681) (lf 66528305946681)) (node (lf 3260781) (lf 1044928579018358826) (lf 3260781) (lf 3260781)))) (node (node (node (lf 2617368583) (lf 123157383241824) (lf 1044938474623008828) (lf 2617368583)) (node (lf 1499191) (lf 123158724870190) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 122609640030228) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 1099005860212703240) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 100067638165520) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021045) (lf 138550679928886) (lf 139100906021045) (lf 139100906021045)) (node (lf 8255283307) (lf 1098979471933562936) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 91265370996756) (lf 3309861) (lf 3309861))) (node (node (lf 1286173) (lf 1116991673835913240) (lf 1286173) (lf 1286173)) (node (lf 114362699792580) (lf 136353267253326) (lf 114362699792580) (lf 114362699792580)) (node (lf 68727597867109) (lf 1098992666073096272) (lf 68727597867109) (lf 68727597867109)) (node (lf 3293521) (lf 1044949469739221012) (lf 3293521) (lf 3293521))) (node (node (lf 1324114368627269638) (lf 109963243651100) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 103367511432038939215151126) (lf 127556167467016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812360888) (lf 129749619998728) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 3424633) (lf 882803389674061874) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1812045835) (lf 963872585778118714) (lf 1098986069003305028) (lf 1812045835)) (node (lf 9076653869361651925158) (lf 837769598329110582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315726437) (lf 860285396503117862) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 7748380185467472363532) (lf 8657969249) (lf 8657969249))) (node (node (lf 3691175955) (lf 1638416) (lf 3691175955) (lf 3691175955)) (node (lf 11806208975238779568160) (lf 9298086856935755857978) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930667) (lf 945863686705791044) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522863) (lf 936846584397053972) (lf 3522863) (lf 3522863))) (node (node (lf 103364831715468) (lf 109961363849240) (lf 103364831715468) (lf 103364831715468)) (node (lf 1053955576127045770) (lf 138555109113976) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136905641205941) (lf 127558314950744) (lf 136905641205941) (lf 136905641205941)) (node (lf 3293529) (lf 828753596807315494) (lf 3293529) (lf 3293529))) (node (node (lf 15772115115) (lf 9150422815860589019164) (lf 15772115115) (lf 15772115115)) (node (lf 12691900407449987498008) (lf 882810539720867852) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980598971) (lf 97862440861704) (lf 16980598971) (lf 16980598971)) (node (lf 3539327) (lf 9003056040948131495986) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 89620398735384) (lf 945857082723811384) (lf 1138821)) (node (lf 32439284424723) (lf 136349911810076) (lf 32439284424723) (lf 32439284424723)) (node (lf 1567305453124927516) (lf 1098983321835044876) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 114852675792889672121417788) (lf 103360267517960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1206980094371930116) (lf 917571) (lf 1044950569250914386) (lf 1206980094371930116)) (node (lf 16711622809) (lf 13423247472) (lf 16711622809) (lf 16711622809)) (node (lf 7047274535) (lf 93464864456746) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 7674728317161321299980) (lf 3227913) (lf 3227913))) (node (node (lf 48932092846101) (lf 702645109048705048) (lf 48932092846101) (lf 48932092846101)) (node (lf 13490495621) (lf 1008923970718318656) (lf 13490495621) (lf 13490495621)) (node (lf 62129856946281) (lf 122608834805830) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 945859281344233492) (lf 3473729) (lf 3473729))) (node (node (lf 1826967) (lf 138548666662936) (lf 1826967) (lf 1826967)) (node (lf 1513271053890756686) (lf 12818571352) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577781975) (lf 1099008059235991647) (lf 16577781975) (lf 16577781975)) (node (lf 3228003) (lf 828755795830571050) (lf 3228003) (lf 3228003)))) (node (node (node (lf 106501) (lf 1008895937198424092) (lf 891816086486958140) (lf 106501)) (node (lf 8929043885775664726162) (lf 100059853537326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106390194929471084095537184) (lf 108864469516308) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007727) (lf 114355115524104) (lf 1007727) (lf 1007727))) (node (node (lf 44531361882121) (lf 10200743952) (lf 44531361882121) (lf 44531361882121)) (node (lf 9224227824150619963546) (lf 102266795671606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1621357445551800420) (lf 1098976173398417458) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293461) (lf 1098955282677694476) (lf 3293461) (lf 3293461))) (node (node (lf 6107127827) (lf 1116976278525034520) (lf 6107127827) (lf 6107127827)) (node (lf 127008023109831) (lf 1008919579651211342) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986896947) (lf 1098989367538212938) (lf 7986896947) (lf 7986896947)) (node (lf 3162443) (lf 108857825738772) (lf 3162443) (lf 3162443))) (node (node (lf 15100813465) (lf 9298167903037351002136) (lf 15100813465) (lf 15100813465)) (node (lf 16309248211) (lf 108858027065352) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445950812216) (lf 91262015406088) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3375473) (lf 7231952437086679138354) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208417415) (lf 100066497396790) (lf 1062952873400959036) (lf 11208417415)) (node (lf 65424767508519) (lf 14630469678) (lf 65424767508519) (lf 65424767508519)) (node (lf 1925349) (lf 12818546708) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 882782497342128140) (lf 2023647) (lf 2023647))) (node (node (lf 15944596496403) (lf 1474576) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685058205) (lf 1116992771199991862) (lf 12685058205) (lf 12685058205)) (node (lf 7181262891) (lf 936853738470637628) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 828755793682972692) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 100065759117336) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 14362214486) (lf 1663051) (lf 1663051)) (node (lf 1675405039932162148) (lf 115455097012306) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3227987) (lf 127550328864788) (lf 3227987) (lf 3227987))) (node (node (lf 1035927981061849222) (lf 1008905283047260188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804116164759) (lf 129749620613128) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410180968632) (lf 91265370996744) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 3187075) (lf 9002902918560800620594) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033517067) (lf 1116994973108994106) (lf 945864779305205830) (lf 5033517067)) (node (lf 1515577) (lf 100067638640694) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 945860936248999974) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 6936777489418304241676) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268893319) (lf 14630469648) (lf 10268893319) (lf 10268893319)) (node (lf 11806492703664705568800) (lf 123158724870208) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1639371844329750628) (lf 107758515617860) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424567) (lf 1098976173398310932) (lf 3424567) (lf 3424567))) (node (node (lf 221207) (lf 981868287690801176) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 981897975981359182) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443547829) (lf 134153237332056) (lf 16443547829) (lf 16443547829)) (node (lf 3473755) (lf 846767995316830246) (lf 3473755) (lf 3473755))) (node (node (lf 1548459) (lf 1008892084880932892) (lf 1548459) (lf 1548459)) (node (lf 67626206978131) (lf 909832137485139980) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250171) (lf 1098976173398310920) (lf 16846250171) (lf 16846250171)) (node (lf 89620398407696) (lf 846777891189915704) (lf 89620398407696) (lf 89620398407696))))) (node (node (node (node (lf 1204359) (lf 963859940656201752) (lf 1044936275599753272) (lf 1204359)) (node (lf 1378164162030886930) (lf 8265069172313467502620) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1826911) (lf 122606686879764) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 891820483057057800) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1140973579) (lf 113260637323342) (lf 1062977062656868440) (lf 1140973579)) (node (lf 33539064422427) (lf 14631207002) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577798375) (lf 1062954526829281322) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 9002893890470824935436) (lf 3195149) (lf 3195149))) (node (node (lf 84628054252200188107210760) (lf 7895909108658213191704) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 56630687948871) (lf 136347495825472) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129722695761) (lf 1098987173548294214) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178821) (lf 1062952873400696852) (lf 3178821) (lf 3178821))) (node (node (lf 2214830105) (lf 927825093638864920) (lf 2214830105) (lf 2214830105)) (node (lf 15034097870) (lf 12817956872) (lf 15034097870) (lf 15034097870)) (node (lf 2039929) (lf 828739301008310280) (lf 2039929) (lf 2039929)) (node (lf 3211625) (lf 882798991359115306) (lf 3211625) (lf 3211625)))) (node (node (node (lf 565253) (lf 100067638272054) (lf 936852082492309564) (lf 565253)) (node (lf 134702591025331) (lf 102262098051118) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709957996704) (lf 111057050353684) (lf 123709957996704) (lf 123709957996704)) (node (lf 909407) (lf 6174736392) (lf 909407) (lf 909407))) (node (node (lf 1204243) (lf 83570400100368) (lf 1204243) (lf 1204243)) (node (lf 68723839311931) (lf 1008906378532094006) (lf 68723839311931) (lf 68723839311931)) (node (lf 16712016103) (lf 882810542673657912) (lf 16712016103) (lf 16712016103)) (node (lf 3359007) (lf 9003056020057410568204) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 98966247571480) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 1008926176720978010) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846332147) (lf 122609505861712) (lf 16846332147) (lf 16846332147)) (node (lf 3293515) (lf 111056580591636) (lf 3293515) (lf 3293515))) (node (node (lf 1466531) (lf 85766202310684) (lf 1466531) (lf 1466531)) (node (lf 16443400389) (lf 114362027737096) (lf 16443400389) (lf 16443400389)) (node (lf 136905775554793) (lf 103358119706632) (lf 136905775554793) (lf 136905775554793)) (node (lf 3539313) (lf 7305757427780161077298) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13745036271621) (lf 963870386754863158) (lf 7748569367438147846212) (lf 13745036271621)) (node (lf 65424633159703) (lf 16912449582) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925351) (lf 127550328922132) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 945832893064839180) (lf 2105473) (lf 2105473))) (node (node (lf 1243006692703223812) (lf 100059853537296) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1135011022429913244) (lf 102262098100282) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15906726059) (lf 1044940129527726140) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 909820588183601172) (lf 3244331) (lf 3244331))) (node (node (lf 51131384569869) (lf 819738702581776408) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328519691862294538) (lf 14630649946) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712114419) (lf 1062964968028889170) (lf 16712114419) (lf 16712114419)) (node (lf 3359063) (lf 129749620588564) (lf 3359063) (lf 3359063))) (node (node (lf 1908921) (lf 819740898383806492) (lf 1908921) (lf 1908921)) (node (lf 1108007568553853078) (lf 76972189450252) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 909820588183601160) (lf 8389615707) (lf 8389615707)) (node (lf 3416479) (lf 936846584934170674) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11476787339) (lf 117658683621440) (lf 1044946171204403274) (lf 11476787339)) (node (lf 66524816023577) (lf 12483723322) (lf 66524816023577) (lf 66524816023577)) (node (lf 958565) (lf 122606687322150) (lf 958565) (lf 958565)) (node (lf 3187075) (lf 7231952416195958210572) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 16912449552) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 13825065024) (lf 680003) (lf 680003)) (node (lf 16980484331) (lf 1062957271447273535) (lf 16980484331) (lf 16980484331)) (node (lf 3277113) (lf 909828284765110292) (lf 3277113) (lf 3277113))) (node (node (lf 86441664369572614215221262) (lf 1134990677303099416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532717255) (lf 9150593980134220103758) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 127558314950748) (lf 8121147479) (lf 8121147479)) (node (lf 3277149) (lf 882796792604295206) (lf 3277149) (lf 3277149))) (node (node (lf 1548429) (lf 927851484870721564) (lf 1548429) (lf 1548429)) (node (lf 138003407855819) (lf 945860934504169484) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084845) (lf 936849882931986440) (lf 68727732084845) (lf 68727732084845)) (node (lf 102265520603152) (lf 7305793459875714990136) (lf 102265520603152) (lf 102265520603152)))))) (node (node (node (node (node (lf 155653) (lf 117658683621392) (lf 891813887463702584) (lf 155653)) (node (lf 25841409253391) (lf 1117002669220626460) (lf 25841409253391) (lf 25841409253391)) (node (lf 1126021967331803290) (lf 105012756447244) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366109) (lf 1062950674377408520) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7453250302387237781643) (lf 123158725419104) (lf 114355384025168) (lf 7453250302387237781643)) (node (lf 12416639157) (lf 1474624) (lf 12416639157) (lf 12416639157)) (node (lf 16443613413) (lf 846770194809847850) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 9002839847275296391180) (lf 3260675) (lf 3260675))) (node (node (lf 13745439023113) (lf 1135024762163740688) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 16643981376) (lf 1613893) (lf 1613893)) (node (lf 7584211047) (lf 909835989198389318) (lf 7584211047) (lf 7584211047)) (node (lf 3178813) (lf 1044936275599491092) (lf 3178813) (lf 3178813))) (node (node (lf 1826977) (lf 1135017067461705752) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125265038) (lf 9298140915524447191126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986667575) (lf 134155384815708) (lf 7986667575) (lf 7986667575)) (node (lf 3440993) (lf 945847187119161382) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 98966986522652) (lf 9003056044246666379320) (lf 7158066364012550996100)) (node (lf 133603213615283) (lf 9298275991627431346204) (lf 133603213615283) (lf 133603213615283)) (node (lf 1843423) (lf 101161445556244) (lf 1843423) (lf 1843423)) (node (lf 1153060609606910140) (lf 1044942872669356040) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 3154239495) (lf 123156241973344) (lf 9003074085033454960744) (lf 3154239495)) (node (lf 94905178124558541550665754) (lf 1008919578309034062) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 882810542271004722) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 936825694481678348) (lf 3440913) (lf 3440913))) (node (node (lf 101165808427158) (lf 9297861658262689251352) (lf 101165808427158) (lf 101165808427158)) (node (lf 98531217821735768159698950) (lf 14631370842) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577380161132323209296) (lf 111057050468426) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3342661) (lf 107758045659156) (lf 3342661) (lf 3342661))) (node (node (lf 4362346521) (lf 963853890657894424) (lf 4362346521) (lf 4362346521)) (node (lf 12470512453668972421186) (lf 105015306240008) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 70926621122665) (lf 936825693675814920) (lf 70926621122665) (lf 70926621122665)) (node (lf 3178861) (lf 7453376411968333201450) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1543577607) (lf 1474723) (lf 945859281747066940) (lf 1543577607)) (node (lf 134152768102578) (lf 136347495432238) (lf 134152768102578) (lf 134152768102578)) (node (lf 942181) (lf 122609505796116) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 129749620588552) (lf 2105567) (lf 2105567))) (node (node (lf 3422740499) (lf 10469212176) (lf 3422740499) (lf 3422740499)) (node (lf 1423205656265465884) (lf 117659958689846) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16712016073) (lf 105015709237304) (lf 16712016073) (lf 16712016073)) (node (lf 3195173) (lf 891803990382395412) (lf 3195173) (lf 3195173))) (node (node (lf 14698111115) (lf 981883685014552600) (lf 14698111115) (lf 14698111115)) (node (lf 128106595147973) (lf 119860592590926) (lf 128106595147973) (lf 128106595147973)) (node (lf 16309182643) (lf 1044949469739343952) (lf 16309182643) (lf 16309182643)) (node (lf 3539279) (lf 945870276460675092) (lf 3539279) (lf 3539279))) (node (node (lf 19596607492) (lf 819754098697355292) (lf 19596607492) (lf 19596607492)) (node (lf 1999044) (lf 12818546696) (lf 1999044) (lf 1999044)) (node (lf 136905641238713) (lf 5905743880) (lf 136905641238713) (lf 136905641238713)) (node (lf 3342709) (lf 9002857882564526833714) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1188963496839159812) (lf 109963646361658) (lf 9002947964452679057476) (lf 1188963496839159812)) (node (lf 100617327796375) (lf 1135030259721961518) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990819) (lf 134153237331988) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 1098955282677137420) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677910023) (lf 123151745286160) (lf 1677910023) (lf 1677910023)) (node (lf 516143) (lf 12483166266) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 909834889686761540) (lf 15772246187) (lf 15772246187)) (node (lf 3440943) (lf 828760191729549332) (lf 3440943) (lf 3440943))) (node (node (lf 103364831715482) (lf 8264979098121896673304) (lf 103364831715482) (lf 103364831715482)) (node (lf 129207314768011) (lf 138553498501216) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980582645) (lf 6376095832) (lf 16980582645) (lf 16980582645)) (node (lf 3211609) (lf 6936777503711955402790) (lf 3211609) (lf 3211609))) (node (node (lf 1342130966160039946) (lf 102265050841116) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 66526963769369) (lf 860285394758287372) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599027) (lf 846774590507466760) (lf 16980599027) (lf 16980599027)) (node (lf 3441023) (lf 1098976173398622258) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 98966986489880) (lf 7748569360841078079544) (lf 155659)) (node (lf 11142328850567594852366) (lf 119857237147676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718605853) (lf 1044912086343999500) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 936852081955274760) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1206973497100812292) (lf 14631067738) (lf 1098992666073071696) (lf 1206973497100812292)) (node (lf 16711622839) (lf 136351522422848) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 93464394457130) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8560136003903971360780) (lf 3350935) (lf 3350935))) (node (node (lf 31338296188949) (lf 810733705034432536) (lf 31338296188949) (lf 31338296188949)) (node (lf 1459221259480481796) (lf 1117005965339246656) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943823) (lf 108858027212870) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 891816085010481172) (lf 3375425) (lf 3375425))) (node (node (lf 1826971) (lf 123155503644696) (lf 1826971) (lf 1826971)) (node (lf 53331750412305) (lf 1117015860944175200) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130743) (lf 1099005865245966440) (lf 16712130743) (lf 16712130743)) (node (lf 3539297) (lf 1062940778773053478) (lf 3539297) (lf 3539297)))) (node (node (node (lf 73733) (lf 89620667170844) (lf 8560172059089269456956) (lf 73733)) (node (lf 133603213598867) (lf 13423247406) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843297) (lf 107764957872148) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 111056580591624) (lf 1056887) (lf 1056887))) (node (node (lf 113259295359110) (lf 98966247243792) (lf 113259295359110) (lf 113259295359110)) (node (lf 7010609527555859234970) (lf 1008926175378800730) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1908841) (lf 105015306551346) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 76971988680716) (lf 3178773) (lf 3178773))) (node (node (lf 3959660571) (lf 10200924184) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 16913072252) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679251) (lf 1044946171204460618) (lf 7852679251) (lf 7852679251)) (node (lf 3260743) (lf 1098986069003108372) (lf 3260743) (lf 3260743))) (node (node (lf 6510092321) (lf 9298140881439586730008) (lf 6510092321) (lf 6510092321)) (node (lf 14698602707) (lf 107764957872136) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 1044912086343319560) (lf 66527500640313) (lf 66527500640313)) (node (lf 3309933) (lf 1062942977796276266) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2617434119) (lf 12080930928) (lf 1062952873400926268) (lf 2617434119)) (node (lf 31339772796967) (lf 138551887888430) (lf 31339772796967) (lf 31339772796967)) (node (lf 942147) (lf 12818513940) (lf 942147) (lf 942147)) (node (lf 2056415) (lf 747674506507747340) (lf 2056415) (lf 2056415))) (node (node (lf 12013756563) (lf 102266661453840) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 9150512902146787754038) (lf 12685107357) (lf 12685107357)) (node (lf 7315742795) (lf 882810542942093372) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 91265639432212) (lf 3326245) (lf 3326245))) (node (node (lf 15944730714125) (lf 1135006072345427992) (lf 15944730714125) (lf 15944730714125)) (node (lf 127556839325892) (lf 138552290541646) (lf 127556839325892) (lf 127556839325892)) (node (lf 13724936103172250681444) (lf 115461539430482) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342673) (lf 1062963868517138452) (lf 3342673) (lf 3342673))) (node (node (lf 1324114369164140550) (lf 12080873500) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 103367511432038939215052822) (lf 127550328922120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284664) (lf 134148203380744) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 3449251) (lf 8560172053591711318066) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2885787659) (lf 981886984287633466) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 100067638247478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 860288695038050342) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 747674509863337996) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691175943) (lf 13422690320) (lf 3691175943) (lf 3691175943)) (node (lf 11806492703664705601592) (lf 1135009369001164858) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930661) (lf 107764958036036) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162419) (lf 97862440861716) (lf 3162419) (lf 3162419))) (node (node (lf 270363) (lf 10201071640) (lf 270363) (lf 270363)) (node (lf 1053962173196812426) (lf 8043744299713359953998) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712114357) (lf 129749620555839) (lf 16712114357) (lf 16712114357)) (node (lf 3342681) (lf 7231970444888118886438) (lf 3342681) (lf 3342681))) (node (node (lf 15771984011) (lf 109961632284700) (lf 15771984011) (lf 15771984011)) (node (lf 1549304248956297240) (lf 882782499154460684) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846315739) (lf 97862709297160) (lf 16846315739) (lf 16846315739)) (node (lf 10939293712) (lf 9003074055346641010738) (lf 10939293712) (lf 10939293712))))) (node (node (node (node (lf 1204357) (lf 109962102767640) (lf 945857082992246840) (lf 1204357)) (node (lf 63225878470707) (lf 138548935098396) (lf 63225878470707) (lf 63225878470707)) (node (lf 12839492374438441861148) (lf 1098955282677751820) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245805) (lf 1044938474622779400) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537246859) (lf 16912769148) (lf 127550328897624) (lf 10537246859)) (node (lf 1116994424628740248) (lf 138551888347260) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7986798631) (lf 122606955757610) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 882782498953134092) (lf 3293449) (lf 3293449))) (node (node (lf 48932092846089) (lf 900805697581842456) (lf 48932092846089) (lf 48932092846089)) (node (lf 15369543813) (lf 1117010363385823296) (lf 15369543813) (lf 15369543813)) (node (lf 62129856946257) (lf 1044943978019749958) (lf 62129856946257) (lf 62129856946257)) (node (lf 3506497) (lf 103359999082516) (lf 3506497) (lf 3506497))) (node (node (lf 1564815) (lf 7896134288639582126104) (lf 1564815) (lf 1564815)) (node (lf 1513262256791076880) (lf 127558314950719) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577781943) (lf 76967156219912) (lf 16577781943) (lf 16577781943)) (node (lf 3309923) (lf 846770194340085802) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4630618117) (lf 89620667564060) (lf 8560181066288524214332) (lf 4630618117)) (node (lf 8929061900174174208146) (lf 1116992771199516718) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 106390194929471084095471648) (lf 108858027065364) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007711) (lf 114355383959560) (lf 1007711) (lf 1007711))) (node (node (lf 44532435656717) (lf 927825091356721168) (lf 44532435656717) (lf 44532435656717)) (node (lf 9224227823600260169882) (lf 109963377115190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1621361843598311524) (lf 1098976173398679602) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424537) (lf 1044912086343974924) (lf 3424537) (lf 3424537))) (node (node (lf 3959644171) (lf 1134990677302951960) (lf 3959644171) (lf 3959644171)) (node (lf 118211393151111) (lf 981902379933450326) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255332435) (lf 945870277333106768) (lf 8255332435) (lf 8255332435)) (node (lf 3195211) (lf 1062958370958917652) (lf 3195211) (lf 3195211))) (node (node (lf 123156108116120) (lf 1116976278525575192) (lf 123156108116120) (lf 123156108116120)) (node (lf 14698569875) (lf 122608834625544) (lf 14698569875) (lf 14698569875)) (node (lf 113643491687329514818043960) (lf 93461307097096) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (node (lf 3457393) (lf 828760193877082162) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 109963377926198) (lf 8707908141265799938108) (lf 13356032135)) (node (lf 65424767508503) (lf 15033172014) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990885) (lf 6376095764) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 891789696731086860) (lf 2023615) (lf 2023615))) (node (node (lf 10182728842672787832836) (lf 113261777895440) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16980091061) (lf 109963645550650) (lf 16980091061) (lf 16980091061)) (node (lf 16040960235) (lf 936852082962071612) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 846770192460890132) (lf 3309863) (lf 3309863))) (node (node (lf 33537050976269) (lf 7600878297068635340824) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328519692063694914) (lf 136353804124246) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1675407238955417700) (lf 122609640112210) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3277139) (lf 129749620555796) (lf 3277139) (lf 3277139))) (node (node (lf 1515687) (lf 98966516400156) (lf 1515687) (lf 1515687)) (node (lf 1108007568553951430) (lf 134153237331976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 828755793682972680) (lf 2056315) (lf 2056315)) (node (lf 3219847) (lf 8560199075189475590194) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597722763) (lf 1335360) (lf 108857825886278) (lf 9597722763)) (node (lf 35737953558553) (lf 1116992775226589238) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315693637) (lf 105014501244966) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 8560090967907697573900) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282175639) (lf 15033171984) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 13422690368) (lf 565315) (lf 565315)) (node (lf 1639378441600868458) (lf 122608700588100) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506487) (lf 846777889042399252) (lf 3506487) (lf 3506487))) (node (node (lf 221199) (lf 1008889885857677336) (lf 221199) (lf 221199)) (node (lf 100949364644900102929465358) (lf 9150566958536455831630) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298276040563618513076) (lf 134148203995224) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3490139) (lf 8560136018197622521894) (lf 3490139) (lf 3490139))) (node (node (lf 1400973) (lf 85769423683612) (lf 1400973) (lf 1400973)) (node (lf 67626072694859) (lf 909804096918732812) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 846777889042399240) (lf 16846119099) (lf 16846119099)) (node (lf 89620666875920) (lf 8560136028093227171896) (lf 89620666875920) (lf 89620666875920))))) (node (node (node (node (lf 1335431) (lf 963877532842246168) (lf 1062950674377670712) (lf 1335431)) (node (lf 102816619602099) (lf 8043744272225569259548) (lf 102816619602099) (lf 102816619602099)) (node (lf 794719) (lf 122606955347988) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 909834881834975240) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1140973575) (lf 1008923975214694486) (lf 1099005860212703320) (lf 1140973575)) (node (lf 67624059232299) (lf 15033860192) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638257863) (lf 1098983323848310826) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 8560181039900245147660) (lf 3244301) (lf 3244301))) (node (node (lf 101165808427158) (lf 8043483061248158040088) (lf 101165808427158) (lf 101165808427158)) (node (lf 12027736550504854511682) (lf 138546787516480) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 111225898279995991999184976) (lf 1098987168514957382) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3195205) (lf 1098981670956531732) (lf 3195205) (lf 3195205))) (node (node (lf 2214830097) (lf 9150512885654113337368) (lf 2214830097) (lf 2214830097)) (node (lf 123159329751240) (lf 6375505928) (lf 123159329751240) (lf 123159329751240)) (node (lf 66528440393833) (lf 846753699786227720) (lf 66528440393833) (lf 66528440393833)) (node (lf 3228009) (lf 882798991627550762) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221601413) (lf 102266662314042) (lf 936852082760745020) (lf 13221601413)) (node (lf 134702859460787) (lf 13422297134) (lf 134702859460787) (lf 134702859460787)) (node (lf 140752589668512) (lf 122609103093780) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138689183988937637950) (lf 127550328864776) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1543675923) (lf 1116976278524854288) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860061) (lf 100063074844726) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257865) (lf 936853738202202168) (lf 15638257865) (lf 15638257865)) (node (lf 3473695) (lf 801731996492808212) (lf 3473695) (lf 3473695))) (node (node (lf 14698127515) (lf 109963243618328) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 123158725001312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443662547) (lf 114362027835472) (lf 16443662547) (lf 16443662547)) (node (lf 3342667) (lf 111056849027092) (lf 3342667) (lf 3342667))) (node (node (lf 2392068) (lf 10469359644) (lf 2392068) (lf 2392068)) (node (lf 16376283332) (lf 114355585286152) (lf 16376283332) (lf 16376283332)) (node (lf 136905775554745) (lf 107756703088648) (lf 136905775554745) (lf 136905775554745)) (node (lf 3178869) (lf 7674692309255023198258) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9739988966106397196292) (lf 1008906383028650038) (lf 936856480538820676) (lf 9739988966106397196292)) (node (lf 93696104730989123407855638) (lf 1135020364117164078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990887) (lf 127558314950676) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 76971719688204) (lf 8658067577) (lf 8658067577))) (node (node (lf 1243008891726479364) (lf 12214255632) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 1116994970222854202) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 1044938474623066172) (lf 16040943819) (lf 16040943819)) (node (lf 3309867) (lf 936842186350477332) (lf 3309867) (lf 3309867))) (node (node (lf 85837127663781805736280084) (lf 9297978751853001097240) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 136354072559706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905641320629) (lf 1098993770618060882) (lf 136905641320629) (lf 136905641320629)) (node (lf 3424599) (lf 134148203970580) (lf 3424599) (lf 3424599))) (node (node (lf 15570763942) (lf 100066027552796) (lf 15570763942) (lf 15570763942)) (node (lf 9076798001593970114710) (lf 122604941901836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 936842186350477320) (lf 8389615675) (lf 8389615675)) (node (lf 3539325) (lf 9002947954557074407474) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13624270987) (lf 123156241842240) (lf 1062960569982320714) (lf 13624270987)) (node (lf 1405189058732695606) (lf 963872586918969402) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 827461) (lf 1044940128051331110) (lf 827461) (lf 827461)) (node (lf 3195139) (lf 7674674273965792755724) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 1008919572671741968) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 14362001472) (lf 1614019) (lf 1614019)) (node (lf 16980484325) (lf 1062957277017636932) (lf 16980484325) (lf 16980484325)) (node (lf 3359035) (lf 936849882931986452) (lf 3359035) (lf 3359035))) (node (node (lf 1319067) (lf 13423018008) (lf 1319067) (lf 1319067)) (node (lf 131405532717199) (lf 1117005965339525198) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 129749620613212) (lf 8121147447) (lf 8121147447)) (node (lf 3293533) (lf 8560172046994641551398) (lf 3293533) (lf 3293533))) (node (node (lf 1941693) (lf 963880281889751068) (lf 1941693) (lf 1941693)) (node (lf 120410684874907) (lf 945832893937762316) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019293) (lf 945857082320945160) (lf 68727732019293) (lf 68727732019293)) (node (lf 10939269136) (lf 7674728341350577111096) (lf 10939269136) (lf 10939269136)))))) (node (node (node (node (node (lf 90119) (lf 123156241842192) (lf 8707755016679445807160) (lf 90119)) (node (lf 61026049810471) (lf 1135017067730141212) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956382669815962) (lf 76972190040076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 1098979471933243400) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1155085) (lf 13423108208) (lf 1044949469739286608) (lf 1155085)) (node (lf 101717107974297) (lf 117659824472128) (lf 101717107974297) (lf 101717107974297)) (node (lf 15906676933) (lf 882810541734133802) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 7231970430594467725324) (lf 3285391) (lf 3285391))) (node (node (lf 31337759301641) (lf 1117015860944044048) (lf 31337759301641) (lf 31337759301641)) (node (lf 178127595151426) (lf 16912449600) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584211023) (lf 936857580520210502) (lf 7584211023) (lf 7584211023)) (node (lf 3244349) (lf 1062950674377408532) (lf 3244349) (lf 3244349))) (node (node (lf 1269911) (lf 113259898847256) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 1008923971792142422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 1062977068226936936) (lf 16712130803) (lf 16712130803)) (node (lf 3473761) (lf 91265639841830) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1089541) (lf 98966516031516) (lf 7674728343549600366652) (lf 1089541)) (node (lf 133602810945683) (lf 100067638165550) (lf 133602810945683) (lf 133602810945683)) (node (lf 1827035) (lf 105015977410580) (lf 1827035) (lf 1827035)) (node (lf 1139548161054703804) (lf 1062957271447273480) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5301985295) (lf 1117015863829921888) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 113261778174030) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 891817741525762098) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 8560226075896518934540) (lf 3457297) (lf 3457297))) (node (node (lf 12349341849) (lf 98966247424024) (lf 12349341849) (lf 12349341849)) (node (lf 118211393167559) (lf 15034024032) (lf 118211393167559) (lf 118211393167559)) (node (lf 13577380161132188991568) (lf 111057050501194) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3162439) (lf 107758314094612) (lf 3162439) (lf 3162439))) (node (node (lf 6509830169) (lf 9298122867041077215256) (lf 6509830169) (lf 6509830169)) (node (lf 12470404365078690807826) (lf 105015708942344) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077785) (lf 945832893064773640) (lf 66528306077785) (lf 66528306077785)) (node (lf 3195245) (lf 891806190613872682) (lf 3195245) (lf 3195245)))) (node (node (node (lf 2617319431) (lf 1474627) (lf 8560235109484052758588) (lf 2617319431)) (node (lf 134153036538034) (lf 138546787123246) (lf 134153036538034) (lf 134153036538034)) (node (lf 876647) (lf 115461539381268) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 134148203970568) (lf 2105535) (lf 2105535))) (node (node (lf 5570256915) (lf 376848) (lf 5570256915) (lf 5570256915)) (node (lf 12685107381) (lf 123157516910646) (lf 12685107381) (lf 12685107381)) (node (lf 1117020816129425608) (lf 101161445851192) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227941) (lf 909818389160312852) (lf 3227941) (lf 3227941))) (node (node (lf 14698373275) (lf 1008905282778824728) (lf 14698373275) (lf 14698373275)) (node (lf 128107132035271) (lf 123159127523406) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007157) (lf 1062963874087403600) (lf 2007157) (lf 2007157)) (node (lf 3178833) (lf 114355115524116) (lf 3178833) (lf 3178833))) (node (node (lf 1368103) (lf 837768497206870044) (lf 1368103) (lf 1368103)) (node (lf 1761367) (lf 6376095752) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 6174179336) (lf 141303956185273) (lf 141303956185273)) (node (lf 3252619) (lf 7674728338052042227762) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138699) (lf 12483584058) (lf 107758314258500) (lf 1138699)) (node (lf 135801968418983) (lf 138546787516462) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 134148203995156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 6936723446222775697420) (lf 8658034785) (lf 8658034785))) (node (node (lf 3691192343) (lf 136347495432208) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 136351925076026) (lf 1564859) (lf 1564859)) (node (lf 9224444023324234301610) (lf 909834883244310596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 882803388063301652) (lf 3457327) (lf 3457327))) (node (node (lf 846764701413228684) (lf 9150422813661565763608) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1053962173398212802) (lf 16643981424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104933028021) (lf 127556167467096) (lf 139104933028021) (lf 139104933028021)) (node (lf 3227993) (lf 9002812839971183280166) (lf 3227993) (lf 3227993))) (node (node (lf 1342130966965346314) (lf 8264979100320919928860) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1549304248956297302) (lf 860288693293219852) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599019) (lf 882803388063301640) (lf 16980599019) (lf 16980599019)) (node (lf 3473791) (lf 1044932977064902706) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 9518817189505810874372) (lf 819744752580083736) (lf 936849883469054008) (lf 9518817189505810874372)) (node (lf 11142328850567594819598) (lf 123155772080156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057693) (lf 1062954524816015372) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 945859281344233480) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1206980094371930122) (lf 15033720928) (lf 9003074071839315427408) (lf 1206980094371930122)) (node (lf 12416622745) (lf 138550545711168) (lf 12416622745) (lf 12416622745)) (node (lf 7986815079) (lf 105014769680426) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 8707709956493916209164) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 6715317487938654404632) (lf 31337759285257) (lf 31337759285257)) (node (lf 1459221259480481796) (lf 1135020364117164096) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 122608834773062) (lf 16040911055) (lf 16040911055)) (node (lf 3408193) (lf 909830483788398612) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 10201464856) (lf 1237135) (lf 1237135)) (node (lf 62127843434513) (lf 1135043453861691504) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880279) (lf 1099005860212703327) (lf 16577880279) (lf 16577880279)) (node (lf 3162467) (lf 9003074048749571244070) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630585349) (lf 10940022812) (lf 8707746011679214305340) (lf 4630585349)) (node (lf 6863008549520194945170) (lf 1474606) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555800657) (lf 107758515421204) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056879) (lf 111056849027080) (lf 1056879) (lf 1056879))) (node (node (lf 9346855575561) (lf 819738698689216528) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150620029098) (lf 123157382824032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642343) (lf 122607492628530) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195157) (lf 1044912086343942156) (lf 3195157) (lf 3195157))) (node (node (lf 6107144219) (lf 963853888912736280) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 963883583377424462) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852679219) (lf 1062960575552520266) (lf 7852679219) (lf 7852679219)) (node (lf 3293511) (lf 909835981346619412) (lf 3293511) (lf 3293511))) (node (node (lf 10805813401) (lf 1008889886931681304) (lf 10805813401) (lf 10805813401)) (node (lf 16309215443) (lf 107758515421192) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943320) (lf 1062926485121237000) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 3342701) (lf 1098971775352111146) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4765048839) (lf 138550546030716) (lf 1098981670956761148) (lf 4765048839)) (node (lf 31339772796951) (lf 13825065006) (lf 31339772796951) (lf 31339772796951)) (node (lf 13060808272824844976194) (lf 6376062996) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056383) (lf 828739301008375820) (lf 2056383) (lf 2056383))) (node (node (lf 14161436819) (lf 12080119824) (lf 14161436819) (lf 14161436819)) (node (lf 16980091067) (lf 963870383332311094) (lf 16980091067) (lf 16980091067)) (node (lf 7315742763) (lf 882808887433527356) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 1062940778772611092) (lf 3162407) (lf 3162407))) (node (node (lf 33537051025429) (lf 819738699360550936) (lf 33537051025429) (lf 33537051025429)) (node (lf 127557309112518) (lf 119861129461846) (lf 127557309112518) (lf 127557309112518)) (node (lf 13724936103172250681444) (lf 115455096979538) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3162451) (lf 1098992666072973332) (lf 3162451) (lf 3162451))) (node (node (lf 12282290311) (lf 963869286773473308) (lf 12282290311) (lf 12282290311)) (node (lf 135804116164807) (lf 127558314950664) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521933496) (lf 828753594659684360) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 3506553) (lf 8707746006181656166450) (lf 3506553) (lf 3506553)))) (node (node (node (lf 5033271307) (lf 1008908582051905594) (lf 9003056050843736145988) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 109963378065462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 860290894061338662) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 9002758782482003574796) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838921751) (lf 13825064976) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 9298276008120105762874) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314408036) (lf 107758515585092) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227955) (lf 1044932977064558612) (lf 3227955) (lf 3227955))) (node (node (lf 270351) (lf 927825091357048856) (lf 270351) (lf 270351)) (node (lf 8634058124478159274122) (lf 8265105228598277226574) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549861) (lf 129755190755416) (lf 16980549861) (lf 16980549861)) (node (lf 3359067) (lf 7305757421183091310630) (lf 3359067) (lf 3359067))) (node (node (lf 129205167022219) (lf 10469507100) (lf 129205167022219) (lf 129205167022219)) (node (lf 1794139) (lf 891817738975625228) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 1044932977064558600) (lf 16846315707) (lf 16846315707)) (node (lf 1335363) (lf 7231970454783723536440) (lf 1335363) (lf 1335363))))) (node (node (node (node (lf 1335429) (lf 10939990040) (lf 8707809059874974351416) (lf 1335429)) (node (lf 63225878437907) (lf 7896134290838605381660) (lf 63225878437907) (lf 63225878437907)) (node (lf 12839492374438441861148) (lf 105014500835348) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067245757) (lf 1062952873400696840) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537246853) (lf 1008919577168183374) (lf 129749620588632) (lf 10537246853)) (node (lf 1531963) (lf 13825900622) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 1044940128319766570) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8560172032700990390284) (lf 3326217) (lf 3326217))) (node (node (lf 84628054144109948558278664) (lf 85772107743256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1026930679425286276) (lf 123152819290176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856913489) (lf 1044943972181205062) (lf 62129856913489) (lf 62129856913489)) (node (lf 3522881) (lf 103360267517972) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 8043708241229526974488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 123709085573321) (lf 105012755791880) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577650871) (lf 747674506507681800) (lf 16577650871) (lf 16577650871)) (node (lf 3342691) (lf 8560136020396645777450) (lf 3342691) (lf 3342691)))) (node (node (node (lf 172037) (lf 1335342) (lf 909830484728037436) (lf 172037)) (node (lf 8929061901273685835922) (lf 109963645501486) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 106390194929471083827036192) (lf 122608834625556) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 974959) (lf 115454627168264) (lf 974959) (lf 974959))) (node (node (lf 10035389081661512728588) (lf 963853888912556048) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1548349) (lf 12214337590) (lf 1548349) (lf 1548349)) (node (lf 1621361844068098148) (lf 860290895269298232) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490073) (lf 1062926485121892364) (lf 3490073) (lf 3490073))) (node (node (lf 10537361555) (lf 819754098428919832) (lf 10537361555) (lf 10537361555)) (node (lf 127008023044231) (lf 1008923977697722454) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255332403) (lf 114362027802704) (lf 8255332403) (lf 8255332403)) (node (lf 3244363) (lf 1098987168514752532) (lf 3244363) (lf 3244363))) (node (node (lf 1368227) (lf 9298275989428408090648) (lf 1368227) (lf 1368227)) (node (lf 16309182611) (lf 111063492804616) (lf 16309182611) (lf 16309182611)) (node (lf 113643749955258445145505848) (lf 97859890479112) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3482023) (lf 9002839868166017318962) (lf 3482023) (lf 3482023)))) (node (node (node (lf 891803995751956615) (lf 12215148598) (lf 9003056046445689634876) (lf 891803995751956615)) (node (lf 30239992635415) (lf 917550) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876163) (lf 14966030356) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 909804095509004300) (lf 1958079) (lf 1958079))) (node (node (lf 10182728842672787832836) (lf 123157382692880) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 139100905971869) (lf 12482773050) (lf 139100905971869) (lf 139100905971869)) (node (lf 16846266603) (lf 105015977639996) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 882798990016725012) (lf 3326247) (lf 3326247))) (node (node (lf 51129237020685) (lf 8043600154838469885976) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175256455500754599946) (lf 138552827412566) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1675407239156768868) (lf 1044950575089516626) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3293523) (lf 134148203937812) (lf 3293523) (lf 3293523))) (node (node (lf 1908903) (lf 1135006072613863452) (lf 1908903) (lf 1908903)) (node (lf 999917328870719638) (lf 134148203995144) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615731) (lf 846770192460890120) (lf 8389615731) (lf 8389615731)) (node (lf 3375485) (lf 9002920932959310135346) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10403029131) (lf 548928) (lf 1044943972181147718) (lf 10403029131)) (node (lf 66524816023607) (lf 1135007173736103990) (lf 66524816023607) (lf 66524816023607)) (node (lf 893029) (lf 122606687289382) (lf 893029) (lf 893029)) (node (lf 141304157634784) (lf 9002812825677532119052) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 14429659287) (lf 917520) (lf 14429659287) (lf 14429659287)) (node (lf 581699) (lf 136352864600128) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 1044942878508122180) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178809) (lf 882806686598234132) (lf 3178809) (lf 3178809))) (node (node (lf 778267) (lf 83570400428056) (lf 778267) (lf 778267)) (node (lf 100949364644900102929432590) (lf 9298140911126400680014) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 127556167467100) (lf 2023543) (lf 2023543)) (node (lf 3178845) (lf 8707709970787567370278) (lf 3178845) (lf 3178845))) (node (node (lf 1941675) (lf 1116978477548437532) (lf 1941675) (lf 1941675)) (node (lf 104576584825608357357961242) (lf 936853735249412108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 882806686598234120) (lf 9298289549712696230074) (lf 9298289549712696230074)) (node (lf 12080930832) (lf 8707709980683172020280) (lf 12080930832) (lf 12080930832))))) (node (node (node (node (lf 1204363) (lf 1008895936929988632) (lf 1098979471933505592) (lf 1204363)) (node (lf 100617462112403) (lf 8265105201110486532124) (lf 100617462112403) (lf 100617462112403)) (node (lf 778331) (lf 97862910623764) (lf 778331) (lf 778331)) (node (lf 1153060609606975724) (lf 936856480001851400) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3154255887) (lf 117658683834454) (lf 1099008059235991640) (lf 3154255887)) (node (lf 67624059232283) (lf 1474672) (lf 67624059232283) (lf 67624059232283)) (node (lf 15638257831) (lf 1098971775352168490) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 909804096448970764) (lf 3293453) (lf 3293453))) (node (node (lf 10738671766) (lf 8264843990133075312664) (lf 10738671766) (lf 10738671766)) (node (lf 12027664488512300269574) (lf 1135043453861691456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13577380161132323242088) (lf 936859785985917002) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 891820483057057812) (lf 3227973) (lf 3227973))) (node (node (lf 4362346525) (lf 9298086838244058185752) (lf 4362346525) (lf 4362346525)) (node (lf 15034097864) (lf 105014500835336) (lf 15034097864) (lf 15034097864)) (node (lf 66528440393785) (lf 882782497342062600) (lf 66528440393785) (lf 66528440393785)) (node (lf 3260777) (lf 8560172049193664806954) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13154484357) (lf 102266661527610) (lf 8560226102284798001212) (lf 13154484357)) (node (lf 134702859493557) (lf 524334) (lf 134702859493557) (lf 134702859493557)) (node (lf 1153045214564843680) (lf 114354578513940) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105595) (lf 129749620555784) (lf 2105595) (lf 2105595))) (node (node (lf 1812111379) (lf 1134990677302771728) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311901) (lf 1135007169977516086) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904835899593) (lf 945860937456959544) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490079) (lf 828753594659684372) (lf 3490079) (lf 3490079))) (node (node (lf 12550627475) (lf 12080840728) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1117015866312949856) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662515) (lf 114355585384528) (lf 16443662515) (lf 16443662515)) (node (lf 3359055) (lf 1044946171204288532) (lf 3359055) (lf 3359055))) (node (node (lf 2392164) (lf 927827290380156956) (lf 2392164) (lf 2392164)) (node (lf 1720516) (lf 115455096930312) (lf 1720516) (lf 1720516)) (node (lf 136905775456441) (lf 108856348934152) (lf 136905775456441) (lf 136905775456441)) (node (lf 3195253) (lf 846774592386596914) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1188959098322862084) (lf 100066497790006) (lf 936856480807256132) (lf 1188959098322862084)) (node (lf 93696104730989123407757334) (lf 1008923970718318638) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892515) (lf 129755190755348) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 76971988123660) (lf 8658067569) (lf 8658067569))) (node (node (lf 1243008891927830532) (lf 1116992771199516688) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 532543) (lf 13423296570) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 1044957721713770556) (lf 16040943787) (lf 16040943787)) (node (lf 3326251) (lf 93464394285076) (lf 3326251) (lf 3326251))) (node (node (lf 85837127663781805736280076) (lf 837753097870065688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129207314800843) (lf 138553095848026) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549875) (lf 1098993765584724050) (lf 16980549875) (lf 16980549875)) (node (lf 3473751) (lf 1062977062656868372) (lf 3473751) (lf 3473751))) (node (node (lf 1400875) (lf 9150404801462079504412) (lf 1400875) (lf 1400875)) (node (lf 66526963769431) (lf 860278797688422412) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332443) (lf 93464394285064) (lf 8255332443) (lf 8255332443)) (node (lf 3359103) (lf 97862709608498) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11476885643) (lf 10939662400) (lf 8707908148962381332554) (lf 11476885643)) (node (lf 1405189058262908952) (lf 102266661896250) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 15906709733) (lf 1062954526560845862) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 828739303156154380) (lf 3219847) (lf 3219847))) (node (node (lf 14429642887) (lf 1117005965339246608) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 14630469696) (lf 1630403) (lf 1630403)) (node (lf 138554371817700) (lf 1062957271447494724) (lf 138554371817700) (lf 138554371817700)) (node (lf 3391803) (lf 945857082320945172) (lf 3391803) (lf 3391803))) (node (node (lf 1319063) (lf 963880281621315608) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297862) (lf 8265123247394833252438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896983) (lf 129757338239068) (lf 7986896983) (lf 7986896983)) (node (lf 3342685) (lf 8707745999584586399782) (lf 3342685) (lf 3342685))) (node (node (lf 1941645) (lf 981894680399265820) (lf 1941645) (lf 1941645)) (node (lf 1126021967331868874) (lf 76971720040460) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019261) (lf 101160975794184) (lf 68727732019261) (lf 68727732019261)) (node (lf 13423108112) (lf 882806687940509752) (lf 13423108112) (lf 13423108112)))))))
set_option maxRecDepth 524288 in
private def p27814 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a41ee43db88520f6a1ecc42907b109a6174826884db0ba41364237837608da118c1bb046108d60dd823483e306e40f8434185fe0d0219ec2ff06790ce617f833886770bfc19d436b86020daa1b6c30106d90f5621483d487af10a41eb4407884e101a201c427080510062138400880b109c202443b884a10ea21cc425087145fe17f917ea1d310a4874416b837605aa87dc2e921f5462e01e90caa31312042ba51878f0a1ad63e686b4a30b00e4187518388ba15d23dec7bd0aa51d863c587608de71f3437947c38d4e1f0a8c0c055069945fe02a84a9068145f60dd85eb0bca08da8bdc41d0cde10ca857c143215d45e607b9166a2ef17ac1574437883a10da8bac2e901ea09a28b9c7850f971f343e551719c2a36b40aa8dc8a2df45bc8b8815902b636528b8cdc702aa36aa8b7cdbb1b3a055c709516d8c82192430f516b86060bf41e15169827202540b051678852164c19683da887b10940d9867308790ac617382b0a2cb06cc21e5163899e01b422781e50f2e1b7e38586de894f45840d7818702c9128e25384a30cb145860d7811c95cf2c1450982b915cd436e2488049096a01843d0c7a10d2b1e0434a46e1a1b61b828afc09f041d0ace17382b2a2bb0b9c2f582b2a2b701b40f34b3f87c60f8459f4a8d951a04540888e4e951b39fc0878e5c861b11bc1864a759baa3b4c0888f92926f24dc5468a6d04f629d2546c27504f22a3249bc94b126e09dc49d51598c9218fc2e8515781ee0f62185c035061545560be8187023d454e03981e68e4714f41df46db8f021c8a369c0c3006e43ac359d0e501b51a9e3c086b28b030e440d5866b083a1424172809f052e1e0c3c387e10f6e1aec37087df0d4e1ed48a8820f016e02e4291852503be124c023806d0052133c23581e70dba1b6c3c087c70d121e4c369800f089e0734075858102f618f409485d50565454628482e5013e08328a7c66305dd453620e866b072210d28a5c2f5061711d41855149805a07128a3c06d22454476239911ca28b11dc267806d222e07948a1c6d90d85450689286710cb1171e08a81111ded16fe2df85c70cb144fe08880da8ddb1f4c376507188f611dc838412788ce156427f4123824605fc093513d819e0ee212ec2e304b944ee2e9871c8f530b7c3d45139805e0c2a89bc07906d144d609e813906d144ce1c8838b11dd44c6386912f8fc21b82896c0f7024944ae335841d0a0e0ddc894c52521b61cfa892c5e70bca119a88dc07906d54436270836b06ce00842f68466a20317a431250ff80f20db287cc5ed0766100a87bc2d90c4d43d620e81ad0f5210d4449c7150f131e2c3c447a9835a0bca3cdc42508791c9e2b2862282d71514067823282d305a40be816a8d23113c88d84f6838711c40e1468b892e013c1914683838219fe02f867b8d8a174e3ea869088af11a422b901b09063ffc01d81c50d961a2c39184572036120c87c44579bfe00b422b900b08d24434243901d03821b1c34187a921c24434243901d21fe43d480f45cf8ba619042e74457a1ee115c229867b05ea0bdc7ff9003090e40741b58379201e146c449467ba1ee37fc234845708a644947ff8487203a0dac0e086c30cf61c9c33f9101201d19fe28d84690d8a1b1c33f86830f361ea4259844709e5449e88486c6a24b43fc18283c4a1ef37fc23480791cfe00a487b8fff05ea0c346ff80791cfe00a42349104a1ef37fc03c8e7f0052020c7c990ff203e11a4243901d099e070436386830f5243da891c02901660232890d0d70e35443687f84ad221a122a88fc1ff1cfd443623484871ffe0c1c391868b0d9644340e0430785ea0c1a88ec60709ed446e3d287d30f1d44663028554a22f00cc0e25115899a13ca889c30f0e461a2c365911180760712187c2f5061d443e26784f2a21b121c01d8ffea2170c2c27b871f22131f1c3d451078c0e155287fc4891ffe00ec23490ff03814416391868b22071b2c0e0510186e20de4801849100920c8287fc6cb0d161c8c24490f99ffe00ec87c50fd8e360c3a87dc597020209b287cc2f508d20c3a399c7330fa61c6a87bc4f721eb181480c50f386e20e62878c157012143be39987d30d8543b606180dca1d711ec0e250e98b2e04041ec50e781ba439636486b18f621ac22ddc5bb0b821962871c03d062d437e35b878b0f9d13e62f48402887f109421f44f58602437a221c4f9088613d2870c4cd09ed437e272808306d518a62f982ae8c4f189c31f86288daf14bc10c438388560e0a346c68d0dad437636a872f8f021cba86dc7e10f6543663e98732a1af19ec39346d98fa61b62867c60509ed1cd639487348eab133c86746878d0e1d5286ac4910641434e33f879a8a9b12d4224854ca197120c86550d18a5e086a394c67f0e51433e3d284f6a19b1ccc3e987a48da31f5436850cb85fa0d2418b473b8d161cea864c6650b651b3e3e986ce8def1b3c3e986f68ddf1bbc863c7c70db5431624984b4a1871e1c860c7b70d4d42fe07d80ff004942f607e80f9004903ce07980f1004942ee2f4813d080542e604f80b885e30b7c17850b782fe061c0b350b593222d8c1f08b54a16706040c48166845706dc22e822b03a542c62d68115132142be323863f03d20aca856cb27072223aa855c28b01ea048a184c2f5061142a6016803700663652853c1ad05dd) (q (ReplayFast.packedGroup 6 0x5640ad8e5ca30f069c8c34b398812249208dc1a7023525fe9308b3907ca25fa930c3df07c2260a92fc57b0b6549761f290b4a4b70eb41ea52399326103c48b521f81ce03a45624b7d82760aca5bdc9b7081226aa484d21f1c7523fe47f8b8d12120e345be48ff91fe0e441c78b7a91ff241c1c588fe81df03bc91c5259854e49541785257854e495637f870ea4230b4490851b1835a46c2929c389238a494647c8b6307222d9a927c1a922a219b4897870d05e5484e3c99212a49b430c05b46f581de16140bd86f504b91af635e80b6a4970eb41ec5139883a0f840749139086d49262428574a48f011c0e646138bb6184a917d22f02b949161ba92438e821e1a920c10107b548fe07b83daa47b0eb43248402a47704ec0b252398b0a097291bc6bb0e89467e8cf80b8a46b18fc3219233880a48c60c48382a45f1ae4381522d8dfe1b8a915c189080948a686987908d7f0ddc1ba84910d7e0d6a913c3ad21d1489609882a4a4471a84392522183ce011c00786dca43f02cc756521d836210ea90dc5f303d60aca0afc2f102be486635c8714a42f028405b52158ce610e28f1d1e3061d471633991c4a3db04b48f64139826e04e401251ed857a47b235ed0c10d79484e3d98522a42304ec8ae520f826e0592906c6410c921892905c6a10f5d48260f88202a40f163c32c52058a160dd22a0c5410cb1480e285820ca40312d439dd0d30d891afe39d86bea3ff00d404851fd8be60aca8fdc67923f31b0c0e251f78ce61e6a886c09f0a1244328e3c2bf238d47d604f80b6a3e7103c3308434a3e317ac8f7c6730c49476615f91d8a3db177415351eb8c2647a63e0870e8d37024425a90d30d3546be0d691aea34f469c29151e7875a455a8c3c437230e046a8f2c38908711e9e86987a6a39b19b48e651e38d9a1c928f0d0c3086d477e85e826ea3bb029c1bb510ba21602da8edc6c3037d47660cf840f23af0e448d751d581ea09b28d6c5072359474e04f91d185e246cc05b51cf8a1247368db91a90a45472e0c0818f023d4726074811aa38f198c17851c5836210fa8e1c50706e94706254833e87f304bc20685db07f146fe23b91bda31e46ee89384f6a37306bc0b1462f828e17d42024527864e0e1432883da8a43149c3178520a36f067c8dac66d05e146ce3548714a36319bc17851af8cde0bc44498434a35b02841ba51ab8f6a14928d4c7170f75469e8d08436a34b1adc38a51a3886a46863c487b8a33f1cfc351519d8172466e8858524a3331a1c39047bd8e9e1ef28cbc5db07ed465606e915f801a02428a7d14d227f430c05c51398d121e0a895c00f0d7d44660bd8796a21b02dc291910b8d561eea883c1af023d43f619383daa1eb028405c50d5819e151411a50b98c2211cc309458185ce1602853c47921f9049e24281268fd70bd4885454d88da1532341c02d0d051fa6015913e8fcf11cc88c47e588f6441a3f0c473219d1f6e16f90f48fb30e2c895430d805e0c323eac2e522bd1f4e16f914e8f9b0bd489c47c785ee43523dbc03721d51e2e180910c8e4f19c439342f385be0bca106c2e504190d7617c835c8f0306a485c4435883a10d218ec2f706390c8e17b832284bf0b8c12f420f85ca083a1acc2f906b1082e172820a8eeb0b7c85342ef85be0bba176c2df05d90bae16f82ea8e3300e418443a985f60ea218fc2f7063d0c8617b8320864b0bdc19243a585f60e921d3c2fb074d0fe620f83f886eb108c1ba46bb8e321aea38bc7190e2d1bae38c86ea8d571c64355417b8f1605ea35cc78b0d711d0e3c587428e171e2c3ba46a98f161aa235bc78b0d6d1b3638586cc8d431c2c35046978e161a5a007c781001d1df63c0877c8ed71e043b5474b8f021d2a34fc7810d3d1d5e3c087568f6b1edc3da47418f6e1d02373c7b70dcd1d763e6875c8f831f6c3ec47718fb61dc237fc7db0dfd1e4e3f087928d131f84344476f8fc21dba3adc7e10eb51cfe3f0873e8dfb1f8437e46f18fc21bc23d8c7b10f811dee3d8877a8ed31ec43b447098f621c2237dc7b10df51de63e387788e6f1f1c39b47078f8e1c1a34ec7c70d391d963ea87648df31f5437c478f8fa61e3a33cc7d30cf11d3e3e9874e8c7b1f9c31e47e38fd618f23efc7e30c791e5e3f4863c8f2b1f9431e47938fbe18f2227c793089d1e463c8844e8f1f1e3c22746c18f2e113a35fc795089d05ee35f817a8d7b1af40bd46bb8d8205ea344c6bb02f5003e344800e8d0b1a1400746818d02003a33ec67d001d19e633c800ea32711cc0e242a585c20a92153c2e1054d0fde20f83f6879710841e543cd88420f321bbc42306ed0d5e17c835686b70be41ad435585f20d521d5c2fb075510ce20e843288631074218517b835a45ea8bbc2e722ed13e621384f8a2cb10948b251578852455a8a6c1ab2299464633787a8a2a7134c8a95135860244d289bc301226d44f62a2913ca1ff0c0487f518f88ee445a8c6c1b10f35446e180911a8d170bdc34550e385fa438a87cc42721f118a61738628870f10ac1c3431785fa0c5a1ffc42707fd0dbe180836e86d30c041b4436786020d9a1c0c42b07010dfe215837e870b10ac1c2426b85d209aa137c2e904dd09c61748270856b0b9c15a42af85ce0aba156c2e70559074e0db81d2845f06ec1174233837608ca1dcc30307710cfe17f833e87bb) (ReplayFast.packedGroup 6 0x339289dc02f061e44ec02f48efa1ae1c6c187430d91de0c348edc47108fa33da882c45b09fd43963a0875e861b08bc477830ca1bf03a492f90df02311b8694986e10fa942d602480609ae700dc087927a9acf166c49b82951975355e23085749a6f040c95b4d2f806a0c3c91192bc9a37012408780609a2b006c0e94c9d85ce0ba468092bf19490c361868cf7179600ec64e81c09a1701b4046430d861a150c5d64ce1a1a612ca186d2d7061a150c6704c9d8d961b6c3e6430d89220124016830d03821b0c36586c521ae1a54869832300c212d41f18cec861b00b417b91050619326e36181c299230b9c5d3c4e5010607c2477c8ef062208bc96b88ef08d2120c244848705d211440e982e708a600640f88455003608dc68a8041174e359c68582e703e234bc64e8c9b005a346c64881c325421f9a697c02d1ae6124417b8d1b03861b0c86b878f0f8e134c267837106d634ba68dc52f195934565ea8bd117622f2c5d18ba5099e0bdc248852f0f1e476a661c52f17df48a425a4ba7a5ae2e9a5e0c4cf0f1d2e9e32386550b9206441ed864703062c8c59583df1a6d23be96e822f17de2f044778ba698cb42d45a8925d13112e9e0ea8bcb0c8e0ba432a85d1174e16b46534bef83ae08ba5e0c8ef17812b16269835891df08bc32382e90caa2b144778bef06924b746328c4d03aa1744661810f12da254c13b8990994f2644611cc23159131964778bef06924b7496b802d18ca4b3465381111aae044432386551a2a439429f85c91a36169c4c84d57a59a01241e480611aae174c36281c2994f311c1e48c3298cb00b496b88ef17de0d2465392db18ca316296dc049022201848fdc5d30d8a06f2653cd151866329c61cc02b25b52fbe96b82e705d2438c18b80110026005401381d308b6117424f81f1046e2fbc8fd8c38a5b7044468251fb8306064408f864712fa0f8469bc79b164d30e66b38d0b189a323c65682f7009211c403680c123f523be96b819105ce195c0ca864703060ba432a8385087e4b6c8718317023e00440098015004e074c22d845d093e07c41b5823717de30e40ea85d1216a342c4778d36a16b0f1c85a83df07c62632976c45b06d54bae69e815718814ba61f88a0c984709d413c8b0491df02cc1b988ee958b195411792d703220f6c1748ac515fa4b744c48c2304ea07546614c23a5ba195411792d703220f6c4c48111022a195411792d703220f6c611898925d22d541488a98a5d3195411792d703220f6c323818307ca1e6c5a852e7857e282a972c0c119521f0c3f44ca988da32a2971c32308920ea2970c6870e594806238920103854b7e01681c2a5bb06440c1811ea5b74b5c0eb834e98cb319408a81d518453196024849100c21a3c86b83230792311c1dd8c6508da169c86d48b18846029c0bd48af915e09dc45850e585ce0ba468581111a0a329c11b80bb21c9341606090e4995314bc9684c8b88f636325f7c2e703e2302c5f78b9725b601241b581c306e21b0c86b87c6987330e46828c8b176e32a417b806d0092030496c9288a5b7302c5ec8bef17ca2fcc5cb8be105ee0304024807303864b6600786caa5af0ba496ac4a900aa074a969c037021e439260bc4d921fd08be1178c16a43311dc0e2912721c1320600c809898ff48640ae4c79822a0182639c06f18df1b2c34f809098db11c42a14c6b89220c725efc07309a60d6a5cfc06f012108be63c822f19021edc1178c8118d631cc01b86cb0d921a9c3d88bde845f31cc01b822f173e4a2436586a701ba036c0ac810f18de08fc6364bdf8fce31fc5ef80dca5a3169c2a94a338f62153a495ca3304f224aa967c0dd258b1ac4364928897bf055c0ac8c6f04022f7a635c52f258a31aa639c0c3018231cc63592cd85ce0ba4965c0cf0a8a08da964c4d909fd4b1e0fd8248a58b0b9c17485290a5a08dc0678c72963744242784a6f837a29bc0464abd963609e455e52c38dd61f8a960c0db0f86154a95fc53f04612a0615c8a80a57b01b404851e3853231f6267915a94df1a74363422f94de076c1174c758076478c0e1422f98fa305c117803703861b2c35380db18ea04445cf49c79392271c15d89d6a577169c55052b982ae0372872c0db21ca070a95bc59b05294ad624892b380920c8a537c12114dd4a7e01b929e824306440c18120a56311f42a152af80760c22954c49d067d29be63682e9126e4aa42628a6ea55b044c06d52ab928e2514204894ca5530ba46368937254f191c32a85d094df0ba4537893d04ea2a0a952c6470caa1732951c55325431ec4364529f81b64a7635886c9038908be17382e9017603041178c6aa53711ec29792998aa64a5e3e292958d9a0712949c5090a45499e1f19266a5230b842ee8792a51f1bc4386528d8cda4a2e0d491d0a2271c5c3f145438076444a2a0c5430a814a2601b81bca50f122487152858f364a0e32083daa50306041c1527f895a0d32902c0a7240949f607b811ea48b06ac0509245086d49ee03092798cf6071293bc02f00c244ec1845275828e17d420152738ce215942e652718cea1732937c675231946ce8d982f2a4db04b42ee82a4a4d70b3c8ae52698cea1e6a90bc1ab071a485a933c0e90af60f2a932c2110a8e091a28ec51d0f6a18f2931d0bd004a087c1364b3f84f2039c2be825e9303260459f8b36a4c3))) (q (q (ReplayFast.packedGroup 6 0x2dee9b18652935b0dcc4a241cb8926011c0e549ab88de0c3a36fc1ad0cde0bcc449917a8ca7021c0c2818d0dbe315c0b18652934f10a421584930922306c8bf8c368ca731a40c98645084a194c62885c90b4e269c4d4ca1308162d8a4d3c42716b9268e91b8374934310a42158c7722fe343a4cfcc7b22fe344a4b9d1a10a451b7e0438193030a063462b8c3d02c601bc36f8c6312e60eec618846f006a0c3c39286a10122056c0fe8c2892e7315c0438185031a058c2138c4b07e207f4614815b14191b7e037819308d6133436f8c4b077630c401a830f0e361c9438f90d90d42325a36fc4cd03260fc4979873d0e72436436f86870f4a4c6c6108973183a11ac870860b03e630a24b9c19308d631f487082970bf2182c614823d05b5257614c915292af056c048494b884e10ac89b41939ad6064c62e8111179d2516027849706411a16343868492832a744e6840b1535064e9ba8192927310a4213842b06d20d9c00f846107712486213842b1233020c272836e8f871c943d4c6cd231d0b2e29f823483270b2c4c98d7b059624640c987c3047e1ea248ccd7b084a109c165891b030a063466f81670c1607fc6c5460fa3d2183a3e1cc5d1b2235ec21284270596246c0a58193030a06340b287c3047232c4060803708f622fe94e80d48f8735ec16587a9884a109c955459f8852109c89e42cb859635ec2128427122e2634205898a85a311dc2a142cb85b20b2c32686450f52188a165c1930c9a191416582d10a3b15c431142d18bf208e430e8cb11b223174060852f08f600dc06d87c30aa90b2e32686450c4a08fc30f41939af619343228653084e064c2e588bf0c460b4416b8939059626ac2058922859735ec6648645032622fc326861f05a2188c16b8939059636445ca84270cce167c4c584e9083610ac20589191222178c28e8920927310944c6491d84da09bc11081d108cd0b460c9864d0c8a22fc311861f0ca6172c6c88cc91af62e54212894b0b3e251c33384e90836109c21589451282102c48682d1127225242f1851d8a0e0e2c28e48bf9af6109432286530326172c6c88cc912ae22fc48e89b0917f1094213891b030a0634215840916f6267c333816302ca021c15b88bf12f60e340d580a123a1255e21386450ca6064c2e58d91199226ac48ec5ab1ad5064e6bd8425084e1ea40c985711237247448d89a9081e26b248dc40b081a26ca0c9c7a9199235ec0c2818d02ca064c329842705ae08f4136891b12ae25cc13b856d1355246e2128427123625d44ac82770ada26c248dc40912f6257413b856d16f51ea66bd87a9084a109c4a38945081225342b2894b07be35aa3d4c4250852109c3d489a1134635ec20584091236269c9bf857112854dfe32686450852188c16b8942a6fb1094215839aa407029c90147a98f52064c0c28124a6f706849bcd36d08691c761f487650e3944ae061852d22554dde34e86928f531ea49bac193030a047a9b9c66d0a0e06a41c79371a6ce0bca9b7c66b072245349b6d1a10a494dae04693698d3a1a0245bc66d05d91ea62148425134610ac4ca827312e224bc45b89a50cde1ea4285838f26cf46ac3895365a3d21842554c3e3155144f6181913ca6c7109c215936189b20d9a9afc67323194d762fa81470565257e15f82bd12bd470629b85dd04352ce602a91c0923b247459c891ea6b70a2c137535987420f02968c46d25a11d5e353875701b60f8c1d45357809e072a1d5c44b075516fe27f845b09ae13542df9302a6ab11dc0e051038d3e440a9a9c49d0679439e873918ea6a34b841d2534f8b4e0f9a9a6c15521d94d2e0aa9349a1ce07129a3c4d906d54d16272836ca68702cc0495341a1e60d6299fc06f0119031e17d80c700d619e299ec4cd2677146c27953398c0a10421acc06f06b14cde248933580920c821acc4cd06b14cce1d592e10f8d4cc62499246a65f124425a532d84c208ca8a1c4cf0382450c8ad532b88a611441bc833d265300641b54707838a0b0c38386c6a64f00cc0168d9ea64b032410d931d03894c8e36481bc8da31b44362532188fa444297ed2b125f94c7e98a85b2a5fb357497e81fb17d54bf66169289199a329461680c1006e4bf298ec6ed0d85057e0cf815ea637032429c83aaa63304440305317801a086a98ac7170fa14c4e33485b30fa21c5c17953118cd20bca559c9dd156e0ae4559530f8cf21ab2986d10922394c2e1a384c6a5ff1b3c0e54d5d84224bfc23e847b193a340411e8ccd185a00dc6ae928925fb1b2c35392fd01b94bfe2a192fea6130b4c124530788ba11542634d5d81763572982c42107514c0e23f84c6a6030b9c174853f047608c297fcbeb185a4bfc0fd8ccca5ff00dc9668ceb038a1b2c35390ed25fb0564678492984ee09ec49452fb802a007c04c47e58a5a1f9297cc72525ef1b340e14c97a212325a97ac4cf0fc14bce03783f106b54bc60df9127a24e13ca977c7a30d9a06fa96dc4f3252b4a543d752d7892234ae28d84b2992f0d6c048840d21c132462d684b497e7133c2668c97192234aa5f0cbe119222fca95fc49109651b7636e869f257919ee33d9288a56f00dc0168b9aa433181490c525d8c164862186c299190d08be11781d7061948a655a827915ed488e23081f09abb030c17382e9259a08dc29f8d5c99cb01b40378c871922) (ReplayFast.packedGroup 6 0xaf447053f782fe1e6a9fac62d12fd4f0e9e18b0691830aec15f88c0a7e706940cd88c2a7e3135427f53ef858e0aca9cec1ad086d4e1627e8466915b2a84467827b1159239e163939c91bf1e4c2fd85ae91b74e1421f48bd87222c0a457c8bd115e09ec13c88da917b239c45e827511bd29861f08a60a7db0f941f18a5ea7d70cac02b4c81802232023f5c4cf0fd538ce0bf826e95b738cc56d900e921f244c13b890ea7d307a404253e787ca22129f2c66905dd2e1e2058afe93cb0aec4f24aeb85722baa4f1c2bb13c52a9e5538b8727ca26ba5c3c3e507c62e1a9f2c3df13494f8e2508340a7c314fc1194b178cce19a458b5399805200ac72e497792b609dc4bb4abda7322af233fc02d0cfe06f29efc05f1f0301240238f80959f15ec2be8acea7bb06b40d081a71225498e07e9262a77b44f41e053ad88424ef258ec4df03e12b6e0878f4693eb49044bf4981963a27d415e8ada92ff25fc4c0462da75a18b29edc4931f0127ce4ba819b13e54f6613d893ca7af2c0c580838b15f54f5623f8498a7a713741b553d180ee01d40cb53cf82024eac13850998b5242629e6c0e104e14f2e097817aa793102454d53c782fe09b29e2c7610e294f0e2068afea14f0b2411290a6a7831d0c38a53bf851e048a22ec45d08c214429dec57b25214eee148856d24e14ee61ea83bb06994ede19383d4a76b087415853b3836e06ec1355173a2e616d2917d26d057a04b491744998932131a66fc02d0cfe4b7a287c50f19bd4ec611282b0a75f119c9d6c30305fe0f528e0d1c10aa94eae0dd83030a8a119a8abc4c50ba118b685f83da8b730ebc8ab45b58b7218b42da53a9875e0f529d3c3af21d14e960568196a747030c6185369a6d202429d0c10104e14e7e32186510b914e7611b8244a73705f4201539984f609d45694775881e0afc3ba5397850a09229cac18704e148de07392368cfb174c33e53938af60f329c8c66b086d10c63358430a71f1bcc12f538d8922480257bc3e515ed4e2e2fd87928a5714ac3c75389805a4b7c024867ea70f040413752ffa5fe1b0a58dcb1b0d8d4d5e24b9356a70b05fc1ed47d3833e0afc3e947718ee21c3a881c0332206342a047c0332206023a9c1d0ef06b50aa61548244955f03043f44aa7971a26d41f08b8891b32a9c46c838d155d4e064be8af104f62caa59fc669034a2cfa9bfc0e901ce2b3a9bac3ad07794d8e2be80e722314a3e33381a707ca10da8e4c6d50e5e1a2a8bdc3e323912cfe59f928f05dd44ee1cb843e8bbf177c1ad4775a2f6224c3ba4093808e44ea047c0930006023a9add173086d429e09d82b08de31bc4853534d8a5e030410d534b81821b5a853c7c90b650bd617a90a680bb00b402e52f188ee4bc2992c5392649439e01990e6a1bf0f8c86f46f588421bd289cc1a722711fae23a87eaa69301b44ab4d2b88d634aa9a1c0292685341601b8d04a48b0e3492246e18a121b828e7c66d239d474e0d491d29b1712646c54cc9835633228c2c46f23094cf6018934ca67700d418752d788d64b5a993c47521c147d6235933c91630b9445851d7835247d26bdc1ab23ad03f607e8d7aa5ef03d49ad52d380764c9a936c2bd24d9471e0cf91c6a3e706848f9430b85ea0c2a3bac66f0ee942ee21390baa55b11bc3e652ab80da079626781e4a53b11e418752418b2e490293cc49909361962921c48321c548de2be825ca3d310d49218376a3a30eb48d0c13d080536460c3817f02c50dbe26e836e9b17135423f84669af7073c1374d73818230c202ed27900b920762a082348233069408c481b903620742334d6b833e06a40d288aa98ef0f7c63b4d3b91420f844534d1b94c6027c4834d0f8572273a66fc50d08cd332604f8391249a45323edc66f0fb532c6050838f0a0e0dda64dc6430c96187a64bc6710b9131ee2b685ce936309dc13a89b098ef199c92f4c758f1a1c5c8c84c6d86e62d22634c429084e102c5a74c638852282a628c4091325312e9be8d3a988b08ec1194c3d8a7a0ee261bc53f0ae930c601b93488eb7497c3ad87c887570fc41d592f2985300041874c218056346a60ec47125a600246b94bdd805a4bdc3d14bb5806e4d2a5d0c0370389268606192ac889f124424989a10922124c2568ba1176a113a5d0c49309222e8422084ad005a071436586a70d2a0184004844f179f00dc06d4bb582222e86214842b176a45fc5d04aa9805a2aa25cac6970e612aa6023927a9287250c554894692870f7c1f28942934f098411844ef890e438a227c65317ba113c0ff8c62889f194c5ee844f129630f2227cc1d032611c4227937d1889113e5ca89a718d22f3c17c844f2212146c277860518ad30760c98471183a122463a8c30972b13342678b95187930760c98c1d18960eec6368c30983b194c5ee819318da30c401e8c57129630f41f884250852109c18b8b4f16b2314421783c9188a0d0c61b4bcf8852109c296852f189644f46104bc188d62f025bdc02921b5154e29685528ca72dec6318bcf0ca62dec0c98c1d1242021c614820298bb011c3414c2998960bec4d384cf08e231743c78c290a72308262ec033193530a617d89a7099e11c4213842b0db21e3c63e85290a5a0a5c634823d046a007c1b44c1b806611c460d4c1d9272194a3e1c7c3061d306e94a933a979f194c5cac9211839)) (q (ReplayFast.packedGroup 6 0x32628a4c03d0131336628d94a725be1b1c362910921a612cc22381fb28e2336264ccbc3181a1a5c2d387490e96146c241842308420e245948b5316922d9c9cf94648e97121c2348d7129561db4366914917a50e5620f841d08250e4e1ca84871822107c210831107261d3ca518bfd0e8f2c8c1d68b248727146c211841d0e8e0e4a1cac4871932108c20e91930d961d2c1ca80b317a5464e23491169933108c20e851b29120e4a606c749090e120c34b8c99181a464c6bc831118b652b60ab89f8a32736246bc814b0066107c20e8605082e1dfc366919299bb43643d290e099331d2424184871b1211a434b8cdd029635e420f841d0c0a105c3bd87ab03ea13dc2678c9899bb1d2401e8483090e362434b8423083e026403380791a5a13341ae90d90f4a44740fd8cdca957108420e934e8e934ac434b8cf3295233e4a558bed08fe33fc211841d295a1d241ca54ad81662ebaa55d2b10d2e33cca548cf908fe33fc302846903ea322426784f70f5a1df499c54a9a5621a5c679841f08421074a538cff19de169c1f387670ef2104430481fd199d529e211841d0a360e4c3a4c749294b1dec99c42f598d6435c17a54958846107ca4a5199861e4664a51c52d083e10841d25339883e107499c54a18d9a1edaa4fc3e900921d8ca4ed0d7063d523e34394929997108420e811107d2524c3a7876299074b84a4946978d2e2f5a3a6c7690e591a5e34b8ccb18ce1d346c7867b021e00ac030804703ae320a3a6cc670e9a1d243b4949c8d2f1a5ca4743558846107c2668354a93b108420e8d75293704441f4548f83b6363c5eb874d884610741c983950a36523a34bc69703aa320a34bc74d0d2e319c5eb802b008e01840888d7498d7108c2108c6aa93311c45d054978ed20fa2a4ac06f06ad524e20f842101860e9aa48d0d90eed523e6c980b3291b07fc60a548ba1ae4ad2a44c7a90e99521e024831ea90b435c38d87cca907011c03054818db201c40f381310cf151fe29c8218a8fb16b425b547b899a0d6aa3cc02900bd51de39894758d9a4b7a8b2c67522c951ce3358434a8e3181c23984f0954b0e441c78aa4a8df0ba42c68658a68b020c9a25281a50210eaa36c1b308754cce16b8626a5d3055c97452998a8208c22dbc47b2531145e243831687e7066c0ce88b2823719bc0d682f30e221f2c2bd85b70e2a1e2421b80e9023609ec2bd866f035a107416f838b0a2e1b7c17987110e1a1ad43ae879302324e4c933853507e6030c0249332823709ec08d546b8b12161c233538589f64e12a34c507071e148a8d2c1a9234946760d480a10cda141c1c7919ca8cf15ec1f185b6a8cb162c8d9c32721fa063c1c251a5a36602e208dc11b234a46429c9c0e907c64e4aa31c327069d51868d29414a8bf12e4a2f545b8cd6516aa2fc4bf22495176338861ea8b706ac1c88436a0e309ec8c84065a0e213c2031c0650002018aa2cc2c916f9515e33a8397087151562528658a8a749e42635451a2aa058aa27c1a9285930f61e28c3d077d51360d482f0a587108c172850b2586083aa25c7cb0d4951268d980b6917f00dc45f5447893a131a9fcc38f25190976388870d0de61bf49fc825ca88b15c4313544383aa09c29bdc56724b30b5431346e38aca325a0b7c66d0a121b8c106816f02ea4962371c6e3225e1bfc38682a702da46d2902d203240a037e3a186e881b3037c00280d8a5b3011c96c81bc961f19ac9bd4ad9890e13fa4f8c9f115b20af45874a238576288aa19c1e9286541c62749070a7e7068c9f94b178cca2c5a91bc279246d4ea62c793a8a3bb142c8ee50a78bde429a2dcc58f0b714e1e2cb93869347108c4d1475781861d5a2dfc47f0b7d51062b8824895a32b449c84d3b96ce2d841f2898e935326a45ae481b903634ec411481b9036207c1f1889c90370f941ef881aa87f2c0c57282b9142150f626e8366a79f4f3c874414980fe0aac0668148a8774ac48145439864e4902950c1bf2542155aa1bc187080550d63bc871ea867050c9f754318cca437a4b9c19f285510c633589730861147e28f9414a85f25b41f08afca827504c58c51a38cd6468c291542ba856505228fd1a90a3d50b68da942ba3525032562c073158909861248261048d50a623890a4a84f11c423b847d20d950962499200a84714bc2aa54218a5a15529bcc66b26f1507e01181bb22ee0522a0ec27712a9506e792810f1ffd4f7602480471cd129be0368a6ea5f300dc6de507188ea41c24f9ce1720aa40bc01792f92559247e48f89f2a6cf09ec4c64ad18cd64db255cc66d26ce46da4efc2791571243e48789de93e74f744f948e18cd22384179490f84f6243a4d8c1ad034a207a4acc9b115a209ec4ac5419834a067c48a541788e2440aa0ac66d05e5504e58983e312e950461ed897ea81f09dc13d8952a81b19b429151a78cd6469aa05c3e515e550260d6866f086e224c8d8451f8cda147aa03c1111de950162b385caa807159c2e654018cda147c9ffd1a92369247614293b312394ff650083e51229247e9ee81a5033e247a9fdc5db025e10341fb49df93be09d44914aef846e091a568c9b115a1289651282bb057e27aa512ca2505722bba473c8e7049144ee0d9913aa75f16e49d748e9918223a29fcc173054946e609e91b891c34c542da48c3809e0732460c8c11186) (ReplayFast.packedGroup 6 0x4b2c6ae823119d600cc61685290da6040c6b385b6929714cc88c430d861a333249cc03102aa0242490c477224e463a3d1c2bd15ad1a0624984b28ca706940d488b8889f133c27b439d80da19e20c9c653032611c41ce844f26fa350428d81ff1afd194e9588cf50d02194c6894681885210ac1a2837c8ca70e749588cf5129634a48c58d41085631b49588cf5073a462c6a0894b1a520dcc212842b22662d1a227c44f09661e8c36692df17910e761ce8bc88b3f0dcc1e48b2e873b302401986811b0a11ec584839d1a52070436586db0b3e0c3c67a459f80660704365869f0d86248464a842708560d9c49c83690992114c6aa8013228e0bec18b8d410f1e0d242278192873b1a046c2847b181201bc17c899f0066109421581c125621b0c3658cf50cf21a7c2cf8653011a02cc1ce8d408d031a044cfc4290856011c024899e96e70f2495a468198122dcc6948921192a01b49588cf50776355417d868096e7302417c806f256233d4340c6810b3e315a340c033084a10ac00786810d961a7496f808d016635040c9839d86920e725aac47b252e50822cfc0c30182167a584c52f0a5a167e657859f1aa9265e24392c88e7711c496f873b265d226697f81c09127516c44994148c7304f40d881648c6b027c35e45438b160f521eec5690ab6119a1c9c23d21f50df624e833886f710ec0be83bb07b90d862a1842306f6107c1c4837d16120d842a3863502e218c4a36921d0872265c50c86750ce62dd45b9839316ed150e1c4842108460dec1be8543075a2d0a2a1c43b02fa0f76201863f08710df61bd854306fa0f741a2841d084610845b7841f16e2183e1d683be8be30eb4a1b924a87bb0f741bd8423083e10745b88899112e10845b7854306fa0cb42f6832f075a17c41898403028305140a045f186fa0e241a84543884610741bd8b33083a0dec21183dd1132225c2108b6f083e2dc42a18313080d150e1c4834a88d350d4209441b8bea47421eec36108d2122424283dd19fe4abc39286cd222233fa1eec3610912120423483dd0a36150c67c43dd86f6108c20e8b7886fb0dec211841d16650dee1bd83dd07120ecc1be8cc687bb108420e837d16a10ef630c8b8486fb0dec339842106fa0ef45a98afd16ae0d842a3863502e218c4210838928da48744c48a0b072709ec15f83930c1e4f921dec37d06f619d42108b5486fb0df41de837a86fb0df45c0439386c2151c31c81710c62146c20d437d86f6107c1c483b316490dee8f292311ab20e241bd83ad0be10dee6ac91e506f606241be923d07250dee6ac91e507120dec32583dd07090dee6ac91e5083a0e241d68403030e0dec1c28327164d35668f28b10970b121427f4b11883a10845a8489d8bda119c1af84048d674a2401b80c10d6514ee29d853d23411f760a385f505611a5e3ee871705e112de2c590fc88370bcc1fdd3150b610e4e0ca818f08360e2432c839307bb0c9c663439387ba0fec1bf430186021214a51436187120d8421c839306c21a5c1dec3890c822c4492543b38c8619048d94393884610845a183b306c21a5c1c98421071245ac21c843b246a05f40c0835f21f20e14445846706522c8a1d9c3610712190c21c436187660d841de43b386c2331c1c4834b060647ac66386970726108420e8389064e0ca444e85ed0766143c233835f24650d868f58cc70d2e0e4c210841d07120bf425b8b85064e0cac44e83b507660c4c012850f06c202a41c14b8585fa108420e83ad113a0ed41d983130a1e48ac1c28361292112de210841d071247ac66384b71ab20d145c28b509ab335a45e68d591996316a8f5ccc70d2e0e4c2118421083a2dbc44b889923d64dd41d68313080e0cb42f683fea6eb47ac211841d1132225c2108b6f198e1a5c1c983ad0626101c197832d0bda100c0408141828200928f5c697083a108c210937516dd101e1d693a924b60f5c3248593030e42fc2338365080d331e20e8b26970b0f5c1ea818f0ca20e125c1c67523c92e06210841f169d2c460bf843a85df47ac1774697883e10841c4923129561a5c90a8b848d2f0e249188421083e52ac58884b70d2e18ec0b88b81243a287415f8b830c0a50025c1c4212956107c34b9231071210e433a8b83096e35946bc85ab198d52ae21194ab071248c4a598327296b107c5a254b38846107ca58843f0c82190c1ed818f070a2d12a58c17f07b652be3208438a957107c5925231883a107c5ac522b86fe0e04325922a8be30ffc200864b246117b62f685f108cd52a61d68b58998f076c66352e1a5c20c7a8ccc47923311d1e24c84c7093a0e121bdc65106f60f7225bc7470a3652a434b85a708da52ac3b4879f096d52a662786970e8e3594a53d33929421dfaa52c41f083a35f4209815718c152460558024a8eb19d421c474d98d61d34a55547189ae13641ff4747a95251c43a394748edb1b343b6474785fa0e4c1c48423083e108420e83c10e8e52444458b5116862d3c21c8329076648d4a51c4d908cd5246211841f064e52261d68b448e8f107c2108746a8eb12b420f842107120d3c3a383c0a8e335c45e9869728cb108420e85a707ce51d43b651938bd233663398622993300d4a4a8733061d303601990ea86bb108c20f807309a60d723a5c35529224ce23a4d4a51ac90e4e3a484690d2e30341c9874b19b2)))) (q (q (ReplayFast.packedGroup 6 0x1924311467d8cfa01828dec1a5282946ce13b919098eb31d49ce4cfd871633f28cfc2d9230f07fc0b4513f835644fa164c2c924754006958900096eb141c5ba415f857e057a8b5c38707351bbe29c86eea2b70a4c09151278cda149263fcc7f289905760cf812f02b944462ed86630c2143f692a926ca1cb063432c50cd8b1a09aa377c0c90532086c37791528e671ccc1ac4f2582760ab26c2c69921b24bca676d2b11e492a066768a809aff49bc2ba4d6f805a359e23b92da9453087413582690c9228a26b1c4750f993576324863f0b99356633894029aaf4ac47ff48c3892e230a6aac6490c41353604f8d41835602da694c087016d348e0d5924d0869344e0d5839123450c0e1f0918685fb0bf418183be9a0304bc3064cfd8a0e469a67bc0f707ad33d60c3817f02c933c616590d5019a13e2154c2a9049133b615f89c695032a044e34ceb82864fa226ac4d509ae1962672d3d127492bb61968597279d288e169816893d319c42e849819302288c4f482bf15d9288e15c8a2299af114c6ab4ccd819e43a2663ca73129209d45454cbb80f601f42734caf8ca2190c2e8436381520d8a2dcc64107b10bfe17f832d0b72119a656cb0107be2bf2652c299262e079a1b1c363070532761c6899a992b435487d4c8f8b160f62643c1a1081610d21bac57b07c603a41c7850701420dd487283ca98f3165c9d046dd8dba31f2636c4931921315e08a90b4989b011c63c4c2da6a24ad2604c4a903aa43ec0e94c01a92e1cb25cacb9521692fae1f7934497934cac1bc83170022004c976833c975b0d241cf4b9380920f2497083a696f30dc499b49eb8142067c16f8423282a4dcc38a93cb13d504960d980f5051604924f5c7130f6a1c543a186a90cda06a4a348507014211ac1ba80b7099a022427b90cd28f5279e15c91b693c309d4a1547238e4615d2026c9e119ae279c026803316f2323c0368c6f13d6463c6b74b7993c207cc66b49eb93c22de2026c9e119ae01340fe8d6e809b278466b804d13cf07ec600404d88ee013417389e119ae052c16d89e70bf246f24f3c2e7099e13346478ba71a4527860c1818b056e31340b289e102b2358a4f0c04d1399276632786470c450136626804d195a4b346a68d6313b2335c0ac80c3006e4b3a4ecc04d195a4b3416ec23d078101366b181830c8e1e6c0268cd705ba323c14c8211045e0b9c0c582e9189a091c120816502b2151c13989e113b2279c12c81ad0cde0a44179931f13d50b7616e803303ea300216ec2e7174e348c0fb82dd1add255e037895685bb013466b925d1ac501360fe8d6f03e6323c0fd8c01231e1b0c36c8b93045e0b74036914518fa081c0264b9188fe13fa5bcc1fd19ad019603291e2885310a49034b7788aa13fa5bac38f28592c2629680c3258129fe55e89b494d711f499d460d85c6039c35d454b8a9613b43064a29830e0ac20afc663025e10340af49a181424fe24cfc0a1233e32c24a5c2b9236e04b492b48cd8bde4ec2465c1ff02cd21e62c685d0907f1424335945b07224db241dc87910ea0092360caa104f624fa2e2c0c9263a51fa2dbc471037d153e26c836c8a6712ec260846689e3117c22c84c689a3118c22c84fe84fb116c22984c6821b087c13440c582720582026c033037a1b2c34f86c30db24aac15082a3040a013412c82570122133c23b8033037a1b1c88486cb0d3e46fc046819d221e05ec32f8796809b133c23b8033037a1b2c34f8091237a00cc0de86c30db24aac10284cf08ee1b1c88486ed0d9e1b34881910f033a197c06281cd001601344a586c0818b112424a82190f2e03140bd404b89a233340f981fb03fa321c5f58cfd231e1b1c884804b1a024bd4678404b89a233340f98c8703fa33f426781fb17d63394025918f0d861b640f386c722121b2437d86ed045e4514102820708ee00cc16a8b9105ba0ba411e823f194a30b465d82a1054603041268219089a14cc33c804d04fa054c08688be84fb05ec38a879704fa2afc8da84f084fb198c32e827c89a3134464381f703ea33f45f5918f19ca1b2c34f89391859134617382e909a20a6465292cb1aba33ac019854f1a024c0465d8c2d037a1b2c35389a119d9153e2688299194a357401982e905ce4b2c675854f21d5134617382e909a232949658d5d19d600cc0de854f985a1b2c353933c89a313440de802d1759134636184d10db2456c97e44d18d861bb4225821b018230b2025c22f17220b9c16e82e90b6e012c5148a6b14f220fc126825904ae072465d81db23b62eb44668a7f037e00b40d4809f282a1424927866d0d861c54386817b0f261344a40430d98fa019636c86c3231d012e2db806517d600cc025406583ea07ec186404b8b6e08bc5c882dd05d230b497e80c119ca0194680854f197609349448a2714da20ec36186790dda013402588cb14e608640d485090cda178429987930c7a1f8c38686e70d76513414d820c8a9f16dc616899f01aa17146828cf681ab06440c182e9023e0a52032c5b7185a030497e8b91045e0b9c16e854708f614bc3db86c30d961b2436386d90dda1a9c3d891090432093412c82571976267c06a814b02aa054c0a68ccd03e607f416d8c8719fa17e415184cf255601942a78207040a199488c499f845e0ba4081829503b6166ca128cf68b6f0b9c1748ca5193a) (q (ReplayFast.packedGroup 6 0x2134147882083c721d40dd81b700ba3d94109821502da0a8c41b81e103c6223c20e82e50cde46c412f870d013e02943c98583092a3ddc23b80710bf21fbc3484495836e07fc73380330fde4daa12fd1b12262083a02ec16d106e07840f1888f0342081424a887504be46c438a81bb106e07240d0841d05ca05ec07380eb04a23ec402e81ff1ce6076c0198fc11bca4b7c36187ef0cf101760dd8fc308ee06e410180870cde379402e8d6f07224a2a24ac837040a081c20e82e50542119498e41a1835a068441644658cde19ac43f4175911e05d412fc1bb037201c48bb8867025a20ba0bac25f02ea20da12fc25f09d221d441788371122473c1c8880084bf4b8420e81bb036e31e4038883705ca4834313827104d64bdc2a380e104e626c4344870d0f9246c443d8c77110105b60b6825f10fa20cc41b8807114a454489889e684bf05b441b81b904be1ff4416887f013e0674335915107221ba489786a90f6602dc232929284bf20dc0dc81ad04be1fd441a809f0a1245441c886e9225e1aa43d980b708ca503212fc837057204b48d8870d225e1bf41538633041a05d604f880082db06ec0dc807122ee20dc415886f10c606843fd809f10e214248a883910dd211643c486a9236245340ad80b6826b15c41214071912a05b443a8071035206943f9828f0fed01c60dd81b900e217542ee82af10cd01c643a866302da09cc17981db00e20a2c1478293107205d409a87f682eb20dc284884c826b21343868663106e0b9422c83610f264dc42be8585107a2282038c8750cc605b413982f30e1a076c41b8071026a097c0ba8509106e027c13982f30e2a0b9422c849506c20e3c146817b101e215442c80e101d212dc42d417582ea217a24ac837013e1c3438a82e5037606dc22c8361071e0e443c9817b0aee0384138886110aa216442e857b26a2216a12fc837037606dc40487f90a1231e440d92e1100a1fec9d6880a826b21d4331816d04e60bcc03887110e2a076c41b813502ee1fcc07388b110061fdc148880b0b661ffc1f183e5100a4d44403417785e61c3441b82e502e611641b093710f2505ce41b809f05e61c54172882101ce05ec458841d0842226c452889f26a2221a09ac83705ca18ec28488091042027c073817a80e31c44379887502da09cc41b81bb037205cc09482ad00e218dc28488710fe20aec098813502ea217c12f820725b2375a0bac285109901c60dd81b902520ab40bb81750e1a44bc43a866302da076c41b82e5041e08343c9849500e21fb42c2857b109e21441508de5248e1b44420485190a24b84439484f85764bf41428850908300b40de47ed8e1a44bc0ba8837041a06ec0dc8129055a2014435889f10821162038c70d225e05d441b820d00e2083c0dd81b902520ab442787ed0ff60aec09882a125b23792427c1bb036e31e4386912f02ea20dc10782e50cc605dc3c98495037204a4156883d10be21c42be8259057637947e08849805a480241ec70d225e05d441b820d037606e409482ad08b20e3c1c8883d108221949a8886890830aec1508de51f8202cc28d8e7303fe3f0a41ec1bb036e31e40dc8129055a221444b886f10ba0c9c15d82a10afa3eec6f2873b1f81116638987b50e2a1aa441b81b9281a11948eb416da6ca2104427816d26ca20dc0dd81b70372198c97e87f7109221340d4944d0842142438a870d225e11640948ca3055a09ac90b883c88b320dc3fb809f05ca06ec0db937d08b205ea427d365109d05b69b2884f03764d940db8c7926ea31c496d816d0cc64bf4178870d194744bc0dd81b902520ab441b82e50fee20e4426883d22a214242ee82a10f261f541298fb098e306ec0db884f25fa328c6388cb9049a20e296dd365109e4dd40dd81b718f24d9497e92db033e471c38a870d225e4df641b82e503761fdc41c884d013e14240bd820f04ae09447d852dba6ca4dd497e8663037606dc63c88370fee20e44268825289a142496d870d26e24a4441e5375a6ca21029b8c70d225e1c54172809f03521f549b6c25b02f5208e13a827710453fbe9588feea6cb06ec1205351872e518a96cc02d25b14bf697e92db057e209299ec28f04814b860dd81b725c133561b08cd4936326c443e81a710254cee0d78164903706ec0db81b9055e0ab4324939488cb13a4043820288b30384134428988ca06ec22c8463036e117c63c9175050e0a2440d5175837606dc63c846508b2118c22f9175219a206a14fc29f0f254cce2b285cea42f15dc948519b8cd6141c8cd9216a63f15c499952cf836e4b3a98ec2a304ae096488c51a58142469298bc50728554bfe0d494149aff119422c8d7ea5fb210442782bb10792dd60d48b74a5e70aeca2652ed881a4442970c28d21994b6e0dd81b9059a3c92967c293098a0772960c477089d4aae1f285b2a4cb06c40b14433833649b42078703245e1e2408984328b6715f437987cb246e49942d94c9785fa1594324945f192d4a5e2839254a4af198c9b282ec856b07cc15a4a8f857a2a3a744ce89207a055c78852558cda4dc2926c1a528c20462886c1ab0722443263ac66f18e948f60e384ad03b9481e2849206a46b19c4a0246f98df21b12919c64b0c4548c62628c7aa2af19d48ab5207838e083a8f5c58d04dd10ce33084328bb317642eb8790a3c715f413b85b2a3b7) (ReplayFast.packedGroup 6 0x20bc41d8867033a46dc2ee812d1296078438a870d0e2e1aa489786fd0faa49b4420842106c2222c3c092d918f2084c42b48418bba20dc17281bb036e4a440bd884126da1f8a42cc699257921562c585cc907b4b7c01686c30d9620f436248538bb6103492b4851872e4852427c66b0a49213604f881e8fa710343e9484b8cea0e0c421c181087d21062bb93cd10ad1eb60d5809f0cd6107428487450e7e1bac35587b322a2083c05c80b7252614940238029099e11ac27b87a50f5a1b6436786950d3e31f49988061257a04b43064755875a0f5a34dcbdf21b21d522d0c4ed0a1206ac04f866b083a0b9438a870d0f121aa4897945b086a02e405b9151041e17f4014806d09261e4c2d0869a907b1b3c34a90d3039a092c25a8d3700c120e607480e7101d20d604381628beb03cc08f43b5876a0efa0a3c1470bea0b1c9da482d8272058a415cc1706da138431248298f1a1c5c83840ab81560092412c2d52889208e09e933a9043025c04a87f68fa704bc8cb87710fa5207e1c881ab229d163e241803d068a0c5a06dc3d52482163c11940018002002406d445f88be127c24e80570049206e3cd817f2495204e05c80b7009200a4037806126ee0242408c2d902d1203e8e488c2901b00ac98c44a1894251521dbc3b70a7e034217ec2fd270914ce17e853287bb0bf41ee480b85fa22722f6c2fd0bd9101e17e840682830bf40a040c585fa031209cc2fd0271202617e946a900f0bf48ef480585fa2472401c2fd24c5143e17e850e8fff0bf46c547fd85fa4502093c2fd024d1fee17e91248ff30bf485e40f385fa03ca3fbc2fd217d009617e802488cf0bf423347f592862a82181c0e90cde0c0a3f9c2fd0b76138c1ee47f1806e4a6a3f6c1fb00b91f260c590e48f0b198c97946f5857e4bb2368c509224d1a4602a8c088cf317a430f4653835a224a2f1c66f2739160e0d686528a1b01e48a4410d81f204321b1c50d06c512561a18bc888cb0d84621445986c233a21f7c36117790a8e1b08d44853f0d8469f428986c22fe212ec3611a91093e1b08d3484130d846a541e386c2341a0bbc3611a7105d6171936282e700cc537413585c61bd208dc0ab27d501c613a8b3e80bb200443a88910352046c02e8071106e14248da845907120e448e2888e8237046c02e935f00e1046e43a811b106e212c3fb884d035a0e4409a850908b250541399175107209d48d9880d15424b3c421416d8cd6443209ac1ab106e142404f81b90722516c8d3878709d24304694820282370174038935f02e620dc0db81350a1205b44d881e302ee046c929880b0412229a08dc66d03c605b402e807126be06ec0dc91770236208ca0a87110de605d412792ab0fe505d60ba8836823705b402e807126be06ec0dc9177106e046c4378807103e217413d8289050a493c14c8fb4823706ec0db824f0fe61fe413d83e518f2046c402424f906e14240db8391041311648c8827303b905de0f1816d037606e4038917710fa218c3fe8813110211941c881a102ee214a0f1c0710376159c148824283430f9494782790b661e120bbc87d072220dc04f841d0a120b940dd81b718f20a24970887b28b6220489c857b053e1e0a0bac86f100e207c9278299246d04d602e807126be21fc4528071037604d40b688210cde09cc8c8871105220a1445492ab10bd05b60dd933c80bb05b402e8173104901760b687f502ea01c402e8837106a142441681a9049e46d20bac16d104a06ec0dc807122ee05b441587f5105a20d40ba88290cda20dc28481a9036e0774139828f249e0a7414d817682db05b4400417383b64d920b6c83710ea05b40ce809f00e201740dd81b922ee0b940db817318f208240d08871113e04b421081e30d121c3412e41e3837606dc63c889f01d210f441041a1837620dc0ce809f00e206e48bb82e50a1219b48da870d034244bc8a887d505461a2409681e310d90a8e41b8509037606dc63c824b05ca038413482710aee1e4c1f781bb0546076c7e08de526621b4496f43ef837606e4038917710d603a433c4209837606dc0b98c7905d220dc43a816d033a027c038805d0ce610940dc917705ca007401083ef083e04bca0f82090a1219b48da87150e1a05ec07082710aee1e4c2f1886b01d2204443281b322764e92104c837013e06ec0db820904bb5134175866904e643344544209837606dc63c889f083e20dc172871502f603840748269051620820b9c83710ea05b40ce809f00ba06ec0dc807122ee0b940db820902e6107c097858310e2217c45485e30cd209dc2be944d0e2a09740bd80e704ae12522c1c19d0b0519e621e88108b0720dc28491b500e2093e33991e508b105ce104887502da01740b9888d02da20dc284807100ba078e0f184e9049d05ce0ce80710ce606ec0dc917710e2217c45488a3025a19a413b857d0bd2513431187110a8e1f2c2d884ad0f3606cc0b9424fa39a0e2490a4209841213a441b887502da01c402e8673112214248f291cc841301c4313856500e1078e3399100834320dc284836108b105b60b682b910e905d603881bb050a04d202ec87500ba06ec0dc807122ee20bc15c886680bb05d442b805d02db06ec0dc807122ee219a02ec88f034210740b6883705ca06ec0db805d1eca0a840f18509041221fc8d8871502f6039c12784959ed2))) (q (q (ReplayFast.packedGroup 6 0x27ae1c789ea902b20549fa49e18a122782576caed2481152e332854aa01b06bca28425f8926097a804ca5b137a0af451c422d827e08b27e1d35d227932b66568b049f832c1c20789ee95772b5415e8af885df246c1774a8fa5623ff2403d3b3100d222616790d5077d205644493e7102925664ac8aba845b017411682b2936703340cb496584460ab2177c9b312ea25942ee866305dd08b60f5822d056129e65478a789d073a0c7094fb58fee0f62570c2b915c12bde57b896a9edf069c4b64f6595ae27bc15e8b06952b272c54182bf15293a0e828873b206534e669c897c885310a432c4e7d90121b8a739c8091946185432c408181020da2733c19f05e5362e194880a9b0b192c3124b1ba5623822176c66905d9128e58d81c4880308bc2514141828210021d5cf152092411474583ab206d22860c380850ff117de159813f11420aba0a2c145028617da6a5c2e90ff200940cb80cd04e1029e05392c29a0f50bc5804287843a0a1a07dc0fb1a0d30262338593181135262b2945c9a8b08f461b480180562002049c47d012534fe19780249a730f845914d378092011c7b746df953a1b7c5424d35954224fc1f28a9c9a532c9c59689f9081e2c9c8d78af0924b15ac4924d1580ae04e2561cac31306254413b896a958748a413a827b1585329e4b68b0527262bf2611c97528162c622cacca70b2a503c4b645958b2a308a625c113022a36d2546ca8d1895341e1d883d694c724c49f68a6299d3120430b887499cb194432185cc8bdf17bc2f98532999b333487d47fd99361ff265cc3d70b31328e40485c8992b19540c89411009931de77e900d1cfa40241d5901098e332548744c6f9d5e16a47594c699a2a08ca631c5910cb131463388870850f0a1c8ea40db82d6036a068c0d1004910a6214859308cd2afe55f8b1e98130cb425548dd91f222cc471807111b92aee55d8c0916312f265e48dcb022638fa546ca8d1b2a044c6d44c4b951a366a44ace7f0b4e3a0a2cac89504f22ada2c8c5950b22119a2f6c5ed188705042024c1789c21962604c27912e92ef65de8b87822a2e1a03dc07b01592fe65fc8c0920ae16ac8254c098b5216b48274a35946a09d449945cb9012172a5fccff91fea169c7f84bdf89561fea5e7cbc920392cfe59f864924692afe55f827912f52f2608a810f1ea92ef66dd81131c212e1e0878f1496cb37d4a038ff096bf377c0878ede8a83071c117854104ce13542334b5584f64f5a59fc5670ce2188258ac18903020592586c6490c7e172a584c223004908b611684668b3f3c0477f8f031df2167c77d4acd859608c407c894a95931fec30f4abd82720592556c3bb07ad29fe0ab8a6f93a61b2a201c1410805281e0f584e693db17b41ff462f8c5e4b2a4f1c1590c16275a4e9c0310d4e1a7c8ca49d19d46421483c803102ae01bc4d8cc6f037925de55e897714fd257e58682751599252e8f5826f0936131a4a1c60b0c12423a2cfc3730712167a3dec7bd0751247623b847b1ec5167e2cf842f112e2cca488c7f707ad22a6019933e914f14b495148a58ed20f9a436c3dd10d9228e266938291431504119489f8c16110a356c5ed08090eae061815700620eac35680dc913b4354317c62f2279226e0a1813f0049225ea58843a912b09d413d8ac891273ff40898f22905320a4947489186f245fa447c05300a2065a446c38b1171222e018815721d9221e23690c490070a14401488186d60da4270840290ff162c2e844a188ee06fa0c2c18509411fce0c287f290fb061494c487b830a339226ac18509a920760c2881c90eb0614a294873830a4f42438c18528dd21be0c292788b7f06142df4541830a1502251c18509451ff60c287fc8b7706142dd4659830a19620cbc185032d21b640485cc90d70034002808c832702fc0a680dc830b06140c943a3874615fc1e5486987ca2c52433c1db069d218636290d3257d217e1e4831e90b700b4a414409838e07721d5d0d90e9e0eaa109c213081e10244e8485784f242d2420d2c5179d20de24e8340856b0ad416d472787921a2a326c47b284519160168b548aab06fc36486c70f6244242aa844b2239147600f83b8885720dc5034427808e2032212c0450cf9097e01b9200831b142c12f418590b614743268185031a1c9c0b2842b10c21094213884107be26a2215c42710c2191421588571895191628e864d10b619143128185031a232a28ec51d10bd216e433851d10b5219e28e82d910bd21862128a9d0a3b147416a82d310c114760c2818d0a3a0594430451d8c9a191428e4865970e27ba360c6c11509218e628898a90c31094213840b88162d945ac840d141d102e2058a1508122832205c40b081e2d7a42fc425084e21762d08aa290b71094213894090af0e2c508840b16b510ae212842708562d145a3840b1411211634a880c905f0124417484198d2318a41dc56522d920de4f189ec8ad7257c48882bb12250e4e11f83928abb15ac2ae8466905f0f2408880c307d21d8c86b874f25c5134e2698d8512ad20060878b088fdf08dc119823926b9036e06d80fb07ad16869e48a9c8427274c2068aac803b007402e884505aa225200ec01d1001078638987b50cbe14241c891d925261684292401d906e027c02e82b70376008c00e8021036e005c42287ef11220b4c16385090cbe) (ReplayFast.packedGroup 6 0x11c441e44dd83b61372288d0712491137626e851111a207dc0fe85c906a2487454a842b078a08ec156442b88562b845268ad48b93137428888d1146e19d493785c90ada42cc52ec2e7138d17262888a3709ba23440fe81f7052219d42e4858d273e4394899926f0bee271a51bc1ff078a07f40fb88d10a22137446b823b02d213a45c2862904e628944c08665051e28da3ddd08f0cca297453584230a0e2a0c2918a3f13de238c4b68aff156e1eec04f819d1a0129ae57d82bf141129765838a5b132627845654a37871228dc2b54a4d852e0af42154a3794d6148c28489bf072e10ac52682bd146d26fe283850913e226fc15f8a5c94d71ee43dd87430e2e46f45358abb085529ae1cb834d13e223a418c8cb089bb076c2888a790cea29ac2de804b09b929e60ed88d103fa2ddc53592490476170ca1d92b11c123ee461c8f0a94d707f40ff85c303aa4ac481492d325623db496190308b874ac48164511809614441e285c32165271e5408a79138d292e9a4905e947b1b6c5354431949628f457a8af315ee10c2525c7db167a495c525451183fa07fc0b488d10a2242b469451db81520e1a4d7c333248110c62848430911b22344cc838f135d2b4e28487968a234b3c1cd88d103b614423bac91f15a61dd48ed8c750a1229528edc91f15a62a0c3ba451196ee44141a683270a220a142cc83c500964502288d249078902ae2888658815302a405548d183b607f402e84fb09fa39f48ed921524a60f14274857104e642b44685177a2ee49ac09f8c44a4a7076c8ed8350a15b42b459451db89f613f40fe805d078a15c42af861903b6476c21e829505d2318c925850f069a0e628edd1db12f548ce2878398a3b7494c1cf4fc38c8648ca5c4cfc321a92b4e5818a3f234e2c02567cb2915e227e48e78a4891ef23dc47191cf118d2a4e32091da950735aca154a2d959e2b4c2c28b888803100417e48d1945a2a4c46892ab15054b3e0ed8350a58b068ca184511880214423fbc0850fed4b0e2d39424a55706a492b52a380ba13f494cc7fb0c452f7e02e84fd0c46192c5ef527982aa3ad2931c6650dc10ab615782ad0c7e05f43cd4af9a78a4e4a570cae115f1241646089048853190421452578a1250aa929c35124a60d32214c6490ca210a2929c329073503c611980f1023d18d61728634a1bb4374461524b8abe18540c282fca16716f426e504f8c92194432a84289a532ba46944d67843a0a1c32482ae9a2b17cc82744e189c2446a219caa3127e2a744e6843314f52b062d585ad1d7516be333935b0cce16ba55fc7fb0c4128ce5608af104ee2caa025d2b100950cee19c833b08b64ca24d9c16721663452056c01b015a26ca450c18f007e22823d5ca330f5527de2678d6693b72a0c9ec8aa08cc3198455f490f921e276c489827913ed491e0c788a0a46b2c049b38b62a4532a84544827b128d488e5828b0107ca25b2584d43316120aba56ed433055e088c1598025030e062402b497b8abe15bc2334807812e0254403407192fa2b045788071165525a646088fa924b07ac9f7456b8ad624944bd82b912d128965128adc86cf0eb41e783668df337ec0888efc85070a0c37c81c4a42f263c459838f130d1fce24e8386837306e43f951e5865e015a8f1c59104dd477e0be91fca3af4b2c1e048a58b2209aa2abc7210b4e22922a8c557088a154244ac8951d09469e28491a6984738043028e0495ef2bdc61151758a1e0dfa5c6d41505e62c5c5c64b1f87fa0f0256ed17515ba0af458f48f595d6466c5a488f511e12a9693a8aa495d32cb457882bf13f128565748b07057228528e6c15713a5203e1e4880ea3932b9458182bb16d147161c791a4a367238c1c78afaa35b326c5ef46df90ba1b7a8cdcafd12da0f8c58250a588f642928cbd0d712892bae5a58b4307c6261a50bc9f1144a2bac49283e3142d2bae15f8aea937f142428389bea32b2a144e682bf154539ce27d8e728dbf24fc54c8a9d07c21b7a8c1d14f1d2a05647295175944a27da8a7c15b02aa3c9a631c6190c2a318a8a0cb850cee135289dc97107be25e264ec88d072232722a1c5cf0776150a899c6550c8e172269cc4512305117611a845d103926ce06589b290f319d443c4c17a5623c2a26ec4d511b10d9e26e83669693263c5a983e316cd2a968d082da91eb19b48d248d98aca2e1226ec4dd182d0e361c688f491af335c5c2438da26623dc1c68b4891ab236455288d50716235a45dc27b1541147e284851e916b34e4593488d9176223445a51399166263c1c8898ca24f2a7c4698391153944162289104a0e3170c83851258ce2172a88ec6710c4544360c0838698c70ba46314ea5a07a3a940aa8f489ce713f473951018cea0e6a87dcead02aa3d42155c2ab168f488c11b48f591ea2d1c1c78b60a1cb192431f85c8a0f341e4508491992322e9a866d3450fba2e9a48cc7dd12312b5615f8ad49ce719c473950c5a562417285fc50f07091dd65088b0316c21dd45b447f98ff209a285ecb6b160a0afc509508f94222da415f8b0296ef11845bb48f1916623e41f188f0a0f32da458187d316b541c62de84d507b9413e10e82aea08b0e2c8cd49e1834a2782062c05d0189064e01881928f5b0e443d650378cd2478a622c53f188940ce1c791aca02300740124401838e100263fc19d18fd)) (q (ReplayFast.packedGroup 6 0x1bbe9588e7a81bb1bbc01b92890d961a9c06e80c301823f624eac389243912de25b8aa082d7461c0b549a595462a1415d8a7a932b190482742ad87360d1c1c3416b855a2654274816b123e449c69a8a7882d70ab40b58122932b0ab40b58248929f441496485ec9267075c8c081d28cff03d42c8c591100917a64a78a24855b17a449980f1049219fc0ff82ad03ee00740ee81cf078a265c83890e9199a0c4c86a8995004924ce2f484c3259219fc078824903ae24cc134c26b04d2266e32093f692674e1c838467f81e2092433f85e9126e24cc74482ac926703c41248b77220a130c5c884d709b6075c1168629138e2d947b48ff915ea37d2116c233045a08c2156c0f103ee2a841568932932b42bc9ae879b087206041cb936119d525c61cb8d4a92b7408c80c85a7204125560eb9386929f15ac13d8f649267271c5fc467f81e2048a2f4c5e901e209222f4c43d09f613f407881ff0bd219cc274801d154247dc90a8d0f0c4605fc1c484bd0c9217ac5fc88950782435413689d502aa056c78145e9803a24dc2c891f71a1e05fc0e8826e896f28ac13d892688630cb41ea40f181e207f48c34271816619fa09ac93f14e22a1451789e1153d03c607881351521050ea218294826b0a140b584dd090e07f40788317002a091c09a899709fe07dc9f8910516ee050c00884b723fa06241388389112e0e0c19e427189d22ba45674143850a091c00a87ef277904d600e86730c46343c90a85e922fa0f041cc89af227903c6078828b028503c60fb8143086205ac0d98b77026a07f427480f1055a51b44e383971499050e21884dd090e13fc9f88997026a05ac0fb81fd09d2050c33a8fb9150e23020a1c4dd090e10c427f813502d607dc0fe829503aa050c8748d0118f210ec8ef90d4828707dc09a829503fe007426e8431132e07f40b581d50626491c0a184390c8241c41384143803a265c1899247090e13fc2748343072e050c460c9c714990dfe1bf83810c86210a09ac13507121374218816b03ee07f424384ff14fa47f40be843a8de746cc5814135851e04d225bc01515dd04d61488285026a05ac21881db26a2137400e81f70626121c27f84d703fa075425b8b09065e2b7225bc313090e13a413986f3096e24cc1a180fa8de700744c0856b144a26fc9f98a8314d623044f887b901421d0c1bb8319080e1eea09ac4dd090e10c427f81f703fa29f49ae93bd0c5103be0778d6b033a244a077c6f301de25bc4b88135129d1bce4ad899b026a2692077d41528561c4428386f312aa03bc4ca4135814204d253ec1fd048e0a148eb49339e2240ec70681111ee124069e189ee91f72d34504840d168923a647d88c5081a23ca460c8e911824c5c4804775872e1eec6a546df9266135225bc24716ee0a1411b44ab871e2d2a218c16b0ce607f426e8623242a19241a4834303aa2f7a0b5c1ff02d607f40b442ff832a195c1c1416b82d62a440b590ad052205ac0fe839f03fe13a4139828f123e10c455d89f882d707f40ff816909ba121c17f84ff096e1dd4255859b03ee07f41e086df051a05aa36fc629224e271c7888fbd0fe2410a25bc7750956137417f8997003a121c139834307364fc488283870312063c25b82930d5a1b7a3bac291095712ac89381fd03fe05a425582ff03ee19dc26e848727e213fc54381db132e13a41398a7d07362bcc8e582950eea50e43fa44ab85fe19dc26e848709fe07f412384ab220a076c5bb93f1132e07dc54991d705ce13542cc83c1079e0d3a549c4d706862bcc0c4818f032a0acc26a92cb19712a1e26b82e70c5212ac2fb4a7d938e3ce455044ab85d2098c26a42ff803a137424384fb03b60bfc3388ca285ff12ac89382fe917b22f447142ff895607f454984fb03ee07fc00e84dd090e13a4139816915da45548ae8aa1153a28dc1ef8a3105fe48fa518ca8714622aac53e91cf139d2bb60fe81ff02d212ac0ea84fb09ba121c274829515da1fd469444ab850a07f47e18a9303b6075427d801d09ba121c12384ab069e0f0427d81f703fa121c9d580cf25960cc48be8313161112ae1a184ab27560f027b8ce0d20862bd47b85071913a0f02818ca9d07be2a627dcc39710953db658a80989e8b28044fe83e112293ce681d903f0b4e410a579caf3073d3b76054850f07053a260b583c09a9723c45a4919b16ea2baa0a1d1fd0c5205f40c4814304c6015c6a5475ba15e00921e6c3e30af603a43ad83cc9a53449c48f8a789a1f19cc94c4abb95763a2253eca7d1a1e2a1a680c34324812cf600e834323b60e6a57ac47b15512bce1a1916a95c300745bb92c922ea0e32531caa115320f8c49f48878b4e221a3ddc7bb2179275653189d495ab18649254acb93ba27bc48b8a1113c226f2531c9b9139224344f089c494c302cc8814a179e16044470449058ad626045128a1707c60e3c482493383061e6a497ca6314c224bc4994a6194c64fb45304abb82b2056c72c4a958c2a186443a46ef9e223b747758f390dde3d12540cf8b2662390253cca9d153e469c5174a6b8cca148a497c3df07ca24ba526ca97153e234c5ba8a8491ef23dc4624a37953e234c542865315390c065bb9105090a0c049f8838691a3025441ec097004917d604a80970be9158630a86190ac210022fac1af0be914465bb91050a210bbe48f82ee8b93) (ReplayFast.packedGroup 6 0x4712421c58d22ad0ece1cb83270766210c1c248db872e0c9c321865111b503be077835092eb0d1c9a94971899e079a4b7c56d254925a687e91c6929f4ffc36849478da246a48d841ad879a06b47b7493ba03a0b447ff493384ea29c2489c6431b09206e1d6881b0f3619249cd42638cb2098c43e4905805a49ea357cb2911d60e3c59046678d5e4f6c83b44db83fe136a27fc33307b5136e0788485047608fc0b48571031e0e2427484ff09b618a42158ace8343199c0d048fb9bda4c9471c48f7a7fa2812460c313007d037e8ee80df2405069e0d38947034a2a22455c915057e25aa450c8a124c243ea450cf151d16055c824483b89060c5a3ddc45108aa31a23bac48709b91d6e6b98dca834f069c0d6893a8ddf0c4c20346e1940a27f41f189148d5f124424b8f888c6b187c8b691ac8c43124c0e641ed83da080a19fc5eb0ce618820c2c185067d17a602e87fb223916662b688e68b0720ec9394541968a2bec3e98b4c8a3f03045da451d90761b8a288c5ad2131134e0e29355214910ce06090e68863144c9c544058b063dba1e6c583079a068c4724401a0622a821e6c5831ede25d21d5c1a30c690d0639486ae8603007c1d88fb481b7490406d42ff8a3a0db2177cd6b12250acea0e896e85572e5499b428b883a10842118b6e831f07f402941398c3a03c208dc5dd0bb62b8a068c13901a103be41b834a81bb20242e884b910d9035678c8ed51b7639442388a6080a7014c26e80f103b609cc0ff81f701aa0a44142828f047615c4243801d132e2e149f8862906260eec0b480ef069e0c6406e811b031e0c9c1ec94af0719046e5bb91050a8e13a42cc811b07560a2c21d81810706352a145d14105fe0e3208dca25130215ac33283cd16ae4b9c57e40dd94fa0372077c3bb003a121c4cb910516ee27b40b4831309d20e241a182270b32046c07787750755089e0c783d682372ddc0b48389077600742438997220a27b4274859901de0e5c3dd40ef890e4fc44cb9141032a2bca06ac05309ba03c424381db03fe00740b480ef09f639f408d834f01aa2b520b5d2dd0529046e02980f109ba0eec00e81db03fe05a407784fb12f610c42438e7d04e607dc274838902360a548bb843d154228c454e83df146d046e02984dd071203c400e81db03fe05a407784fb090e09cc274828b18c6140454f8a83150903be288804d14ba4c046508bab19b630e461340b588e230c2029c01d023648c40b582410a7e014c27d82ab15560772029c1ff016a07dc08d923102d6090429f81692152048c243801d132e2e1418983bb09ae0bbc02981dd068a432c56e8227046e03ec2ca834118ee24145b2921680a707dc0ff80b502360bbc918816b048214fc5c283bb28e2135c189848727e244144cb81690422048c27481d703a64b5455d801b00a60f5c1c48b3d072e08dc1598129060210045b28a7901de22aa200c16902461eea180c1230b290bbe918816b07760c4c5c289970482048c243801d1a2a087c92390e905de0d140eb90cb04de190421c8ae118ca27447a342efa1d20ba40b593f1220a05a429f90a9024613a400e81dd038e099c2a081cf2282196c1808389072e0bbc1a08d4b144a26044b4856b137e1b841f18a8314810d067f890191cfe3e4c80584d320250bbe0b4812305de25c41d54301869e3b741a042ef824617a2156c6950012018208dc01d023605ac46b84fb12f6100425e81dc823702d424381ff03ee13a400e84c5254e32bc4ef915903ba39cc4cb83bb220a2e145bb831302d227b4156811b25aa074c11680510c520c04460411b82d2048c8ac8caf0b1a21c443c80fd149a046c4e38b651fe648e417742ad816a1314953801d195e39cc4cb848713be0eec88289ed03fe05a4189812316ee2e140ee91590b3607dc27482ad25aa074c1168abb198e014431483890602271c74188fb150a2dd447b42ad82d24564657801d0b1a21c443c80fd149a0844219811b84521d6a05acaf515d215c457a8aed15d207fc27493bf126612b40b4811b0b2a3fbc80086ef211e056c56589ef137a231405a851e823707fc24292c903ae2e1426b93bf27e207dc00e9387114204341378641007e30f4202894f02fa062408d879b071a319415690c492672ba457a8aed03fe07dc9df8b85220a13a40ee8351038e24cc1c48d1502d22c247f78a25239225a49319008961317a42e18b1b216250ea57acaed15d2007446b84fb15ea12f44bd4af595d22bb446b801d08020772577c47125de12d2576c4c522b232bc0ee834d25aa21e42c69181254e00747398ae903fe07dc1a8839b069a0c9c24292c9003a00fc1df8c43227a2932574c16b13bf13142e744018abe185430c840092bf277c4af45558c0e15522b0c995275d0aae0db856080ff01fc15544318b2610c243fc67510fd24962f98924959b0b8498e48df8cba237a2d9c53f159909e613c85b291130b54444482b8c3633a22a0c1bb0a81155623985548a0701e441543818a0614143c74227a2ea0e0411380a8875f0ebc6044abb83ba4b541a74aab88fe291625e8466946b0d1c02b49df84f6277a3fbca351489063e0c3818f0fed2a4e53c815b02b2393a4d8c03313612a1e4ac88af072225da53ecabb1d4929e677a8ff302ae39e2535c1b101892936923826c93e3044c08a8dc293c308cc11880cd22b9))))) (q (q (q (ReplayFast.packedGroup 6 0x19b48e9489b8c8e060c21f480997e6361a2f0c449088a3242160c65f0cda0b0210bc5e1042e4892242c485152917d600e85f48f4737341578f368cff06bc8aa81648563226c15845e98066342a228c45b08a2318c69c45cb913645722b3c5cb115a1e8c50a84bd11960ae42b885668b9722e446545678ace0adc3d186271429159e0c78ade897b231446587a3142a0adc25e944489fb19b416f82770afa444c97f44bd93de50fc25e8ae7119e283c47285e9071206a446587a3142a0adc02e84e909fa13eca15827704f62acc33f8916897b17a446587a3142a0adc02e84bd09fa13ec26d88091ab112f62f485cb0f4628544658567056e12f22e5c7a3142a232c15b805d26f619c42b384fd09f6136c2e545e98f4628544f7943f056e232c2f488cf242a283a2f4c5670522240c2b3829100ba13f427d85e92249240e25e8b3e91cb141c50487a3142a21444fc48cf95ce233c48b93bf1195233e13d83e50ca62312465ca85139a0ae453d48b98f46285415b9444915b063c57848a98a662c323d1c7a313ca27ba3d1c2bf0f4510a621483d491230a5c5d3481588ee2aa21e5c69116710dd60ac80d881eb4cbc95f9337256a0dd485a404f81ea3d9c0278fdd07963fac6f98047102a39dc430c0b319bd20560278fdd07963fac07a8f67092637cc0ff92df1fda1b148698d2a812702cc04947f591521a7c365928887973bcc01b80f51ece076c7db8df3021e090e8fd885a809f0f2c36586db009e4abc7e8404f809e3f4c24a8fd707961b0c1218e7703ea3e441a187d1a1b21bc61cc844f86e22b12027cef301ea3d9c1e586c30d9e230c02782431cee462c7f586cb0d2a37cc39d82af100e3084332857d101a1bc491b42439be6090c2278fed07961b0c86c93411fae1f447c881f321991f4665983cb0d86436412180330d961a7c2278fed08ee4d047eb84951fa63bcc36780f51ece4d5c17b80470db20e2463e92bd22060e7410282070fa204b40ce80bd1345113e1e586c3089e37cc0fb8f9121b207fc73b824307320dc43e88fd3092a2b147eb47d181ea465c7b34243996a32cc1a183491fa63fac1218806889f113c0ff8e76889f3f441e58a3d0d950f2e1e58e77006606f21e5c5b71fd6462c9908fd081eb37cc3e881d71fd632d465980f504863f4c0ea869116723edc0c7844f1fd9090e96f86c321ae00b423882f7092201249c4873b055e4cdc95a80b1015e1994283857b07c603a406387b90f2e51a4265878f0bae46fa063c76102f6031c1e540f583aa1f440eb8feb1cee07fc7f6851b1fba07d47c884cf03f64b7c36190d7005a32d46598fb7048603d47e982f700924e2415793372902068c05081070d7903d607a81d70d222ce48bf83971fca173c3fa47d183ae3fac0ea8fb71be64b7c36290d30fa1201e238886125bd1fae238886117410abe2388049120903d608181d71fd607547db8df3005a4b7c3658695216a3f4c96a8691167203d48ea818f0c923fb42278e7703f607d47e28243144a0abc8b089c6889f1a448bf83710fd602cc2278fdc8fd7075c7f592df0d961a547f2811500c51f460eb8feb08e251f47f247c9a45a1f52399c69f2245113e59c889106863f5c7e887331ac50af603690c70d3a442463e8091057a113a3d3c46b09661e9c8874625899e13347d44559a8ee4cda1e6c2d902d202d426083cd1ffe467c80e85f903ea3e4c01d87ea879b15644088095012e0f348cf82d900ba48343168fb5076200941978a908ab3467c16c920d0ab118660fa84e68ab3014c9af89e918c9140e0379327241647fa260c3cd233e0b6431385650d8110de2c68807216e47aa202c05d104242da1e6d19f263d02d605a818f140902d616c8cf5220e204416c90f70912438c2b88565077633d490683d9079a014c1a1935f029631948938f47210e420c06180b4879b43dc408848921c6014c1a790f710220eec85d82d919ea48341ec85650ae2151c9af83890982140c32d808718ca0f3420284370f0e1e3486087170ab2350404f8a2b0d8246422acc8ad18ea233a1e6c3cd2452156430c89071172240c4df88e48c330f3405b809f148624c468d89bf14bd156635290c10f961c4c5c68b1924be2c4a260c2d9162a244c9af8af2826b07d4908405385b2014c09a8626897b017433884bb09822afa09ac81103b604d20d3d28f07ca45ca09bc0b71a820f3209ac2d900a648340eb88070ab204dc240805d026a12f43fd86250cb6025404b84c526be090449b81a70c5a0c0469f41a78a8e069c1dd8c651275069e12084ad00ba069a2dac8bd1601069e5509127034e16d47da87f48b6b16d43e787d10f121c5c21b82f3151115660eb805305b2483429f81f503b6201c2b889e0826f0b6402e85f4826b1594408935f215a0e7c9218095012e120426382d9026a33d409b8164826b127424d81af102a4312029c2d900ba13f427d81350c321854029855926064f5443a849b0f92060c46545598ab214ca09ac135012e204209ac13505b213f42f4c4bb0bd104d616c80531076137412481ff05b2014c41d84dd2606127424f935f215a13ec27e84e900ba42dc8f189b3035e04d2512c6411aa92816277881088bf19a42d84137831204dc22f44a388ee128a4e8c03318e6445a46dd2bd2416113a1d9c8db076526fe0d283e30af609ec98949818cda) (q (ReplayFast.packedGroup 6 0xace0c186470f350656025805f248505ae4af82b31339017e025818300be064408f889b009a19541a283db098a319202fc81d0cae08bc95b81bd0d8a434c3ce849308e212cc02f8bbb0a362f4202fc89b0cae08bc3ce849302d6065495b840915de2c5c0de86c521a611c425986cb0d2a1b0c367828f03f6011c55493310396017c04f86a50a36317c3d3c80d00991a96117804711360654043881d188204dc40682790d491e7632b822f1b0e31645e58815022201320b5c22f038e077495b822f05d21e74a12859b02d51e7640e889b224e350a32bc1ff032b063c40e819517ee08bc60786571816124c235851b1a561e7488491f5221e2f8232bc1950f4e08bc02681db17ce045440a41958f4e08bc0238029031e06540ed86570166017c2e986c511b2463c6c348d9845e011c66f46578f4e20740ca81db031e08bc6a38d4308d62aa40268111188106563d3881d031e08bc023889b0096195c0ca8409068a0e14026838d1a8e32f423b89068f4f20745dd804b045e0b9c46c83451796124c0c78bd108d6146c25987a70f3a2e8c8848ba723ea2eda46cc1950cae20741c2838d1137207444d4821926e271c65b481d831e012c1a18349045e071c0ee804d045e20746c38bcb120a316240ed2b7045e124c0e192010d861b2c86b8695103a0f8c3458bb1084e30ca40ed2b7045e124c90085a708e22aa45cd8bd5260234145d242ef87e64fcc17747ab8b4e0132204c409045d1d5e23e803b0f850936117824d05d2289c536894f14e51b963368e668b97036c5c445a58b963c6c731815b1eb5035e8af80d68217042c0829118888711b428c85a50f56110a039c29900e625c22e5c5cb02b2055475b45cb9d1e055c82944fb89f605640ab8e8c89f749e48284499833e4c421b5c1111141083e9c786e48243142410740a985aa080a029c1ff08fe075c02984fb00ba20ec00a80a913b2076ca208121098e126424d836b0ce610f466c85eb103a09ac49b85bd13990dae856839f14fa272a090c05d09f602a433884bb104102a646c897b0152076c24e8183024247dc64a40a991b2121203ec07d01520daa2c9c23d05950ab601b87b7253e0ab436545538d921ec436580370a5a1d5c2a944ff80ba172a114c47704510c0600a8300827f19cc33c40cd8b2613fa03dc13f12c90146028807a80ff033403f4913a6be35fa150c2a1159916ce24085b28bef0b9c2fb4883a1c605a2410d2a30c4d1dd64108d908dbf43744a2463d85c619742be863c8987130c522422b8456119c0e882328b7b2a4c53c8e8102aa3c0a228cb5511fd0bf60c78a9105aa51045788b290cda13a447581a904e60bcc38987b505fa42b49498a4885fb0bf4149828f01e210f446b42fd85fa136c5788b290cda23ac0d4827305e61c3c3e080f103fa13740ff854702d215c41bd89f9165a1bd459242fd95e22ca433684e911d606a413982f30e261ed4a348b21110616f414680f10eea235c2af850f08a20bf22dec2950ad319d407885bd0dbe23620c9c569097e173a05fc0bf261e064a482c1111029228e0ab8f4490c306ac8f0813684e309c4336866316d109c6581865f160d07668ac8caf09cd0106489804103b601046e681d9068a3cdc0248f571e120454138891d120909c64f0804103b20d1479b8dcd00920d241388f4e8f4700b40e08c5d0d860e3c8cb444f83b6048a0ecc44f020601046e68f57024607644988ed1123a2aa234dd0f91015113e7ab80411b9a25f408a893a86b70fc434d40418082373219ec51b08e2463c49086c5088e3382114c06f231e228c26689d1081a46fa020cf6110c206dc1ad8f630f4609cc24380411e8613644cb81fd224a092455085ad1ead01061ad8f63136601040248f37045207dc77142299ec24b7c365869f0452399419e91471e9d0cf67b0886125be1b0c25490d90686113c19e49b39ec211c43d189071ead1e8e4f48f088f4331b43d08c4c86b73d8496f86c321b208a473289e91e1211ac7ab89b5022a146c3d1835b1e9d1eee2d6811521b508a67b089e508e207fc7b1851b1e9e08a48718a0506863c244d98f3684534b7c36186d910c227a422a81fb1e3a07d477181ff1ec600f49638a15013243dc0db8a250f76073c01282291349289679289a4942b019c00f8971052e0a6411a804e940b438c1a18f57022a1e8a4f4c1d510c126d67ab8f611e12048c2e785ad022a26d24f2cf611eae11c496f88610d8a434ca3e81d51e1127860ff8e64936709cc49ec049005a24140e086830e76201c0d186c30cca437ca454907822a241244cc7a90e7921867688861071224f44838e6525623cb41a1849509de3d0c7b182f9099a39942498047005a070c36186cf039a1b2c34a84711132319c02f8aa901ce0eac0fa94811dc5241e768893d005a070c36190d910c211c44838f6312260d6e24a8f43099a01bc4e891bf06b610347ae493d8926011c01681c30d861b3c0e686cb0d2a435c79b87a30e76201c191938910ae4b12483ced108e2241c7ab48619e9e3b44023893d10c2399249ecf4f1da2124c0ff8f6317ba34aa49dc1db1e1124c607881231e1204540fe82491279244e9588f2c920f00b40e086cb0d2a31340788f08920719d41cf48e581661a0a467cfcd20de4d3479448cba1463aec0ab8f60917306240c081628fe712643f984c6915b) (ReplayFast.packedGroup 6 0x7dc0c781ff0412153c23f8487062e009c06a8be307fa2fd206ac209091a082406a8cd1187643ac0ad8a6e81ab108c20f806f06ae1cf435086cd12ae1edc06a447f83ee11fa2a7c1fd031e07fc104854f0c124ac4679460983fa07dc304882b02b61a12415d2b1199d18263048ccf17d2321423c8d2e8c13107c20e8609082a1dfc3668c0d26422fb22a7c1ff04120d8420f841d090e0c5c013854f19aa29f414f8609082a43ac366877e8a9f121c18b80130a9e0e7c8c9899688ff11fc342d2b117d911fe01992b108fd123669383fd192511fe6448ce707fb212487542099056364ca468209193e20ac0fb8d92841321bc6998bd710be20ac6c9820907fa11fc9958d8f108234721fec06d07fa4ac468143fd90de34cc5eb802910be20ac6c982090846108420e8517092a004c00b80411a3a153c9a382f700921a146af83fd0d3635d4246811118024cd2342d49301861a12437c82b1b2601045eb8029292a1cf40fb86a1193e4af40ab8d8290bf20ac0c78d92909343bc1ae4841a8ee31aa415c82b05a2340a41ec4230842521a415cbd7005a11dc4158c1523f208248c58d8f0846435c86c93371a3a12541aa8d3290572f5c211842110563474024918f293a1b0a415c20908461254699889906b120862118afb083a2c042108afd103b0ecc578420f841e1f52404c18f03d6080a326c6050c9920069588df68ffb09244e347ab83f62c523d3d2ff278232c23cec1a9289117d62fa900c8e0f151c8b643fb8cd20fec24c4705a152189623b91bb0381134e26684cf0c4a3b6c6ed882f1f49070e0e184d28317055c0c542a5825a0a92242c8c514120e3c508404b80961212214c04b0851098e0258262830b012c0c246fb80961ff2055c04b01550d9e02583668373012c0dc46a5809620aa340c04b111d1966025887c8caf012c43d44d58096135232ac04b10e9193e02588728c8f012c43745bf809616fa2ddc04b0b7519160258658832f012c0cb4599831e080a22ec391281102b6025845d003e02b22adc0150b31067e4f88ada833b06740cf88e28aa324cc5424453836245a4907883d02d110fe7e08b0088231dd41ed439d873a2162204d3fb15fd0cfe5428a9f152e260446942e7853211dc30584cf05861c1438486d90d92079c00181c4850300dc383409d813a3c640eb809d1e324ac4785828123163c4406a8f1b08ee3b046dd858f1e1a07d476a84cf05671e8c6b742819ca236ec06a8f1b231e1b2c34f80d51e360a047889123000e11dc4724281a5623c2c06a8f1b05663c3424a828085673c5c9588f0b013a3c641a486c722121b2c3be86c321ae035478d82291e1e0acc1b8839f085a0b9c020860525ea10445f58ed485cf01249588f0b07763c5442f8f1285674ac4785809d1e320d241cc409da5623c2c06a8f1b1b763c5c04e8f1105ce39448c782290d860acc78790d7092a3c34174d0f3266d0b9e04e8f111e2e36ec01680d51e3611dc9588f0b03861b0c36382b321ae4424871928708a6010430290e11e1e125488d8b791e1902766dd92df01aa3c6c6dd833d0a3600b423b86cb0d921b1434a86fb21a64b5c3408f0d013a3b02159c6c521a61b2c34a86c321ae36ec01680d51e3611dc9588f0b06863c541268f0c85033c3c1148f16813b3c5406a8f1b25aa07541258ef5170e16b4a3e828100c2018c28d8519013a4a2a126d2b5216a0f8c99740d5849a3c646dd92df0d961b6c0fb8ed503fe063c15982e701aa3c42173cf191b764b7c36190d921ae0e641b893371e1a12545628f0e85674ab4785424d982e063c6dd824d1dea048c5c3897c849b012c02985be845f014c4cb4191938a29b415f8a76831700cc23b88da83070b3c19f411f85ca2b4a08ec8d701e1017ea4c86c90f6216a43028550809b16a4020404b823a1024126804b00be1224871822f172e093402581830316058c32a819107760f64117864703061e6c026805f03222e6c5e2811f114508be126822f2602012c02f811d0322191c0c1865507761e6c1ec804d023e25fc2cd825f18b20444159884084bf00b4a12424d849a2f5408e8d8d25be1b2c34a822f008e1e9c020424d85ce093408e825f179600b41748d8710120704363910905ce04748678d7685d3017c28b804a84bf08bc249825f009a169c424425f845e2e6c3d5825e85cf04742388c8a856703040618caa849b0acc025803d023a017c0c881830316013408f913302c623dc025803d009a047489986550322060c08f805f12fe0f641d6818b02c60934856839f25d5093608e8c051826302c2d389a8832b11ec156411d823a0e2402f8647030610fc856411d83b606540c1818b02c6064408e865709d2012c32782e70c8e0ba432a824d259a0eec122861f0b9a0b6c410424d8322060c08e81950316058c177865709d2012c24184ad00be193c173864705d21954322804d0f360f644bf8f451a9225bc2ad84bb05b6271c1168a79049a3282322c1830322047432b86a5231e1b2c35384770c8a200402f82e90f3a166c5614801998a222c65f479d93a6055c5e28d5110023602322cb9b18a6311c02086050c891a9632b819517ce2f640ca8b9708ee043c94f80c101862f949668bfa8caf065402f804b0cae2eec5fb8d47005a07f46698053132e06f468f86cb0d3e255c69e465780be191c0c1879b073d))) (q (q (ReplayFast.packedGroup 6 0x1c843bd853b18aa30d41ae829e8a7707e41b0863b02ae0554688829f853e2ae229cc1f918c2055c6be428b8516032418283610c7605c43188421083a05a415b8b5110420bc438987b5164e0c9c5b0927f0a490a2e20f841d08462dc414580c9060a183a1bdc41f083a2d64144841f06f60e5c592842101b62c8a1bdc42308420dec06d8b4286f7108ca5a42a38846107c3508379168a036e40d864101b50a261448464853f07e4064803510910a260fc80c9083e107414f824f82ae0a8c20941278902136414492c90b82049c30a864681b718fc2f840c98192093c06d853b064e14e40fc837b1b2211e41eb453b8a7207e406480db049e0dec61783610846107c0b881790c6210745b888fd02d246e415b89991616513438a86a901720444677453983f2032406d824f06f6108c20f83b302c62d121bdcc2f084614e41d9837b141114e620e8a0f06f7055c679424f81b6093c588842308420e5c5a14163827a499206dc0c9185e07e406d94ad19e5036e20e8b27083e06c40b1813d1649032612780d50846107c210841d091203241bd853901b62cec5998b37110a14ec09e880b0a1e058c199910c81b7364406a834301b514e60648d910846107c21081b102c604f429c8343072e46349418b6c8a73035420f8421166a0eec2dc918c86f703246c880d5083e108424a837b0362058c89a813d072e2ab459a437b819212546c880d501b72ab458840c981aa07e41bd83430692036c1dd80c9173a2ecc5df8c8306a9032606484151a1a105e6658d08882b20f423f872d291e353a064c02901aa122420f8421083a313c61a8c5b18aa312441e8c2d01921cb42228529183e1da43bd87bb07ce1054612859b0bf208ec2ba40db83f20dec0fc834301aa108c20f8421083a0eec20b8b9d18aa31246278c3502b603245c9809d183e02ec11e859301b649d45bf839716d90dee06a8489083e108418b83bb002a005c1bd8417173a31546248c4f02b602740648c1f047a14fc2c9823324ea43a459a40c98846107c064931b17261d4c61a8737092a525461d441782ae35945e38ccb1aa50dee06a84890846107c210841d13f628044fe89ff0e3e0ccc24a89ec849f07e406a841f083a1164232824f053e055c20b8a0106f627fa20bc1f9053e055c06a8423083e105c29c837b143114e60fc829f02ae035420f842107660dec50e441782ae03542448423083e108420e8a1b1066288450f83270ddd093e127829e872b105c1f7424f8296119412787770729093e06a874f2926093a20bcccb049f0eec12743eb8eda0faa1aec41f083a056c305841686ab31ac41e8bcc83f307e45ed42f58a720324982428989b2012c5c841f98d0a03541dd8bfd29261d4c39b828917ea0d745f18779180e107c20e841302b22fa41aa81f918210a26601873905110826246918483c7135c2dd40d585ea155c5ed80d518220f140f182091806301c3a58bf50e7312545f8847f1731155e06a82090aae1ce46b88d650e9634945e181e3078a12544208d0c8e73155c39c946504111ce610485570e9a2ecc1e281e301aa082424a8bc717721d2c5e9455783c60f148c580d50412362462d8d691af21d2c69684951a2e15365e6847f884210740888c011079097601780391739078e10480d504ba0a7c0f1845926720a8e3bd8721255d078e14f80d504ba082417a828908ca078c24182a283c7438c0f182a38546181423f817683c7108c210841d068a05dc1f781e30222527a23fc5a7084210741f387690eca1e7c3df854c85eb0bd410480d504ba11fc14f434782ae29bc3db42f5868e082417a803508e61f0a1a3c2f504120d1c23f8c54868f082417a83470aae1ce439e87b70d86435c24a8d1108461084a438bc68e7b0bd4a5382088e73349ca538c3a8e3f496c320881a8d430f5c4cd83d48aaf0bd41048cf308ff4ce43d4877e868f08241a382f488f3107c210841d29522d421a3c42306b21ce43bd933908460d6439e86cd0f6e315217ac0d51ae203545e980d505ea346419cc42308421074024831f0e5a1da41f4811118c10bd606a82f519fe1254698806f01aa108c20f83570e721deca5242f585ea03541048479006a35c423f8c991b1234c43508d19067246646ad43398846107c24e837906720eb459842f581aa0bd41a38cff006a155c68c86a181aa082494e871b21ae1a821a3c0d504120d0c1a48d191b121d346b842f58412108420e82f506860d241a3871f0b4e0f9c3b1876721ae1de4415471f8846108468b8bcd00920c7c396876910bd0d1e6868d6910822f0a17ac20908e6108c21082f5068e1c7c5d78ce300920c7c39886cd222d1c7e17a8347041200d48a587210ef61d2401a914b0e3e442438d90d70412108c210831d107a111c3f08bc685eb0824211842105ea33e401a85572296345c38d871f21ae442418e84470fc235e217ac2f5175e082496f8421083a1b2c3b5934f19dd217e6b48421083a526c62d4849891a452a17ac557041200d406a884905ea3462424c03522961c6c39090d70ef620ae6358749a6723442350c83d17a51826211841f084252245a14557841200d406a8347253a155c3908d890ef64ce46bc4557841200d406a929d08fe1c843a48d708aa720f45df447f8842107423f454f82220dd2246d12118d511fe2ab929c87fb11ec2a940d583fa) (ReplayFast.packedGroup 6 0xa1e9df89cc831b2314508866d141212148d241259426049414889cc824b284c4fc84c518f6273207dc277024a277201cc9ef00720a4c509403993de23140d98a0f007209cc13b89dd139a4e1c2cb9439050e071c4de8a09097a027c0c640398cd223140d482f30e2a1d0c01c8319064e28246588a10807319a446281a905e61c4c3da87150f121c443e581b3141e45e400e80f719ee48fc32880fb0eaa28448a6839108160c94256834d07760c44189916d0ac2136401c43258aee14842d884e90e0d0bee1888ac8836706cc93e4293942245941498a0f05f61e3438b88c50cda51342b382b7106216044de42fb918a283c2c5914d23ce49cc20542ad88da0ab2131c5a7006e1edc90086c908921ec496841bb86320d3a0c2cad128122c0a09ad1351101032e324858b0309032625283370602009205dc3b70ae902b608886b2815700b497c403f812e00fa01ac5c50941006e30e88890a7e08f4167823100360324133861b0c2e098c05681dc8037122429f823d059e08d400a81bb0a1e0c5c11890d521d2006c9f180ad069e07ec244853f047a0b3c11a81bb0a1e33c400f836f0aca186c11890d521d2006c9f18b1d0a0202b412580cb0176185c15b81350bf20e241cd842d087a02ac13989a7064a00d447a802911e2466c5a4944f09a6189201ac325006a38dc8398f852122424c17b8354806b0bec19d8e3d1f563d4c84a93991f0200d219dc2fb0cce0cec1ad83551d964ba47c1435b9c7e377c716847706b50d569cc8f8126621b5434a877d001e51e40448418867738ec7c38f810b910c96192833b1d5e3a7c7558eb11ce211ac1ad8eac86770cec6d0880f1b4d0cee9ee833b0daa1cbc34a880d1caa1c9c72d433b8c42230c74e43259c9a365c7368e6b105e39a2055d0e927c6194413780ab09921b040c5870506490ce67009005202a20bc7814325a02e401c702882f1e0d062e80c901d1cfe08a480540ad8a7e08f416782310912186c30b81350376062c28780ad064a0d242b28654864b186c21c90ab0369062e29f823d059e08c430b861b03f621c413186a50692048c90a90d521d217e40f98c650d823c0480c8f93203a062c73f413585b204d40b442d7a186516a09ac13505ae435405a83be861f027c43042d784760f3416b84a6823f504c89d83e110d10016002811e8617001431e410b800a042a183c00509f9031e00280c6860b00141d542f5800a10c2150c00505410a8e0029118853f0014909428b800a237a144c0050c1905d6002817484bb0014948424f800a1af2104c0050f2905ee002817a8403001434441f9800a1aea0f1c0050fc505e600287de82ef00143cb40d5800a1e4a064c61b0c2e191201ccb3d069d00d60ab839c800b001401c803505a207fc6b840058072035467784890072001401a8d0d02ee05c46774039807207e40bc81e301aa108420e847d01920fbc5e682011752044c093859b07d62e82100c0c90072076c5e6403982f2078c01c89ab0e4a1b342378ba083f300145d980c982f2078c08880c883c705e400280d503c6338c5d983bb082d078e0f18baf03c605e401a802b03fe33fc9aa81790222108420e86cb0ed60fa20f1c179006a03542448171072905e6002803501aa4ac42328c2f186a12240b8c34321c5049e240849d26150326210841d0e3a4aba002c0c904ba00141aa90d70e360c3c2378d690a9a316a064c0c9024d012e0b8861d009601743ff417189a244140f1404b809618542dd400581aa001429e803502f205c4100805d0ffe078c22d849b220a0ef430a864483c71ffc240930303c6119a0b8c17117a605c419c8d7082f305c40c78d7106722f4a002c171000a07e20b8c4ad019205c4093c12719dd05c60bc800508ea05c4183871b21ae154c23c83970c1105e6064845907de11d4a42883c82e300d404383610c7605c40bc8631165223ac885852483f300d40ff8d5a8193035400283bb1892353c23f8bbe800b0e840028c4f082a2f0a002c0050192049e617847f175d032606487510e5200d4093918b06a9049e232847f07dd03260028423083e1084a4982f5074e0e9400480bb089214a419287310e5a1a343b4803501aa108420e83e7185e119460f918b18b616b45ce8c25188a08ec996824b26623062002c423083e108409383a7074a00140644127884610843a886870e521c8418e831f088230a2064c009088a23bc18f403586f600d4104824f019207e406a828b18b6049c630830b0e36435c144835d18690a26127828906f20a8a145c0350412093c14582890846108414f8c3501b60de459742a381920c1430483be806b0824145824f05120e641bc82a3041200d4145882108422e045a981630a76282a151c41f01b62c92104c24f05160a242118421072e18241518b42806b093c145828901920354209803509b20ef42348d79041234441bc833b10364d82234c28b01aa093c26c83bd231a07e420f842102ae283406d8a0a806b07e40648035083e10746be8d890a7211a44d54413849e032406a841f083a049c6be853908261dec3908718824f0074093435d907a2e7214fc0c908de07e401a848d061d093e0fc824f292a436438d92af0191093e06481f9083e1074693824f18750a2e145828903f2032401a83610c76108420e839f0736063c5a88a0f16c2208419385392296)) (q (ReplayFast.packedGroup 6 0x1f2c52c866911c216c43708637157228b20c1c2ef048a239c108880501c22bc409f8163236a1c3437e8039054a28e20b1ca67138225a451d413f85be0bbc4a788ed013e04fca26871502f6280c0968ae4827f19a43318b8e82730d24241930704fa004418b801323160e7c09c82b7241204fc8f88574827f120c8c58349062e004c1cf839900a604e4008827d056e48240c191948273076c1a4848323160c5c009839f0732014c09182ef0712032e256802680a7131c22d816324ca0db40c487f2804f2a7c542894f145d00460ed834900a6032c1a4848301f600440258041062e04e4013801515b209f41cf859b24e216342ad8233253606f47748eed1b6e1b2c34a8c5680230d242418317002e04e4008849d2552131c233858b12061352065c3cd01960d2424183170272012c00a8ad90b7e09f42cd915b073e49c42c6855b046624fc1de87f1027e044c72043bd9bc6044c6f5422d821e044480c40cb8692014c1ee8483069207dc18b801702721ffc025802700222b642df910504fa135c0fe839f0b364a6c124888324e219d42c680cb0bee08b43fe8fbb1f7e0ef47d843dd8692012c1e685bf027e07f40878249024624fa1e6c34900a504e61a4804b260e161c5bb85e5073e49c409c8cd8877b00dc33d8c5686ff38041bf8d9a87570ffc8d0850c80eb01d47b643a78fce52843e243a59b960564722439582b600e21bfc15700710df601b925c86e70eec3504361a082181481e435b83f6091a1abc1db258d035e34f86a702ae035a153c12d02f61c0c153433b85c60b7c1708ab0866f48e48e88862863f11dc4e8413f827e381a174c169007104fe80f902301f6044409f902508e24b7c10ad29f0d960024422413f822200ac8c58e8502ae0364358932281f70d6c07d8efd066e3c1c09f8e4f1e060c7c1148efb092a3be48c786c321ae085478282e91b71085607d8efd066e3c1c09f8e4f1e060c7c1148efb092a3be417b918f0d861b3c86b847703ae20ec75f80151b724d5c24b88c3042a481499a421584961b642678c7d0f1e0a5c10a8529046e3b9219bc13f1c9e0c7c07d8efd03ee3b4c19b8f0506ae3bec19d911708f60104025c04b0abe2dda1abc4872592014e0fe805286771f443614337863e03ec77e851700263b4c6dc92df0d86435c86c83370de23bea19bcdb901f63bf424a934716f23be218fc0fb1dfa36e49588ef706923c1423880fb1dfa0d241a18f051df23c0419d893c827f0d6c07d8efd231604fc9438337008104fe18f8efb01f63bf48c58f051e060d0c6dc81231df23c041b083730082173c2d38357256a0f1c0ff8f070c0a319409f8b6a86e703ec77e8f0106863be46dc918b1e0a0eec77f835716e50d861be80fb1dfa462c78283431df212447808db905f211ac266835716e64ad477f83c7227a0eec77280410b4e330a1abc0fb1dfa462c78294771b710c7e07d8efd23163c1424a80791df20c7c1b483710ab236e218fc0fb1dfa125477c918b1e0a36e4024831f06e251dc3e3431f80f203ec77e850d027a3c046dc84951df2462c782888107760cec02040fb803a0e249588ef706c2393c18f8efb072a490c1b9835506ae163c0918f01090600f420380fb18c90df60ff8f0681f70d7c25c80fb07ba2c7a1b9c35706c2393c18f8efb25623bdc1ca858f09060e2487f846108c614343d590be86af4ac477b83611c9e00f418f8efb2236118c1ca84830b1e01e41b4840709c24f4c0918f0107120d5463281fb0b76092446a4355a43a143218fd2b11dee0c7c77f83bb00823c0c1b08e4f06ae13bc783860507120e54241801d1e0210bc1aa837106e63be424e837d098e0f3ca3a86fb16810d569588ef7063e3bfc1dd80411e060d84727835709de3c1c302847319ba0d841aa8e4e86af4ac477b839506c2393c1a28ef906e60e941ca92b11dee0d1477c89ad03ae3afa18fcf03072a4ac477b83f11e020dfc1a28db91df201241b983c917260c7c006872b0e6e0d5a1bfcf0306c2393c9588ef7072a3c0421783f107420d4c241838909de3c1c1bf849d098e160ca3a83a70fda27b21d3c3611c9e2e2c30581fb1de90dfe7818f01085e0d4c1c4859f06fe48ac59d436f87420dba1d2c72b0e6e0d565628354872b0d8472781ff072a3c121b0cdb906c20c947834361874a3c1405981d71d7e011ca3c86930d3a02cc2f48360874b11c419e8f0714c20d821cacf071e0636e419e8e4f03ea07ec7698ef5005a133c1bdc60b0c490dbe2a383c086c307dc769435d83fa16f21add2b11ded0d560fa8ed2866f3c040fd854704920cda19dc5a70e750cde2a38f050b9e4aea192c0b308ee445c34186cb000e1cca149c5bd00710a1e3378660831b422c303908c824b1fdc494892a81f743e407d84bf0972202a07dc351069e0c446c5403993de00e414389168073049433480fb0072282c0d289bf05e6151c388875d26b2499a07dc9ef024a09dc13d89dd122e27340c680fb141d06364628039141604941ef8a1108ba516c15b85670f06359c89781df22a226f201cc9f9024a23140c68a0f13de00e448b827b07ca194c508418d93de00e46b581250cd2245c13d82f30e261ed438a8743118a0ecc50480a1078e20c45088485031a141ca3491c326e632c43ce84cd095e12c418c92b500de4904395872913ba1cdc3c885df060d) (ReplayFast.packedGroup 6 0x24c1178ffe820339fc01480c7203603bc0088fff26421b2c34f81fd1fe207dc7c98e7f26924062077ce7f018e406c80e8d5700220c9480740d39cfe403c059900b0fea03ea063ccc101a640740778101023614642898d570686400c09c8e7f0052124402482f708d64b7c9c4873b055e1b0c05780b121ae4ad42bd80e9018e1f3c0bb925f099614aa09cc0ef0202355c1a1900300920bdc0698389203a330404381f51f2600b496f9389055e133c36181a321ae520499b92b5014203a4127411b9aae04040778343100e400a080c0d3203a403c28d92df0d8a434c69584471add03be91e84571aae438c73f88eb024602bc5788a49165225f409091312379034e88f80d3201e02cc0fb94171f25034e91e8f6b08ae11c46ab818f25be438c3618e7f01f6435c0fe83991fe20dc44418155266e4e8c801901325aa272c1dd82608103327444640539aae03ec088880080a30e6c077402fa4d20144017927d013a034c11f83930b2a03ea017c02f010e014c93e805102720ecc06980c5020208fc040410187660144029927d0272021c06281fb1fde2e1c58d40c592da263c45989a1130d00be017805324fa034c0288139018a0402017c05324fa034c2ca839302d200ba080cd571fde08f49588df7015a3eca062c05324fa034c460805102720cbc2a3802701b609cc11f80c50072058c040d2b1142e40a2028c2b7003a014c19784530102014408081b30529040602882b700a6007419685730ac608ec233810103ea18a42b34101856e20242b3408180a249f40ea8c790476034a028c2b700a60cbc1d9801d065a063c896811b02024e9c9c3879b0c7e190c2298081032e014432b820281030adc06d83b3031e02040a480d282370adc029912d003a0cbc08d918d0c8205740c3813b07b24b2c12080d282bb0adc90788d102cd046e15b8053225a007419680db0766063c0c1853d07a21e6c31f864301a615cc12093ab2596046c90d81498ae60904233814909cd04e61a1843a82371e2c0408369287a32ec0cb40538d424a149d4802707a649a402991892771014e93483bb07424a1407b9241004e036c1d98053056e08fc2ca80fb023600e483c85412002055c09c411ba50a00743ba40538f36196c93483c7004e4a140c381650072036c07b83a1248216540ae805320f20ecc2a0850705de10ec1c483bb069a12b40c492552436238c5838aff156e028408d812f02e9062602e8563098500be0c183bb074210ec00e879b0c8618fc2b685630ae600e401380db0766063c216832f065a25d40d984670312159c0179137140d00be1e388a122de460c01783090e421da41f48111022a03ec11d88c10561062601c809d031213ec450916f216204440ae4189a26e18620c1c1830875034e01380d3036249bc8c689130c820c040c483bb0a7a46241a6832f11a200fc4164189a43a060e3508343077d034e013803901b60ecc069947524d2162c0bf83db07b20c641978975074221fc13990790a82062438a818283131d0c65888d281a7009c8ca80390a8e036c36080d302c5060e3728a8482c725b44c988531315034e13883c700a62a140698aa282bb25b44c987d3131504e648089a111d1009e8fb817f22ce04e40ae8163242a0e242b8834d095a063c00e856f0ff647bc15b8199004d058e0ae83bf076247dc0bf91670272063c00e856f0ff647bc4bd818102fa19cc1d983cf065e0d9c32284df03f60214460802482bb47dc0bf9167027248541a18372827f24dc14a80fa82730074339818f05f60f12069c27b09321c3c3e087150e161ae4334859b03360f1c15f813f025e10349fd86f502ba0fe40af861302720e842a3854901a60d4c04383c307521d4c39b835906e21c3437e8715003a0e641a1831106260f5c2148227122203840ef81ef116247b451c413f857e09ec24c87130f6a1c543a186a90cd2066c06d83c716b62c941d98b450a0e04fc1c4942b0a4a23cc25789a121ea40cc658808925661cd4a3d413f81b62c941d98b4516b609ec24c87150e8623cc6588319112d04e61e3921504e2036c029854904f6126438a870b0d724fec0ae80d3075252843ac405382962c145b590bd238e1c5438786b90e161f045ae840d02ba4fec37a85db01a614b485c87bc802f06bc93e401180a62eb433a83490906076c18b8017097621b423080110692120c18b8017246500461a48053097600441cc8053175a19d41a48483062e076c42a801710da118400a9269078205f440583b880230d24241805309762eb49378011062e005c8c58565037216ec2b685ef05b6080a054c6710cf1014e1a4839f0692120c18b81db0026048c8c5839900a602a409c81db0692120c263849f093a126c13e8011062e004c8c581f103e60aa451483bb07aa49d41b685950b7a1b840c540a986920e6409c81db0906131c24e849b260e0c5c00a80a9135e0f541dd88e68153076c1a48483098e127c1cc81390022462c10182c7056e02a418b80130246014c24d930704fa00541c484ad030618ac31981890a8e09144738211100a038457882ef05e204fc38991ab02c506261c48123030618cc31582c7056e0bbc578818905e22014135871301c208443da813f0a4a058a0c1c2c7056e0c5c00b80150306151c11e88a515e206261778189129e04fc9bf898e83130bbc09282eb0e22)))) (q (q (ReplayFast.packedGroup 6 0x33d458a83bf068a015c02e803d15790bee003808c85eb229449b42d98a0e0b62178c0a10a0e44a48e142db9c3e043c79142d98cca1492158c09310020acc1a28df901f6063c70281d71b9e11dc5d086c321ae1c9c15842b385660ad60088800856737ec4009287215a03ec90e837e85630eec6fe42af859e47c2156c96b12d22582154c56d04910a562418345288d03c614a856501e2159400e82a505b24472152c5e70bca22a214ac56521ed0a4e1c790f48097063c02542878b46123c900421588ee044410a935484db024c08792b11c4109860d28af9262101ee2fa807a849f141c3359244846716dc99092891e5108be4578977071e05aa116c12d0bba0a8a115c4772851089e5de8b6483e3076c4aa41ef85a618e20ecd1c70ee20fe20dcc7d5244208320dbc361208506ce1cd9439073d059e0f98248824b04940b38959115e0a1c18740ff87223532055c0ff23c902a62b280a88037006c6a2403b807602aa011c023060106be0db822a817f01ac05f416d8a320bd206ec1fb104503164c780c5131a06bc06e896d132600e48ec88b281bb031445980dd12da26344c781af132605b415b816882db46c40f0892c81bb25b4062898f035e264c32f8087116644e406e91d31259037604380dd035e264c4c788b3018a26343058cc91259037604380c5131a263c496816d116503160d7899300f600e44b691c70e1e1f0438a87430d520afc1f988b301ba06cc4c7865f103206e44c39217018a141c5ba90f519622ae404584ed216a124486d85d30b52176430841b980f600e40d7899312da0afc45980dd036609cc4be8817072e06e426289df22ae32bc43c85470b12212c0c4815d0aba0d7c4c541b992fa0ecc4c481af132601ec01c896d238e1c3489788b3036609cc4c7865f13221b042ca857b125a14243ea825d038e258c1638a2881bb06e406e88b2837306bc4c9807b007225b48e3870d081a262c06d89890366263c32f89910d8216542bd814712c60974284892c81bb06bc4c9807b007225f44b691c70e2a1d0c206898b036609cc4c788170cea064ca2b926901ba261c0be845b20660d4c35641b3836625f4a2b816e836706bc4c9807b007225b48e387150e860afc0b788b30b36263c32f8987242e03148d28b7526e632c404584ed21b505be4c8807b007225f40d78993102e06cc4b691c70e2a1c2c0b78987076610e421d864302fa06041c1838506a60ca41fc898b0d360c440dc84ad06a106e64b68991131215ec1fd8547078905be1b8896d035e264c4c788191166485c0b741b380f600e44be81af1326263c40c8389072e22cc4c3896d02df0284283865f05be471c8d2937312e61e7438a870d096212bc275808b0e860ddc85a868f0ba61e3c2ec857901a901ee4b688b300f624fa0b0c397243901ee4c7892d0a120b7c0d8897d035e264c32f881705a601ec4b185dd05761e140b7870d03be03542cc8577010e025c04a8803018a254c1d981b280f70b4c09d8161102e04ec49290a709860b4c4c7892d0a1207d4a2c807b1e4a1754468821d0d02254c0ee8307052226420d9c585131106be49f819f85aa0bf4a22419b823a13720b1c11101f5031e89c925104f622f491a401582c6004400a8343018e31ec2e783bb266600f424491590b3604740fa83ab03f601d40cd91370a1a0e5c5be89a510ba3a0a0cdc01d195e0e1c0ec910101b9031e0b1801118f6058c0088015018e21e41cb85cf06860eec216812324de00e40c4809301f616f419c82b702ae2a3406240c782c6004400a85cf068631ec06383bb26660c4c1c490a9003a048c8ac859b033e163407e8403127e2a7454c885d07c2066a0cfc1230312024c07d8d07127e2a7454c81110605066e83a938d2129058e00a84c518f6058ca3a912682c7456c0cd4015802a0044a3a80150022058c31f85c10ce242b409180ef131a25b449f8249056e50248d783371169058e00a801102c615b48568123033703bc49f4163802a048c41d85cd10aa161c2c688b50126156c0c440158b9e12241dd856d250e0c5c00a819b0b9e1594091854722b2067c3208163031243a445a81af1b2205a413682cd0b2506be2b2803911422a94205839f215a42120b1c123012603ec45a8c8f0be236442058039232a38041168162833f32bc8ac85d110e2162c0c488b50125066e2e78489062e00542b28123250e15b48ac926f10f249a401c93e1031205f415a85bc823b121c0cd8011033e063c871811d24de00e40d7812310f231ec0c4835c835f067c2b4811d835e066c26d82fd023906be0c78123270207f40c7848721c6220c149419f831e0e7c0cdc19b031e07f40ff80b5007248548568a7c8337121c0c793f1132e07f40ff8169007229f435792812159066604f81a90cda51344a7870d095a44bc90381dc832f2a2c45d894883170a243c641898aa224fa0c3c69b1879060e01d80331d2505de1488c7a82bb06a40ae416792b205ac1c5897682bb198c34b911082934c1c8c44139914e1eda08dc5ad2719040608882ac81df2b6c0cf86f881a705a48b78038818f150c1a6400d82aa24e400688be812737fc04980c72036034c9218d5681a7355c069901d012607d47c984cf018e406c23b8349068a075c807900305663daa069c1ff012703bc0c780ef03fa031c80d8e7f03ae3dac080900f01a6) (q (ReplayFast.packedGroup 6 0xcc525404b80963a4c00d90610b6e060c365869f1495014e0ad905e8097000c0ff90628007133c0258099204e014c832801b20c216dc36186d903ce000c1bd905e80a7133c23b80bb0db2079c0018053038902ee36184a08133012c23b81fb1d26060c8a14053a61a1b1a028d0270c16417a025c29700a23a4c04c80bb00a6012c82d92c721a9012e8328f2300963ff2029cf230176419404c8051052e014c82d90d5259608e49cb40538f6e1b243d88e930fca014a05dc099052e11dc00d853f20c23c8c01b80bb1ffa08ec4d382311ef2092c0e086c30d9e4cc470f40bb9e46014474980530176056482f40bb9e46006c83094990d961a9c13980d91126417204cc0511d263f1c14c805383f6409a028cf2300da463c365869f006643c482f404b85b61b4a015c439087619049e3401f9392243413a89c48037076c19481d700364e1c04c401b8056007c00d844f065212b40628c6506020e5c08a8aeb233623c48ce8b488037007c0158349031e006c0258e11209a40a423a87cd0e4a1b34250404b83b6024c015818f0036113c00f83290712012c02891f10ae2130448f84ad032e48a45688509096d014600d802b031e012c90681db01260ca40eb844f00a224dc135826f01f20b2a028c5710097113c00f81db09020ca40eb80930036017405d802b0692012c2b18a29098601444878ced02b209b471d82431f0d01462f981eb16f9012e24081db089e0ca4049801b00ba075c05d801f00560d2412083bf019e4b2c9c3913d009633d431c8b15027a478c51a845b030e0142025c56b04da33b2015c01f0022076c01580930652113c56181db0056024c194804b0902006c227801f024e075c4a58cf513b615c4514842b060d00ae194844f00562b0c029810d06521204263849b0036113c0eb81db270e09ac4a586e1042205fc8fb8149145210ac1138057855a2612015c053021a0ca402584810036113c0eb81db0562015c4a5817f23ee052451482b301f615ac01582151fed043600d8329003e049c0d8816919ea18e48c5920f250a30f202bc44f0652151c25682b312d6260c4a894190605014e1948481098e126c00d844f003e049c2a384ad15ee27d4a088cf5123e014c15980571305014e4fa8ac280370ca40eb844f03b6014c9c3801b0b2a024a00dc1db0652075c02993870036113c2a384ad035a1654086922316c60c0c563410d889e0ca400d8d3b03b6113c00f84ad0652006c0eb8053270e165415b83890a8e031491181a7128e2962029c05300360adc00f83890652113c2a384ad18ca06b491a8185281218dc2d78b0480a7006c15b801f07120ca422781db095a024c08f8aa7116e1c4c3da86d1125d006e19484810036075c0ed82690219007e227801f045e485419481db018e0c2200fc01d003d00960bd86e90241007e02980250652120400d801f03ae076c0fd88c10ff204361948099845e113c2ca4053804a0ca424081db09e2075c00d827d114a014c22782ef15860ca42278547095a0acc4c1896b00af0c0c4a84053804a0ca402982d30291014e1948481004a006c00f81d700a6026414a83bb0626364445c805701a30074068409983f60092029c02503f60ca42408a230e450096012809903ae0514194844f03b61204092830f00a62c543a34053a43a01741a5832b01de23440298a87021a02ea092c44f018a026490e81db071a03ba04cc09900ba0ca422781db0902075c05d8563024a130c9c04125889e0094092848103b60ca402e809903ae02ec2ca8d150ace50ec2278b1b02cb0454062412583ea051205dcc3719ae0bd204cc025089e076c02980c4804b051400f832909020eec14a805d007a07c40b28099248633d458a921d010e113c0ed81d705fa015c0be8025076e02ec85f810d024905960b2801f06520eec14a805d028a00f4488844f02d507c600f832907760a5402e8145007a244422781db012605940b5d21d18c905960a28099807a007c04c4145889e076c010c169018a034c01c85bd022a228200fc01f045e0084194844f03b612040a281d703e2130a0a2c145089e08bc19481db06c6031422880ee828b113c117832903b6075c1a88594803f0ca400f81d7045e113c0ed83511585007e194801f0cee0ca400f814902d60084240804b260e075c13e822f089e076c32a8145046a25fc56191e3114a08740bf801b062e0c1c0b2842a860f384411383071ee50c5e0098316846b08bc227816b06524904561401f803e00842408329260e075c13e822f089e076c2b8835d0caa17ac11a82f486bb113c117857106521a9424081d704fa00840ed8937114a42bc2d9422f83b60ac4049844f01f605be08880c482d70ca422781db09021274263816b064e08bc0498c6503b60ca411782b1089e024c0b1816e845f0ca4240849d02d6113c0ed802106c6075c23381f18a7e22941ae416b8652006441b81f1052a0c6422781db095a05ac1588a8f012603ec088921682d705ac11788af12ee141c0508cb10fb21cfc4ac87b30a4a196c21c435d8ac624da1a8c43908761904719433998962d7a194c56d06510cde1698202865b0b446de42b383b60aca194c4c515210c3e22780c485670acc0b18092861303bc0624243805a090a183cd37102a49dc81743038afa117c98a9310860323c45a4919b26e60e5c57542fd82d2) (ReplayFast.packedGroup 6 0x16d40078af1285e488c2c58509013e19ac0d586eb0d5645443ea8137017201b40238029098a1b8c583810d0f061ecc8f992930dba04c49b4410d9602005c06288e310ee2c0c2da800f15e250bc911858b025a1cfc3b78cb115f60c9c9db818b24b60e842048038801f142404f82e503564e4408691a7107e09a43c1878d00b2016c89791510faa133c036800f290204ac42c400f85120804998800f0da904ae04f812a817f041405f8200802f2c042da82cb02062c0c28488e3013e2c0433585b5035621dc0dc822f07360e7c00b81b3086a348c9b782b31a2506e609685b51606238c58081ab109a267c57d822f073e17d40d9cb01009610fc43280a9195a03de07b83270ea904b618c812d037206cc1cd822e8373238c43b8b01160616d409681030372005e00b915b195906e604f81ab272204348d3883f04d21e0c024846b092244bc37e821722a104b618c8b030a12238c04f82e5160216d40d58877018a04b401c818b272204348d382690f06016402d912f22a21f5436e839d107204c4100418b9602488ca17858b038104b6062831911c6027c5808b030cd616d40d58877025a488ca17858b2482496c55b8aff190e04bc0c5412d8a12027c17281ab272204348d382690f06016c044912f22a21f542678839040204ae096812b037106ce1b888e3013e2c0458181030366043441f826900520aaa0d9c22f073e040c2da8b031602012c47181b30b360a94158843e854b142404f866b103e348c9b782a51a2506ce081803911c6027c1728b01160619ac2da81ab10ee32b407b81b30eaa2adc57f8865190e04bc40f8d230f0608040148049011203ae075867c845f2c0c51f85b51602238c165822f15e22bec8ad8cad002e00e4166831910ce048a166c509013e19ac0d58cb123d2103c3d642cb960628fc28488e3013e040c0d58877272204348d3883f04d20ace3c1846b225e1bf48a887d50926011c10bc4cf00da00a4030867d0d1e1a4c36c878f057a085c4b8422f95e2456c1178cac8563060c6a442ad859a1f72153c2d5003b00742b2819b0c4d00762b28671003a188a152c46b16f50a3619c8a7482830b1c0a0426184f6098213ec28d108509b60cd820284d7076c158425585c20a9a06bc03101ad094e3018442817f00c405f402585ca094c12a802484d30e4416b8d4084c7063c548410d872244fca2d404b831e04341cf811d2562012a128c895158231ba121c95b0a22428c2d59094810323fc13d8080846b006c0ee4141919a24940a0404d809a03ea118c2e5013e07e2117c0f72396149a115c43d0189089e6e3893d1e6507fe01b813c803b007415240c9803a03220fbc01d11a107c600e86348383007420841b7803a114a03ec01d00f906be00e84c2835b007456441a7803a0eba0cbc01d0b21065600e8994831b00748ba4187803a42fa0c2c01d0bd9060e00e8c9682d700742994165803a18b20a4c01d100503ce00e80f282830074233413da52a4b0206ccf551d62055c84b40d385c2036202fc0d31c22017c70c81650139017e0b58e091c2207fc70b814100ba11c409e9287013a0d0c70983bb1742382c02f8e0f0d860f246fa90d70d1605220b5c1ff05a2385a0b2c14104c601720a4c1d51ba1050609e92b10022382209ecb1b027a006c70c8149013a1edc36581411c25052608e8e17027a006c70c835724860d14708809d0f6e1b241fe87b11c1e07d42e58de50c9a384a09ec14903ea01747068b1b027a36720a4cb1b0292047470b41499bae3834267805d08e2146c27987af0d9a2e8404e413d867a047401980871c2e02cc09e8cdf0d96001c34f808c828b00b405982fb11c904f623892df222e367202fc05d013a00dc9aa86c521a61b2c3b5847700be4ac470c8e090912051470690e3027a38420a2c05d04e63844113842f0b5a0fb20a0d1cd1b3904f61a4834300ba382c2d6932e824f11ac01487a080af015c48a405d813a0174043814480bb3a3402e809d2096170c2868e15022219fc062405d813a04f47fa819b20aa38548258111018a4554016903920a24cec640805d2432415a02ed051024e4ac4816904b007a40e402e8489077605c4823814119ee40d41f883c9169d051627d82e8827b38541398123013a04e608780c4824f049c82a811d0b85049e0938e151eea011c23b802d03821b2c34a904b101a0272093ce15024e07d423b8e15005a070436391090d961a5436181270b8640fc7cb90d91c2a07547fa813920722b1488a838f00c60454825413983aa3fd470a850d0cfe05948254127a07e0c94746405180a206da061d2b11d46396406181111b49030e72c80c31d5206546d240c39cb2049c0618e92824f369409381111d45049e94f847100363a9a061c0c307763a82092c09f03c60a8c37582510fa9047e99081bd0b6e00cc74b410d831e42b207ec69122fd03e623d813881cb11ec115400f81c6039400740d9825a05ea05dd2b10005014e07e81ae80a3250c0c6400380063e640fa81f3017641645d3829700a23a4c06c8053204d0366025906300063e640fa8e93231e1b2438481f30586409a028c0031f3207cc025805120c502ee025906300063e640fa8e930452417a04cc2ed0e221f2c81b404b800607dc7cc40038006418c02581fd204d012e0019063009607fc749404b8096419460686cb0d3e))) (q (q (ReplayFast.packedGroup 6 0x78407f878125261b44084894c801f2a7454f80531372275c486801f001e04541f0884d139e489c1094053819a0adc02940cd950a2a740d58a9f004611748da87150d5228bc0f08781022a2532029ca2f153a06ac54f8023000a26941398a850276486c55180c50d8224cc54885a1002a064c2c68437055a0ed4029400f953e008c54e8827001e26e2065c85d01ba46e2012c5090f061e1c3c6912f21821ed438b87d50f021b44291812705e50016a398783225e1e243c6850923464de43358cc9109a45443ea80290dba0a6c14e8231000a009408385a304fe1bdc99840a58cd6142436891a70962168c00284cb09ee1e9436c86cf014a079c00380a30c420482052c20d041602940e64085895e141458740278f9249b2011c8d3224e2a145c1838f07122a4454b83b3004651b4531402395222e0c55080111546275401c9195071e2a5c1d98a99238e1c443e5857b0e1a098c16f8023209a07ec06c40238a3614541454011887a00442b885650d82008c0138851002215942b88547087a4d7c2fc8039002e031454c89bf01d22d9c47c89eb1695008e008857115210046008811d07890046339861f0bca179c008816b0a390046339879b030205fc90a8131072e187c2f285e70c4e49641578c9b22da19e421e81fb03e6033401183c5002204cc1bc81dd0286045c1e040238ce61e6c0c0817f02fa485421e935f05de189c15b916d07120f6c199833500460de40d6808520220c54065848a819b0754066813707b60cd463881d2826f2ce409940cd819a12a4099c3c105fe0e1a098c6730c3e189c15b9259087a48549af85f90732009c0c183c500220d0c18881f1035a071c0ea81d1126e024c01c8017018a23745758131169104960258824804b142404f82e5004a0492036c06d061a181491789b0809b03ec020804d0b563d4a098d21f13d504b61c786de816f42d49c481a3271a4cdc95a92bf014215ec864944b016d04ae3028037074e112c312412984f6031208bc2391139020604093d6821b0a149c3410988d6016c46d40ed84f60f8c07489bf24ce44ac92640b1816248ba075c0b5229102e60ac82e6813706c491d4061813e026c0f2400180020182053c19502c901ae5b384ab11f100869588df70042047470240218172380c23b806b1bf64ac46fb80211baa03ac6cd809301da122407d817107762e846fc8dfd0fd61b0c17b84910792146436c90d717820c8c345831d0a6a14c400380a703c903b604980b91c0611dc2748e071846169c95040eb804237548c786cb0d3e380401880fa817301ac15a8dfa804307cc0fa802080d702e40f9806a817302e46cd81fb00d502e69588df7023a38146ea84cf017209ac7038c23237d02e69588df7023a38146ea84cf1836380a018c15700624af2035c0fb1c024ac46fb811d1c0a017c305806b1c0609ac31380b906ae2a8a05cc05f1c0e4ac46fb811d1c0a11cc3138e0102b2182c6cd81690062278c46d81671ba901ae02f8e0102b24ac46fb811d1c0a182c28d8039016a2da2010c123004100be1ac8e1c802f2bc400b807b10a2005c03d935f007201ac582802f0ebe1ed43a090c1160619940ce85f911c62bec37980a1206651a405b84cd237d00be0358b05160619940178afd017203a41f18103002e01ec9af8039033a15ec43b88e3194e499c1d080eb09f22bfc09783a315e2214457d86f3031e0284283831b01da04244d183f5054504266b083f11a4103b628380a10cca0d4c9a2913705e2268c64684b105ca35b48b18bfe81d7005c03d817d23ed02e600b822b00f72bc400b80b9007201ec0358b05005e2bf407488e303462c0c583865d0af6005c90e8389072e2bec0508507150a005c0d888e305922b5c17085dd04ba0a8c3518129106a02da05ccaf116062a140c78b0700d62c1401793bf018a466c05c8a3f005e2bf4074819d0cba15ec47182e5013e14241168ad7058e03ac1518209025e09e457f8147156d03ae2ff85fd209102e60178afd018a03a4035919b033a2c1432e857b11c635b451f809f0a1208b456b82c7209a02e4300909681731424471809f005e2bf406280e923360674582865d0af6001415180d503c60a7c3b086b7029e05443eb86eb194e045c2a587a3024101ae57884c502ee2a12017caf100d6005c87483a124820c641d98afb005e00e447180db004e2bfc58393fb0ee61d046588b02805f01ac00b921d03622bc40178d01078901ae00b887711c62adc51f809f01d6052c2fa935f00f62c1c0d180e715e20ecc57d86f304e2142c0768b050b2a15f410781c901b604ac57f86a30bb602dc05c817500d600a4084936881db005c93780eb9606005c075881d0de503ae0758017004e2bc2075c03901d6162c00b93bb150903ae00b8b05025a2adc2be8271160e28fc28482e3002e176c18581e3218203ac0868af081d7238c05082e310ee06740978293016e07e41448029011203b4075412d81b62bfa095c01701b62bfc5818ab705c649bc9af8b05160e09c42be85db01aa2bc4283810d87662bea084c13102662b5c20d8afe802f28fc2da8b0311c62c040d5887705ca027c00b80c5001e04ac355810d017204240fc412b9602005c06288e310ee2c0c2da800f15e250bc911812d00961e343a2914d19622bec1588327031610fa086cb01002e031447188771606) (ReplayFast.packedGroup 6 0x6600c806a803f005c00c88f916ce42f40cc40198252005a008c389069e3194193838c801f005c00780810189003e00780190022296a00cc06d000a003c0928018801f01b403d8a55034a295c33682df118e022400791c7057e103409781d902be1c4438a870d02ba31fc17c806f01161ad4354870b003e09ec524802922f60a4c024401f881a176c09780f907ed003e0368a5914ae231c002866d04f600e451182d3010e026c0078a390576268400f8a5081130224529800503de00e2044ca5301b6471c388875d011229444df836f24cd02260368a5880330064532407b81120062036ca49098a05dc002401980f601b45344013802600640f484fe8113067c002407b80da291c03d8a67072220a4040893480f7001403688c9085a0492036c8c714b2295c03685f900f501b61c8806d10520312036c5f500da270c4dd89c1072220a44858081a77e0012036ca5723b2005a024ca510766293a01bc1db024600dc0ed8349061200140ed801b090600dc1a48345009213140f981fb03ae0b4c12282d5031e01642ca824b021a08840d784c900da0d446328081011206341af891b121102265468bc901664bc46e9812d1c5501b6062828d02e62a3202dc979124626dc4b4896680b3024c0108053810a0312024c1db0036007201bc01b03b6012400e80231aba339401b8b2d0ce20a9c1678c510cb100de091803700a602142fc80050046084402d801c80a7008c108801d024600dc0248021000a0d5c1539309058e2cb4177805702262a340f981fd0082372c0368db4806f075c02c8e411b8a00dc00283571b52076c00e802302ce07f41088ddf00a638fa02cc04903b6048c00e80230422016400282a700b74c24163805680b3008c1088093003a043c01681fb03fa07cc0208edf00b23d52024c1d7052a076c091801d004607f40f9821103f642a40029309058e0b5402b8a8d051a06f436186cf0112024c5e4805b008201246e24089810a00845198113049636cc4618dbe810b04540b1405b83b600740fd90a9004608440f981d700b6377c72080531b51016e0ed8093024604e202cc0491cb9014e23d81c50d961a7c36186d903fe27dc8a28c7d257a17a42fd860305ca14244b4926d029a054c04f87030e021bfc0bd86e702f203843ea857704de096c55a404988f6071436391090d961a7c36186d9027a05cc63e92bd25ea02c2014c0af0402041405e8424804b09040024023848a001200ec2490009003e20281b1036e4a1490e832f066a0e62002ca85003a2a7c33688d3004a003c548800500224bfca2688bb04ea09f40c8401d801e00e438a80290092009400e88bb15421c4c3da87430e221d7438688d3153e008c0818a9103520b7c4238053152e0cfc0508b75134232c416c805b00b213b427580890632124425680bf01da0d3c1a68a991a0204fa029c005152200740128103153e00a445d8aa10e221f2c38682630cda008c16f839707662a6453189bf0af6519c0b6908880930014008800f23290076002801115462a7c011802502062a440029457003a2a5a012c025154203148b28004804b009454f8029004619a40078a9105be234c00280111532465401c83b301b646dc54b8a9b0e1a141c2ed840d02ba2ae42ce80d4805300140088aa2804b00140088aa3018a003c01c800515222a7c011857b0cd20b7c46982bf238e1c543868713108e1d0c3da946d072e2a5c050850716ea268416c80d509da13ac04485d70bb61afa007ca91000a0584007401f83520bcc38887cb0eba1ad41f180e922f6519c1309267249a012402d84af06420d04876400f800a00445518a97001e2a84331801f0296234c0d482df01422a7c0118b751342513438a870d0e261aa43a187b50526470c65882d9005201244098b9f09221a6486b83230af605b44df401d8b362a44002801d04e6210c0c4401f856e0014008801f1349007646992ff26e6211c00e80c4803f026c002401d8142141c33681a905be1c5438687130d521d0c3da829306ee51a402c849109da13ac5f784b50bae1e6406a90d70afe0c8a007d26f000b234c54f8023153a2a14007801d154220a40028811010e025c04a801f124e03cc8834005803a2a840128a9f00462a1454e8829000a2504517801f0072031454b8a9102b6117407b8400803f19ac284809f01fe1e7413486a90b5a1ee44274005803e2a1454f8023153a1f6c6bd81ab000a26e200fc01d1542003c2fc8a85153e008c54e801f145d00760078a85153e2a74025801d01e20292012ca9106e20e6c00785f9150a2a740d58a9f004602140a580b501e2000c5508053004a093c2818cfc810b003c5428a9f153a012c042801d014b02a415b89411af5021654f80230a0e003c2fc8a85153a06ac55080530bc6194c56887830f0e1e343c48277095e44bc3da8717145e00e44f380a480a72a7454f8023150a2a841b8839b014206ac02992970fb209dc18c8a7124821002029c4ad0b5a06ec3d34025814219ac3ce82690b5a411200fc1ab0cd6453466480851af61f6c3c187870f12009415c8277225e1ed4052400f950a2a7454f800f23b22a8a007c053003e003a029ca85153a2a7c33589b913ae07848ca944c803f007c1398122803f2a1454f8023153a032c3ed400f801e28bc54f8a8525fe1c4c3da87150d52008c54e866b249e)) (q (ReplayFast.packedGroup 6 0x37bc2198dc8803b004c006819b003a37c46d7801908e2017c28f8dca803b00140098019048e0074019800d0b6e1b24384847100be45bc18f803904da0a5c5d38dc1086637a200ec019001a16dc363910908e2017c6d5860b21c200746d1403980260b0c30583bb11f5007602f8d9522de0a04448826c801b00640cd801d001a00dc75c805d2142056c174400d806e006400e805d005a06f436384770d961a9c01c82bd0d3e05a4027805102220032028c037072a3d62027c47700ba42547d58f53114208a43058281112241ea01cceaf1d6a153c730401d803a00640cd85a505d1007600e8019000a0a3c0b480c506d600e200ec00500260064123854708e209cc04e893d03aa05a4027801d092a00e4799815b1ca9007604e92df0d861b3c01681d500a200740e58ecd04523b1a00ec005005a02740288013048e151c2388273127a4b7c36290d3009a1b1c88486c90e121b0c86c81d504da077c06f83591d8e3cf444f860b02b6007462e40519cae497472f404fa5be1b14869809d009a1b1c88486c90e121b0c3678471005a030c53e8ec91e920af404781cb113e182c00ed24f058900660fd8019000a08fc01b801d0032001411f8037033642a40e186c90f621b2c0278051008247347234051800a08fc01b819b2152070c36487b10032013c028834700b632a471d405b802637b2028c0131b6e37142d3929a809f004c6d88d99195236a200ecdc91b5a392c1a38e428033001411f8037033642a40e186cb0d4e004c00e801921363fa45578f5e80330074002823f006e066c85481c30d8a434c36586950d4e075400c8f8f0082109c84f4019a152004c00c81011d623f8c06092b9212d0076002823f006e004c00e8051009e4274056804080a30074002823f006e066c85481c30d961a9c028805b018204ac3f4909480b71b243d880370c9a3d62028c03700263bbc0958fe6803b001411f8037033642a40e186c30d9e0adc0ea828f04e600740208017018a04447c58a810132509200ec00503aa08fc01b819b2152070c36186ed0d961a5436290d300a2019c00e869f056e0a3c139805b269a005c06281a505d6041438a800f00ae034c034405b800a08fc01b819b03861b1486986cb0d2a1b0c37690d701ca0adc0ea8285051e0a441398017018a069417587110d6a016c12688871d8a3b241a18070803b00740208eb3084e39ba00ec01d25ca04ac756406985a600e2033c005047e00dc0cd90a903861b1486981d50026013c033810102563f7a033ceed110e3af2028c005047e00dc0cd90a903861b1486986cb0d3e0394026806700a23abc0568e6080cf004c0a28e7480b7010408c852f01ce038c10c4059840e0a82028c005047e00dc0cd90a903861b2c34f80e5056e0a3c19e80b314c2448c9a1886b018a01a41f988cb0d921ec436186ed0a5e434436b80e723820952026c51b1a56111c978404b86860f2a018ce61064a3d7a013cddd0186370c0188e34803b39344438e5c80333b3c4438f548027001400e804b03ea00f4013828503aa08ec00c8013009a02541e08075019e151480887ef015644f2026c01d062200dc286914900ee0f04965862f2866486c32581a68027006400e90e308aa013405a80eb25f6004c11b404d8032066c11d800f009a0f04965809b073e42b4028404d803a00640fa90e308aa066c01b823b01ca06fc36186d904e614348a492fb00ce08dc14b805900b6013202cc0591f5e3eb42aa8f9480b725c48a98f41210238c4080907e80b325c48a9907c80a301445964057813e028c046404b8032009c13681df003a08ec142828f05220754139800f00960f04965862f03d207ac02688c10622029c06493aa809b2ca400b924f11d5012e00e8019174e139404182250446288c02588c10622404403e84f500fe0cc40c380ab072e00e463288a08097288c11d83c1268a0eb401c80c516562c8c1f188a0804f007408e80270032012c0918595003a00dc0ee821d039e01340db856700be017460e809c809b007401b81dd04ca0924244819704ce073c10f8123009a00f40fb808b00dd0136124820309be138c32285710ced012e00e803718f500660fe801d006e08e411e85cf0246009c00c8594804f048c02c401983f6007401b823903ba08f416982d5058e03940df86cb004e0b740e88265039e088410f8239024600dc11e85cf04220c44189804b032e01bc00c8d0107720d940c24019824603bc1b18018804f08e4091800f03f642a416982d5058e07cc00e803703ba08f407281bf0d961a7c0e3821100ae2ca4596833917922a34284830d2206009c95e404b8b9e016c026825101ae090a00ec01d000900fe7948ec3266236f200ec01d04760f1200ec0050112007400d82330d961a5411a8081007e0284036821f039e025c0fb8a6b009501b601d92d5069a28cc01092b100da42d47fd40a181120aa204bc089010200fc00e823504ce15cc1328149032e02540f6407f80fe05045a340818112007400d8005010208d496a834d024600742b8809725622cb403d88aa8103022400e801b0ae2022410e8123012e02042b5409780be027402e8c1d1fdd022e0da864e81130f1411e800481034ac403dc06d004238840898dbc80df099c0a4406d8b8e506a024c0491d3501ae0188fa2809304ac74a40299b3e36f471483471c45) (ReplayFast.packedGroup 6 0x68007000600dc969800d00020084009801b2562379c7148e210b564a6a001c003031e00340ee801307960022001c00d03ba00040098009000a047c36186cb21b21b6c00180fd06e20de49578e27005e367a001c005023e1b2c36d8001255e389c6cf80031c49001600681dd00260024254805503a6012c0158009001a0774009804b004a07cc00290a9037a1b2c34f8123000200840058177018d002e000802680130024969811f0d961b6c957800d000200847108e1b02363892004c00d0026009409180010042001416982d5001e00241c48015003d0026006800502460004010834f02ee4e02001c33d00050006000800d002607f40124007800a004c0fd824080030034000800702460312003c085179d00060068007001200b40de86cb0d4e1a540004009810a043c0494007800e00240068013004608d40eb92b11e5100260068123006e014c7a94007800e0034091802d037a1b2c36d92ad001201ec0624009801a004c01281fb001a048c00480c5010a3d42004c477001a004c00480fb024600b40de86c521a61b2c34a86c321ae08a40058495018a02147768f3127124cbc07a88570069002e00680fb005a004c0118235037a1b2c34a8f3b18ae012c0084009801a048c54680c4800f4ac40038009001a004c011823503ae3ca2004c00d0026009401b8f4b03f6005a003c02d001a03ec1438477002606f436290d30d961a7c34a86c30dda009415b804d1e8e03bc7758c3f120e16b42f0947d00c6001c00580090086011490082830702086c28c844703524a34312822d0121005e01681bd0d8a434c02680308023395479982291e5d00369588005033600340088e2703aa3dfc0ed802d284e0714361828f002e07ec0fa8fa10336004c7e789f31c4e41b436781cb040a081c14c933104b21bb4023802d19f63cac12380c10436112c2268537290215c406282710215005e006819b0022389c0ed802d284e07143658e990d4e004c7e78f2b01824ae48344011a562003400b8e23000a00340088017003236f411f805f0026379c1be81591c3a0b9c8668dd88033004c1ad4017a5620014147801902de004c00b8019002200348148fc903ea3e6c05c90668033003400b809d000a004c0ed8f2918563b9c008803b26aa1b2438486c30dda1b3c36c828f03aa00fc761825704b2072c0fa8ed71e4e0b9c2678299194a081c102860b07e6054425182c10a6e0a8a00bc1fb00234ac400b800d1b3e36f40098de70182004402f815521cd005e00c8273001a001401d93550d861b3c86c86cb0db6004400982470a8e076c0ea80170022003400e801320563f2c8a78432803b003401d8a7f26a90066139800d000a00ec9aa86c30d9e436436586db0022004c123854703b6075400b86c90e123a1c1368e952306182c1be82c311223a4200bc477002602747738e531e52019400c833d002e24f476b80df1e3e0d6479083791231004600892b1000a08fc0ed801d001a00ec9aa86c30dda004c4678fcd20de4d2c0ed800d000a08fc83780131f9a07547be8e9726aa1b2c34f8477051e066c0f98337001e3e7c1778057027a180c02c401d801a3ca43ab8e608023001400e8011047e003401d93550d961b6c8c28028803b00440028285058e0cec14781f303360cdc177800f03aa08fc006803b26aa1b2c36d869f0d861bb400992ad009200cc1a38fcb1ef600749a5403380d641aa00ec05708ee004c1a38fcb1f3a14bc9a6825904ae04f495e820704a608b200cc1cb255a3b0a008c005047e07cc006803b26aa1b2c36d86c72212004200bc03b0176452c19e8e5280230cb402092ad1dae4bd4793400d8336075400c800d0022017c01b80050026091c00e80331c92390c23b80168067004c23880331be20e943ad403388e2004c25086c30db2005c6f68e2f00e607d46f0401789421b1c88480130c1643846e080391bd1004601b801900260014006801100ba07540cd8247003a005c7f4909b015a3d7a00bc02d006e004c9aa86c72212005c0198fe7015a3d62019c4770026182c8708f3f00723f5200ec489007a004c286807921c601d467a83bb01a24fac09a401788ee00dc0098fe11ea600e484a40118336075400c800d000a4b7c3658695002e0074009824709121b1486986a70d86435c36c8471005a0a3c1488033049a014479a804f02e200447a6405182220dd442d8f8c809f3bc47a0895d03ea3b82008c389006e438c1aa80108067066c0ea801925be1b2c34a8017003a004c2388fe31eaa00e484b401d813a3ddc213904c802f0074006800500324b7c36290d30d961a5436190d708e200b40ea828f04e6013400b824d02de004c12384890a8e11c40168087006605c40fa82271db2182c09e4033a5be1b2c3be86c30d9e11c40098ec91e923bac99881cb04be3174554860b04ae0c140d081510831005e00292df0d8a434c00e804d001a004c00c82470912151c36586950d86435c36c8471005a021c0ea82730066013c0b8857103ea005c13893df016e1e740308fa6809f004c8428fdb007305646b9403388e23d1c49e81711e610076006801903aa02740028013048e4b7c36290d30d961a5436186cf08e200b402682150912021c81d8f7302e2124c0e5801727be22b4259400d801a007400c8037033639248b88dad0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27814 : (runProg 6 (evenMask 217) (s27814,get4 s27814 0) p27814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h38 h68 h74 h82 h84 h86 h88 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s27814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4014 u38 38) u72 72) u102 102),(R Z7648 u110 110),(R u1 Z3 1)⟩,⟨(R u86 Z1122 86),(R Z5153 u36 36),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2343 u110 110),(R Z6082 u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3187,(R (R Z6825 u68 68) u110 110),Z3187,Z3187⟩⟩,⟨⟨(R u65 Z238 65),(R Z4546 u96 96),Z7817,(R u65 Z238 65)⟩,⟨(R Z1419 u20 20),(R Z5531 u26 26),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u113 Z2569 113),Z6290,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,(R Z6978 u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z557 79),(R Z4882 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,Z6566,Z2806,Z2806⟩,⟨Z3594,(R (R Z7113 u74 74) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z744 79),(R Z5017 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2025,(R Z5854 u120 120),Z2025,Z2025⟩,⟨(R u63 Z3031 63),(R Z6698 u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3756,(R Z7365 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4110 u120 120),(R Z7682 u110 110),(R u65 Z29 65)⟩,⟨Z1265,Z5183,Z1265,Z1265⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6120 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3225,(R (R Z6843 u68 68) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z309 15),Z4686,(R Z7849 u110 110),(R u15 Z309 15)⟩,⟨Z1464,(R (R (R Z5557 u26 26) u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2632 113),Z6406,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4918 u120 120),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1788 u36 36),(R (R (R Z5753 u36 36) u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2882 u24 24),(R Z6609 u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3637,(R Z7129 u74 74),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z762 15),Z5042,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R Z5968 u68 68),Z2083,Z2083⟩,⟨Z3079,(R Z6722 u68 68),Z3079,Z3079⟩,⟨Z3799,Z7451,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4378 u26 26) u96 96),Z7716,Z88⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z5458 u87 87) u96 96),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R u49 Z2509 49),(R Z6142 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R (R Z6877 u68 68) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4756 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5608 u36 36) u38 38) u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u84 Z2688 84),(R Z6473 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3467,(R Z7057 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z657 79),(R Z4971 u26 26),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,(R Z5785 u36 36),Z1817,Z1817⟩,⟨(R u113 Z2953 113),(R Z6640 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3684,(R Z7150 u74 74),Z3684,Z3684⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5099 u87 87) u120 120),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R Z6010 u68 68) u108 108),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110)⟩,⟨Z3108,(R (R Z6740 u68 68) u74 74),Z3108,Z3108⟩,⟨Z3847,Z7585,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4462,Z7751,(R (R Z165 u20 20) u36 36)⟩,⟨Z1369,(R Z5497 u87 87),Z1369,Z1369⟩,⟨(R u113 Z2534 113),(R Z6163 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R Z6898 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z512,(R (R Z4838 u72 72) u96 96),Z512,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5671 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z6534,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3536,(R Z7080 u74 74),Z3536,Z3536⟩⟩,⟨⟨(R Z718 u74 74),(R Z4992 u36 36),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1912,(R (R (R Z5811 u38 38) u102 102) u120 120),Z1912,Z1912⟩,⟨Z2998,(R (R Z6673 u108 108) u110 110),Z2998,Z2998⟩,⟨Z3722,(R Z7171 u74 74),Z3722,Z3722⟩⟩,⟨⟨Z1037,(R Z5127 u96 96),Z1037,Z1037⟩,⟨Z2249,Z6042,Z2249,Z2249⟩,⟨(R u63 Z3137 63),(R (R Z6789 u68 68) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z3881,(R Z7624 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4038 u72 72) u120 120),Z7660,(R u1 Z9 1)⟩,⟨Z1145,(R (R Z5157 u38 38) u102 102),Z1145,Z1145⟩,⟨Z2351,(R Z6088 u110 110),Z2351,Z2351⟩,⟨Z3196,(R Z6829 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z249,(R Z4582 u36 36),(R Z7825 u108 108),Z249⟩,⟨Z1424,(R (R Z5538 u26 26) u96 96),Z1424,Z1424⟩,⟨(R u113 Z2575 113),Z6311,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z6985,Z3325,Z3325⟩⟩,⟨⟨Z574,(R (R Z4901 u72 72) u120 120),Z574,Z574⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5727 u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2815 63),Z6579,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3602,(R Z7117 u74 74),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5023 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2030,(R Z5860 u120 120),Z2030,Z2030⟩,⟨(R u127 Z3049 127),Z6703,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3762,(R Z7389 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4138,(R Z7692 u108 108),(R u1 Z36 1)⟩,⟨Z1273,(R (R Z5419 u26 26) u87 87),Z1273,Z1273⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6128 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3229 u110 110),(R Z6847 u68 68),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4722 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1478,(R Z5573 u26 26),Z1478,Z1478⟩,⟨(R u113 Z2636 113),Z6418,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z7021,Z3397,Z3397⟩⟩,⟨⟨Z618,(R Z4953 u87 87),Z618,Z618⟩,⟨Z1797,(R (R (R (R Z5758 u36 36) u38 38) u102 102) u120 120),Z1797,Z1797⟩,⟨Z2912,(R Z6616 u110 110),Z2912,Z2912⟩,⟨Z3644,(R Z7134 u74 74),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z766 15),Z5047,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2107 u42 42),(R Z5983 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,(R (R Z6726 u68 68) u108 108),Z3086,Z3086⟩,⟨Z3813,Z7462,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4398 u26 26),(R (R Z7723 u108 108) u110 110),(R u1 Z92 1)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R (R (R Z5464 u36 36) u38 38) u87 87) u102 102),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u49 Z2515 49),(R Z6147 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R Z6881 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4812 u72 72) u87 87),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1532,(R (R Z5623 u38 38) u102 102),Z1532,Z1532⟩,⟨Z2700,Z6484,Z2700,Z2700⟩,⟨Z3493,(R Z7061 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z669,(R (R Z4976 u26 26) u120 120),Z669,Z669⟩,⟨Z1856,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1856,Z1856⟩,⟨Z2966,Z6647,Z2966,Z2966⟩,⟨Z3692,(R (R Z7154 u74 74) u110 110),Z3692,Z3692⟩⟩,⟨⟨Z934,(R (R Z5104 u26 26) u96 96),Z934,Z934⟩,⟨Z2191,(R (R Z6016 u68 68) u110 110),Z2191,Z2191⟩,⟨(R Z3118 u108 108),(R (R Z6745 u68 68) u74 74),(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨Z3858,(R Z7592 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4482,(R Z7764 u110 110),(R u1 Z195 1)⟩,⟨Z1388,(R Z5508 u87 87),Z1388,Z1388⟩,⟨Z2541,(R Z6168 u74 74),Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z6923,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4858 u72 72) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5679 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2753,Z6543,Z2753,Z2753⟩,⟨Z3542,(R Z7098 u74 74),Z3542,Z3542⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z5001,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R Z1919 u102 102),(R (R (R Z5815 u38 38) u102 102) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u106 Z3005 106),(R Z6679 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩,⟨Z3729,Z7332,Z3729,Z3729⟩⟩,⟨⟨(R u86 Z1057 86),(R Z5135 u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6059,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3153 127),(R Z6810 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z3885,Z7630,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R Z7669 u110 110),(R u65 Z19 65)⟩,⟨Z1235,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1235,Z1235⟩,⟨(R (R Z2369 u38 38) u42 42),Z6095,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3200,(R (R Z6834 u68 68) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4610 u38 38) u102 102) u120 120),(R (R Z7833 u108 108) u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨(R u84 Z1435 84),(R (R (R (R Z5542 u26 26) u36 36) u38 38) u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2597 49),(R Z6334 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,Z6993,Z3352,Z3352⟩⟩,⟨⟨Z580,Z4909,Z580,Z580⟩,⟨(R u106 Z1752 106),(R Z5738 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6587 u110 110),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3616,(R Z7121 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5027 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2050,Z5915,Z2050,Z2050⟩,⟨(R u127 Z3057 127),Z6708,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3767,Z7422,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4155 u38 38) u102 102),Z7696,(R u1 Z40 1)⟩,⟨Z1283,(R (R Z5425 u26 26) u87 87),Z1283,Z1283⟩,⟨Z2475,(R Z6132 u74 74),Z2475,Z2475⟩,⟨(R u63 Z3235 63),(R Z6861 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z364,(R (R Z4740 u72 72) u96 96),Z364,Z364⟩,⟨Z1496,(R Z5587 u96 96),Z1496,Z1496⟩,⟨Z2658,Z6440,Z2658,Z2658⟩,⟨Z3417,(R Z7029 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z630 15),(R Z4962 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1801,(R Z5763 u36 36),Z1801,Z1801⟩,⟨(R u49 Z2926 49),Z6623,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3651,(R (R Z7140 u74 74) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z788 79),Z5052,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2113 106),(R Z5994 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3093,(R Z6730 u68 68),Z3093,Z3093⟩,⟨Z3823,Z7567,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,(R Z7727 u110 110),(R u65 Z126 65)⟩,⟨Z1349,(R (R (R Z5475 u38 38) u87 87) u102 102),Z1349,Z1349⟩,⟨(R u113 Z2525 113),(R (R Z6152 u74 74) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z6890 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4816 u26 26) u36 36) u72 72),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1536,Z5648,Z1536,Z1536⟩,⟨(R u49 Z2718 49),Z6503,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3500,(R Z7067 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z681,(R Z4981 u36 36),Z681,Z681⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5803 u38 38) u102 102),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6658 u110 110),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3699,(R (R (R Z7163 u74 74) u108 108) u110 110),Z3699,Z3699⟩⟩,⟨⟨(R u84 Z952 84),(R Z5110 u26 26),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2230,(R Z6022 u68 68),Z2230,Z2230⟩,⟨(R Z3122 u108 108),(R Z6768 u68 68),(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨Z3864,Z7596,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4502 u120 120),Z7768,(R u1 Z211 1)⟩,⟨Z1393,(R (R (R Z5512 u26 26) u38 38) u102 102),Z1393,Z1393⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6251,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3291 127),(R Z6941 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1630 u24 24),(R (R (R (R Z5708 u36 36) u38 38) u96 96) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2775 u22 22),(R Z6554 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,(R Z7105 u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z730 15),(R Z5006 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨(R u106 Z3010 106),(R Z6683 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3735,Z7346,Z3735,Z3735⟩⟩,⟨⟨(R Z1075 u87 87),(R Z5140 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2300,Z6067,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R Z6816 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R Z3963 u120 120),(R Z7638 u108 108),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4087 u38 38) u102 102),(R (R Z7678 u108 108) u110 110),(R u65 Z24 65)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5167,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6107 u74 74),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3214,(R Z6838 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4636,(R (R Z7845 u108 108) u110 110),(R (R Z295 u72 72) u102 102)⟩,⟨Z1452,(R (R (R Z5553 u26 26) u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2621 113),Z6339,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z6999,Z3372,Z3372⟩⟩,⟨⟨Z588,Z4913,Z588,Z588⟩,⟨Z1765,(R Z5748 u96 96),Z1765,Z1765⟩,⟨Z2870,Z6595,Z2870,Z2870⟩,⟨Z3620,(R Z7125 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z758,Z5032,Z758,Z758⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z5955 u68 68),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨Z3068,(R Z6718 u68 68),Z3068,Z3068⟩,⟨Z3793,Z7446,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4370 u26 26),Z7709,(R u1 Z44 1)⟩,⟨Z1315,(R (R (R Z5445 u38 38) u87 87) u102 102),Z1315,Z1315⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6138 u74 74),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨(R u63 Z3242 63),(R (R Z6870 u68 68) u110 110),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4747 u72 72),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1503,(R Z5600 u96 96),Z1503,Z1503⟩,⟨Z2681,Z6451,Z2681,Z2681⟩,⟨Z3456,Z7034,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),(R Z4967 u26 26),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,(R Z5777 u36 36),Z1812,Z1812⟩,⟨(R u49 Z2932 49),(R Z6635 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3666,(R Z7145 u74 74),Z3666,Z3666⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5088 u26 26) u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2135,(R Z5999 u68 68),Z2135,Z2135⟩,⟨Z3097,(R (R Z6736 u68 68) u74 74),Z3097,Z3097⟩,⟨Z3831,Z7578,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z146,Z4438,Z7741,Z146⟩,⟨Z1356,(R (R (R Z5479 u38 38) u87 87) u102 102),Z1356,Z1356⟩,⟨(R u113 Z2529 113),(R Z6158 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R Z6894 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R (R Z4823 u26 26) u72 72) u120 120),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u86 Z1546 86),(R Z5655 u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2732 113),(R Z6519 u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R Z7073 u74 74),Z3517,Z3517⟩⟩,⟨⟨Z690,Z4987,Z690,Z690⟩,⟨(R Z1894 u38 38),(R (R Z5807 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2992,Z6663,Z2992,Z2992⟩,⟨Z3706,(R (R Z7167 u74 74) u110 110),Z3706,Z3706⟩⟩,⟨⟨(R u84 Z1005 84),Z5115,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z2238 u108 108),(R Z6030 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3126 63),(R Z6783 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨Z3874,Z7612,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z7798 u108 108),(R u65 Z227 65)⟩,⟨Z1404,(R (R Z5521 u26 26) u96 96),Z1404,Z1404⟩,⟨(R u49 Z2549 49),(R Z6278 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,Z6971,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5716 u36 36) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6559,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3582,(R Z7109 u74 74),Z3582,Z3582⟩⟩,⟨⟨(R u15 Z739 15),(R Z5010 u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2004,(R Z5832 u120 120),Z2004,Z2004⟩,⟨(R u63 Z3019 63),(R Z6691 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3745,Z7355,Z3745,Z3745⟩⟩,⟨⟨(R u86 Z1111 86),(R (R (R Z5148 u36 36) u38 38) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2319,Z6075,Z2319,Z2319⟩,⟨Z3177,(R Z6820 u68 68),Z3177,Z3177⟩,⟨(R Z3998 u72 72),Z7642,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4018 u72 72),(R Z7655 u108 108),(R u1 Z4 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5154 u36 36) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2344 u110 110),(R Z6083 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3188,(R Z6826 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4554 u36 36) u38 38) u102 102),(R Z7818 u108 108),(R u65 Z239 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R (R Z5532 u26 26) u36 36) u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2570 113),Z6291,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3322,Z6979,Z3322,Z3322⟩⟩,⟨⟨Z565,(R Z4890 u72 72),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2808 63),Z6567,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3595,(R (R Z7114 u74 74) u110 110),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z745 79),(R Z5019 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2027,Z5855,Z2027,Z2027⟩,⟨(R u63 Z3036 63),(R Z6699 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3758,(R Z7372 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4114,(R Z7684 u110 110),(R u65 Z31 65)⟩,⟨Z1267,(R Z5191 u120 120),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6122 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3226 u110 110),(R (R Z6844 u68 68) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4698 u120 120),(R Z7850 u110 110),(R u15 Z314 15)⟩,⟨Z1465,(R (R (R Z5558 u26 26) u38 38) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2633 113),Z6407,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R Z7017 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4919,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R Z1789 u36 36),(R (R (R Z5755 u36 36) u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2883 u24 24),(R Z6610 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3639,(R Z7130 u74 74),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z763 15),Z5043,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2095,(R Z5970 u68 68),Z2095,Z2095⟩,⟨Z3080,(R Z6723 u68 68),Z3080,Z3080⟩,⟨Z3800,Z7452,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4382 u26 26) u36 36),Z7717,(R u1 Z89 1)⟩,⟨(R Z1336 u82 82),(R (R Z5460 u87 87) u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u49 Z2510 49),(R Z6143 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R (R Z6878 u68 68) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4757 u72 72) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5615 u36 36),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u84 Z2689 84),(R Z6474 u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3488,(R Z7058 u74 74),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z658 79),(R Z4973 u26 26),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1845,(R (R Z5790 u38 38) u102 102),Z1845,Z1845⟩,⟨(R u113 Z2956 113),Z6642,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3686,(R Z7151 u74 74),Z3686,Z3686⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z5100 u87 87),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R Z6011 u68 68) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3110,(R (R Z6741 u68 68) u74 74),Z3110,Z3110⟩,⟨Z3848,Z7586,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4470 u96 96),Z7752,(R (R Z166 u20 20) u36 36)⟩,⟨Z1371,(R Z5504 u87 87),Z1371,Z1371⟩,⟨(R u113 Z2536 113),(R Z6164 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z6899 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5675 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z6535,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3538,(R Z7081 u74 74),Z3538,Z3538⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z4993 u38 38) u102 102),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1913,(R (R Z5812 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u106 Z3001 106),(R (R Z6674 u108 108) u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3725,(R Z7172 u74 74),Z3725,Z3725⟩⟩,⟨⟨Z1038,(R Z5128 u36 36),Z1038,Z1038⟩,⟨Z2252,Z6043,Z2252,Z2252⟩,⟨(R u63 Z3140 63),(R Z6806 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z3882,(R Z7625 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4042 u72 72),(R Z7662 u108 108),(R u1 Z11 1)⟩,⟨(R Z1151 u24 24),(R (R Z5159 u38 38) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2352,Z6090,Z2352,Z2352⟩,⟨Z3197,(R Z6830 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z258,(R (R Z4598 u38 38) u102 102),(R Z7828 u110 110),Z258⟩,⟨(R u84 Z1428 84),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2593 u82 82),Z6318,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3326,(R Z6987 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z576,(R Z4906 u87 87),Z576,Z576⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5728 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),(R Z6582 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,(R Z7118 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5024 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2038,Z5865,Z2038,Z2038⟩,⟨(R u127 Z3050 127),Z6704,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3763,(R Z7391 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4142,(R Z7693 u110 110),(R u1 Z37 1)⟩,⟨Z1274,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6129 u74 74),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4733 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1490,(R (R Z5574 u26 26) u120 120),Z1490,Z1490⟩,⟨Z2645,Z6426,Z2645,Z2645⟩,⟨Z3399,(R Z7022 u108 108),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4955 u87 87) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1798,(R (R (R Z5759 u36 36) u38 38) u102 102),Z1798,Z1798⟩,⟨(R u49 Z2917 49),Z6618,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3645,(R Z7135 u74 74),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z767 15),Z5049,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2108 u42 42),(R Z5986 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,(R (R Z6727 u68 68) u110 110),Z3087,Z3087⟩,⟨Z3814,(R Z7480 u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4406 u26 26),(R Z7724 u108 108),(R u1 Z100 1)⟩,⟨Z1341,(R (R Z5469 u36 36) u87 87),Z1341,Z1341⟩,⟨(R u49 Z2518 49),(R Z6148 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R Z6882 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4813 u26 26) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1533,(R (R Z5624 u38 38) u102 102),Z1533,Z1533⟩,⟨(R u49 Z2705 49),Z6491,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,(R (R Z7063 u74 74) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z671,(R Z4977 u26 26),Z671,Z671⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5794 u38 38) u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2976,Z6651,Z2976,Z2976⟩,⟨Z3694,(R Z7155 u74 74),Z3694,Z3694⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5105 u26 26) u36 36),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2212,(R Z6018 u68 68),Z2212,Z2212⟩,⟨Z3119,(R (R Z6746 u68 68) u74 74),Z3119,Z3119⟩,⟨Z3860,(R Z7593 u110 110),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4490,(R Z7765 u110 110),(R u1 Z199 1)⟩,⟨Z1389,(R Z5509 u26 26),Z1389,Z1389⟩,⟨(R u49 Z2542 49),Z6242,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z6926,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R (R Z4859 u36 36) u38 38) u72 72) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1627 u24 24),Z5686,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2755,Z6546,Z2755,Z2755⟩,⟨Z3543,(R Z7100 u74 74),Z3543,Z3543⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z5002 u36 36) u96 96),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R Z1920 u102 102),(R (R Z5816 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3006,(R Z6680 u108 108),Z3006,Z3006⟩,⟨Z3730,(R Z7338 u108 108),Z3730,Z3730⟩⟩,⟨⟨(R u86 Z1058 86),Z5136,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2267 u36 36),Z6062,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3154 127),(R (R Z6813 u68 68) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z3886,Z7631,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4078 u96 96),(R Z7673 u108 108),(R u65 Z20 65)⟩,⟨Z1247,(R (R Z5163 u38 38) u102 102),Z1247,Z1247⟩,⟨(R (R Z2370 u38 38) u42 42),Z6098,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3201,(R (R Z6835 u68 68) u110 110),Z3201,Z3201⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4611 u38 38) u102 102) u120 120),(R Z7834 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨(R u84 Z1440 84),(R (R (R Z5548 u26 26) u36 36) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2598 49),(R Z6335 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3353,Z6994,Z3353,Z3353⟩⟩,⟨⟨Z581,(R Z4910 u96 96),Z581,Z581⟩,⟨(R u106 Z1753 106),(R Z5739 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2860,(R Z6588 u110 110),Z2860,Z2860⟩,⟨Z3617,(R Z7122 u74 74),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5028 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5935 u108 108),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z3061 127),Z6711,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3769,(R Z7429 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4174,(R Z7701 u110 110),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1285,(R (R Z5432 u87 87) u96 96),Z1285,Z1285⟩,⟨Z2477,(R Z6134 u74 74),Z2477,Z2477⟩,⟨(R u63 Z3238 63),(R (R Z6864 u68 68) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z366,(R (R (R Z4742 u38 38) u72 72) u102 102),Z366,Z366⟩,⟨Z1497,(R (R Z5589 u38 38) u102 102),Z1497,Z1497⟩,⟨(R (R Z2670 u20 20) u36 36),Z6445,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3418,(R Z7030 u108 108),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z631 15),(R Z4964 u87 87),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1808,(R Z5764 u36 36),Z1808,Z1808⟩,⟨(R u49 Z2927 49),Z6627,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3661,(R (R Z7141 u74 74) u110 110),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z791 79),Z5053,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2115 106),(R Z5995 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3094,(R (R Z6732 u68 68) u74 74),Z3094,Z3094⟩,⟨Z3826,Z7568,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4426 u96 96),(R Z7728 u110 110),(R u65 Z128 65)⟩,⟨Z1350,(R (R (R Z5476 u38 38) u87 87) u102 102),Z1350,Z1350⟩,⟨(R u113 Z2526 113),(R (R Z6154 u74 74) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R Z6891 u74 74),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z460,(R (R (R (R Z4817 u26 26) u38 38) u72 72) u102 102),Z460,Z460⟩,⟨(R u86 Z1543 86),(R Z5650 u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2719 49),Z6506,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,(R Z7070 u74 74),Z3501,Z3501⟩⟩,⟨⟨Z682,(R (R Z4982 u38 38) u102 102),Z682,Z682⟩,⟨Z1871,(R (R (R Z5804 u38 38) u102 102) u120 120),Z1871,Z1871⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6659 u110 110),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3701,(R (R Z7164 u74 74) u108 108),Z3701,Z3701⟩⟩,⟨⟨(R Z969 u87 87),(R Z5111 u26 26),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2231,(R Z6023 u68 68),Z2231,Z2231⟩,⟨(R Z3123 u108 108),(R (R Z6774 u68 68) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨Z3866,Z7604,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4506,(R Z7782 u108 108),(R u1 Z213 1)⟩,⟨Z1394,(R (R Z5518 u26 26) u120 120),Z1394,Z1394⟩,⟨(R u49 Z2546 49),Z6270,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),Z6960,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1631 u24 24),(R (R Z5713 u36 36) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6555 u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3575,(R Z7106 u74 74),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z731 15),(R Z5007 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,(R Z5829 u120 120),Z1978,Z1978⟩,⟨(R u106 Z3011 106),(R Z6686 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩,⟨Z3738,(R Z7348 u108 108),Z3738,Z3738⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z5144 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2301,Z6070,Z2301,Z2301⟩,⟨(R u127 Z3165 127),(R Z6817 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z3974 u72 72),(R Z7639 u110 110),(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R Z7679 u108 108),(R u65 Z25 65)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5168,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2401,(R Z6108 u74 74),Z2401,Z2401⟩,⟨Z3216,(R Z6839 u68 68),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z302 15),(R Z4638 u120 120),(R Z7846 u108 108),(R u15 Z302 15)⟩,⟨Z1455,(R (R (R Z5554 u26 26) u38 38) u102 102),Z1455,Z1455⟩,⟨(R u113 Z2622 113),Z6342,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,Z7000,Z3373,Z3373⟩⟩,⟨⟨Z590,Z4915,Z590,Z590⟩,⟨Z1782,(R (R Z5750 u96 96) u120 120),Z1782,Z1782⟩,⟨Z2871,Z6598,Z2871,Z2871⟩,⟨Z3632,(R Z7126 u74 74),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z759 15),(R Z5033 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R Z5958 u68 68) u74 74),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3071,(R Z6719 u68 68),Z3071,Z3071⟩,⟨Z3794,(R Z7448 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z4371 u26 26),(R Z7713 u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1318,(R (R Z5451 u87 87) u120 120),Z1318,Z1318⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6139 u74 74),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨(R u63 Z3244 63),(R (R (R Z6874 u68 68) u108 108) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z406,(R (R Z4748 u72 72) u120 120),Z406,Z406⟩,⟨Z1504,(R Z5604 u96 96),Z1504,Z1504⟩,⟨(R u84 Z2682 84),Z6454,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3460,Z7035,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4968 u26 26) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R Z5779 u36 36),Z1813,Z1813⟩,⟨(R u113 Z2943 113),(R Z6636 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3668,(R (R Z7147 u74 74) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5091 u87 87) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2170 106),(R Z6002 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3099,(R (R Z6737 u68 68) u74 74),Z3099,Z3099⟩,⟨Z3832,Z7579,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z152,Z4446,Z7748,Z152⟩,⟨Z1361,(R (R (R Z5480 u38 38) u87 87) u102 102),Z1361,Z1361⟩,⟨(R u113 Z2530 113),(R Z6159 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z6895 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4827 u72 72) u96 96),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1549 u96 96),(R (R Z5660 u96 96) u120 120),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2733 113),Z6522,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,(R Z7074 u74 74),Z3521,Z3521⟩⟩,⟨⟨Z691,(R Z4988 u120 120),Z691,Z691⟩,⟨(R Z1896 u38 38),(R (R (R Z5808 u38 38) u102 102) u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u106 Z2994 106),Z6667,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3716,(R (R Z7168 u74 74) u110 110),Z3716,Z3716⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z5116 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2240 u108 108),(R Z6031 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z6785 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3875,(R Z7613 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4530 u96 96),(R Z7809 u108 108),(R u65 Z232 65)⟩,⟨Z1413,(R (R (R Z5523 u26 26) u38 38) u102 102),Z1413,Z1413⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6280 u110 110),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3318,Z6972,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u86 Z2788 86),Z6561,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3585,(R Z7110 u74 74),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z741 15),(R Z5011 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2015,Z5833,Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R Z6692 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3746,(R Z7358 u110 110),Z3746,Z3746⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z5149 u36 36),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2338,Z6078,Z2338,Z2338⟩,⟨Z3182,(R Z6822 u68 68),Z3182,Z3182⟩,⟨(R Z4002 u72 72),Z7643,(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u72 72),(R Z7656 u110 110),(R u1 Z5 1)⟩,⟨Z1141,(R Z5155 u36 36),Z1141,Z1141⟩,⟨(R Z2345 u110 110),(R Z6086 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3194,(R Z6827 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z244,(R Z4574 u36 36),(R (R Z7823 u108 108) u110 110),Z244⟩,⟨(R u84 Z1422 84),(R (R (R (R Z5533 u26 26) u38 38) u96 96) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2572 113),Z6307,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,Z6981,Z3323,Z3323⟩⟩,⟨⟨Z567,(R Z4893 u72 72),Z567,Z567⟩,⟨Z1712,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1712,Z1712⟩,⟨(R u63 Z2811 63),Z6570,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3598,(R Z7115 u74 74),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z746 79),(R Z5020 u36 36),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2028,Z5856,Z2028,Z2028⟩,⟨(R u63 Z3037 63),(R Z6700 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3760,(R Z7383 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4134 u26 26),Z7686,(R u65 Z34 65)⟩,⟨Z1268,Z5192,Z1268,Z1268⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6123 u74 74),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3227 u110 110),(R Z6845 u68 68),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4710 u120 120),Z7852,(R u15 Z317 15)⟩,⟨Z1470,(R Z5562 u26 26),Z1470,Z1470⟩,⟨(R u113 Z2634 113),Z6410,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R Z7018 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4920,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1791,(R (R (R Z5756 u36 36) u38 38) u102 102),Z1791,Z1791⟩,⟨(R Z2884 u24 24),(R Z6611 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3641,(R (R Z7132 u74 74) u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z764 15),(R Z5044 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2104 u42 42),(R Z5978 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3082,(R Z6724 u68 68),Z3082,Z3082⟩,⟨Z3810,Z7453,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4386 u26 26) u38 38) u102 102),(R Z7718 u108 108),(R u1 Z90 1)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5462 u87 87) u96 96),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u49 Z2511 49),(R Z6144 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R (R Z6879 u68 68) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5619 u38 38) u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u84 Z2693 84),(R Z6478 u110 110),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3489,(R Z7059 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z659 79),(R Z4974 u26 26),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1847,(R (R Z5791 u38 38) u102 102),Z1847,Z1847⟩,⟨(R u113 Z2958 113),Z6643,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3688,(R Z7152 u74 74),Z3688,Z3688⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z5102 u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R Z6014 u68 68) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110)⟩,⟨Z3112,(R (R (R Z6743 u68 68) u74 74) u108 108),Z3112,Z3112⟩,⟨Z3849,Z7587,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4474 u36 36),Z7753,(R (R Z167 u20 20) u36 36)⟩,⟨Z1381,(R Z5505 u87 87),Z1381,Z1381⟩,⟨(R u113 Z2538 113),(R Z6166 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z6900 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4855 u72 72) u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z6538,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3539,(R Z7095 u74 74),Z3539,Z3539⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4998,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1917,(R (R Z5813 u38 38) u102 102),Z1917,Z1917⟩,⟨(R u106 Z3003 106),(R (R Z6675 u108 108) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3726,Z7321,Z3726,Z3726⟩⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R (R Z5129 u38 38) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2261,Z6050,Z2261,Z2261⟩,⟨(R u127 Z3151 127),(R Z6807 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨Z3883,(R Z7626 u108 108),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4066 u26 26),Z7667,(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),(R (R Z5160 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2358,Z6091,Z2358,Z2358⟩,⟨Z3198,(R Z6832 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4602 u38 38) u102 102),(R Z7829 u110 110),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1429 84),(R (R Z5540 u26 26) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2594,(R Z6329 u108 108),Z2594,Z2594⟩,⟨Z3328,Z6989,Z3328,Z3328⟩⟩,⟨⟨Z577,(R Z4907 u26 26),Z577,Z577⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5730 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2846 127),(R Z6583 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,(R Z7119 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5025 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2039,(R Z5869 u120 120),Z2039,Z2039⟩,⟨(R u127 Z3051 127),Z6706,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3764,(R Z7393 u110 110),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4146 u96 96),Z7694,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1280,(R (R (R Z5421 u26 26) u36 36) u87 87),Z1280,Z1280⟩,⟨Z2454,(R Z6130 u74 74),Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R (R Z6858 u68 68) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4737 u26 26) u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1494,(R Z5577 u26 26),Z1494,Z1494⟩,⟨Z2647,(R Z6430 u108 108),Z2647,Z2647⟩,⟨Z3412,(R (R Z7027 u108 108) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4957 u38 38) u87 87) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,(R (R (R Z5760 u36 36) u38 38) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2920 49),Z6619,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3647,(R Z7136 u74 74),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z768 15),Z5050,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2110 106),(R Z5990 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,(R Z6728 u68 68),Z3091,Z3091⟩,⟨Z3816,(R Z7481 u108 108),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4410 u26 26) u120 120),(R Z7725 u108 108),(R u1 Z102 1)⟩,⟨Z1343,(R (R Z5472 u36 36) u87 87),Z1343,Z1343⟩,⟨(R u49 Z2521 49),(R (R Z6150 u74 74) u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3255 127),(R Z6885 u74 74),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4814 u26 26) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1534 86),Z5630,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2706 49),Z6494,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R (R Z7064 u74 74) u110 110),Z3496,Z3496⟩⟩,⟨⟨Z676,(R Z4978 u26 26),Z676,Z676⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5795 u38 38) u102 102),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2986 u42 42),(R Z6654 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3696,(R Z7156 u74 74),Z3696,Z3696⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R (R Z5106 u26 26) u38 38) u102 102),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2214,(R Z6019 u68 68),Z2214,Z2214⟩,⟨(R Z3120 u108 108),(R (R Z6747 u68 68) u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨Z3861,Z7594,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4494,Z7766,(R u1 Z200 1)⟩,⟨Z1390,(R (R Z5510 u26 26) u96 96),Z1390,Z1390⟩,⟨(R u49 Z2543 49),Z6246,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R Z6927 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R Z4865 u36 36) u72 72) u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1628 u24 24),(R Z5706 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2764,(R Z6550 u108 108),Z2764,Z2764⟩,⟨Z3553,(R (R Z7102 u74 74) u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5003 u38 38) u96 96) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1922 u102 102),Z5823,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u106 Z3007 106),(R Z6681 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3732,Z7343,Z3732,Z3732⟩⟩,⟨⟨(R u86 Z1059 86),(R (R Z5138 u36 36) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6063,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z6814 u68 68) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R Z3895 u72 72),Z7632,(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4082 u36 36),(R Z7674 u110 110),(R u65 Z21 65)⟩,⟨Z1248,(R (R Z5164 u38 38) u102 102),Z1248,Z1248⟩,⟨(R Z2371 u42 42),Z6099,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3208,(R Z6836 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4618 u38 38) u102 102),(R (R Z7843 u108 108) u110 110),(R u86 Z281 86)⟩,⟨(R Z1443 u96 96),(R (R Z5550 u26 26) u36 36),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2609 49),(R Z6336 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,(R Z6997 u110 110),Z3357,Z3357⟩⟩,⟨⟨Z585,(R Z4911 u36 36),Z585,Z585⟩,⟨(R u106 Z1758 106),(R Z5741 u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2862,Z6590,Z2862,Z2862⟩,⟨Z3618,(R (R Z7123 u74 74) u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z754 79),Z5030,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5942,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z3062 127),(R (R Z6713 u68 68) u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3773,(R Z7439 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4178 u120 120),Z7702,(R u1 Z42 1)⟩,⟨Z1286,(R Z5441 u87 87),Z1286,Z1286⟩,⟨Z2478,(R Z6135 u74 74),Z2478,Z2478⟩,⟨(R u63 Z3239 63),(R (R Z6865 u68 68) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z368,(R Z4743 u72 72),Z368,Z368⟩,⟨Z1499,(R (R Z5598 u36 36) u96 96),Z1499,Z1499⟩,⟨(R (R Z2671 u20 20) u36 36),Z6447,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3434,(R Z7031 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z632 15),(R Z4965 u87 87),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1809,(R Z5774 u36 36),Z1809,Z1809⟩,⟨(R u49 Z2929 49),Z6631,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3663,(R Z7143 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5054 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u106 Z2116 106),(R Z5996 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3095,(R (R Z6733 u68 68) u74 74),Z3095,Z3095⟩,⟨Z3829,(R Z7573 u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4430 u36 36),Z7730,(R u65 Z130 65)⟩,⟨Z1351,(R (R (R Z5477 u38 38) u87 87) u102 102),Z1351,Z1351⟩,⟨(R u113 Z2527 113),(R (R Z6155 u74 74) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z6892 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4818 u26 26) u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u86 Z1544 86),(R (R Z5653 u36 36) u96 96),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2727 113),Z6507,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R Z7071 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z688,Z4983,Z688,Z688⟩,⟨(R Z1892 u38 38),(R (R Z5805 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6660 u110 110),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3703,(R (R Z7165 u74 74) u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5112 u26 26) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2236 u108 108),(R Z6026 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,(R Z6781 u68 68),Z3124,Z3124⟩,⟨Z3868,Z7609,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R (R Z7787 u108 108) u110 110),(R u65 Z221 65)⟩,⟨Z1400,(R Z5519 u26 26),Z1400,Z1400⟩,⟨(R u49 Z2547 49),(R Z6274 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z6968,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5714 u36 36) u96 96) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6556 u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3578,(R Z7107 u74 74),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z732 15),(R Z5008 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2001,Z5830,Z2001,Z2001⟩,⟨Z3013,(R Z6687 u108 108),Z3013,Z3013⟩,⟨Z3739,Z7350,Z3739,Z3739⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5145 u96 96) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2312,Z6071,Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R Z6818 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z3978 u72 72),Z7640,(R Z3978 u72 72),(R Z3978 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4100,(R Z7680 u108 108),(R u65 Z26 65)⟩,⟨Z1262,Z5178,Z1262,Z1262⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6112 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R Z6840 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z305 15),Z4678,(R Z7847 u108 108),(R u15 Z305 15)⟩,⟨Z1456,(R (R (R Z5555 u26 26) u38 38) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2623 113),Z6346,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,Z7006,Z3375,Z3375⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4916,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R Z1786 u36 36),(R (R Z5751 u96 96) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2880,Z6599,Z2880,Z2880⟩,⟨Z3633,(R Z7127 u74 74),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z760 15),Z5034,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5959 u68 68) u74 74),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨Z3073,(R Z6720 u68 68),Z3073,Z3073⟩,⟨Z3795,(R Z7449 u110 110),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4374 u26 26),(R Z7714 u110 110),(R u65 Z68 65)⟩,⟨Z1321,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1321,Z1321⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6140 u74 74),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u63 Z3247 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4749 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1510,(R (R Z5605 u96 96) u120 120),Z1510,Z1510⟩,⟨(R u84 Z2683 84),Z6466,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3464,(R Z7055 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4969 u26 26) u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R (R Z5783 u36 36) u120 120),Z1814,Z1814⟩,⟨(R u113 Z2946 113),(R Z6638 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3670,(R (R Z7148 u74 74) u110 110),Z3670,Z3670⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R Z5093 u38 38) u87 87) u102 102),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6003 u68 68),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨Z3101,(R (R Z6738 u68 68) u74 74),Z3101,Z3101⟩,⟨Z3842,Z7581,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4454,(R Z7749 u108 108),(R Z162 u20 20)⟩,⟨Z1364,(R Z5487 u87 87),Z1364,Z1364⟩,⟨(R u113 Z2531 113),(R Z6160 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R (R Z6896 u74 74) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z4829 u38 38) u72 72) u102 102),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1553,(R Z5661 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2738 113),Z6523,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3524,(R Z7075 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z694,Z4990,Z694,Z694⟩,⟨Z1897,(R (R Z5809 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2995,Z6670,Z2995,Z2995⟩,⟨Z3719,(R (R Z7169 u74 74) u110 110),Z3719,Z3719⟩⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z5118 u38 38) u102 102),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2241,(R Z6032 u74 74),Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z6786 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3879,Z7617,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4538 u96 96),(R Z7810 u108 108),(R u65 Z233 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5526 u26 26),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6282,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3319,Z6975,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z555 79),(R Z4879 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u86 Z2797 86),Z6562,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3589,(R Z7111 u74 74),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5012 u36 36) u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2019,(R Z5835 u120 120),Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R Z6695 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3747,Z7359,Z3747,Z3747⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z5151 u36 36),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2339,Z6079,Z2339,Z2339⟩,⟨Z3185,(R Z6823 u68 68),Z3185,Z3185⟩,⟨(R (R Z4006 u72 72) u96 96),Z7645,(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4034 u72 72),Z7658,(R u1 Z8 1)⟩,⟨Z1142,(R Z5156 u36 36),Z1142,Z1142⟩,⟨Z2347,(R Z6087 u110 110),Z2347,Z2347⟩,⟨Z3195,(R Z6828 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z247,(R (R Z4578 u36 36) u120 120),(R Z7824 u108 108),Z247⟩,⟨Z1423,(R (R Z5536 u26 26) u96 96),Z1423,Z1423⟩,⟨(R u113 Z2573 113),Z6310,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z6982,Z3324,Z3324⟩⟩,⟨⟨Z573,(R Z4899 u72 72),Z573,Z573⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z5724 u38 38) u96 96) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2814 63),Z6575,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3601,(R Z7116 u74 74),Z3601,Z3601⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5021 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R Z5857 u120 120),Z2029,Z2029⟩,⟨(R u127 Z3045 127),Z6702,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3761,(R (R Z7388 u108 108) u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z35,(R Z4135 u26 26),Z7690,Z35⟩,⟨Z1271,(R (R Z5418 u26 26) u87 87),Z1271,Z1271⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6126 u74 74),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3228 u110 110),(R Z6846 u68 68),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u15 Z320 15),Z4714,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,(R (R Z5563 u26 26) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2635 113),Z6414,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z7019,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R (R Z4952 u26 26) u87 87),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨Z1796,(R (R (R Z5757 u36 36) u38 38) u102 102),Z1796,Z1796⟩,⟨(R Z2885 u24 24),(R Z6615 u110 110),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3642,(R (R Z7133 u74 74) u110 110),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z765 15),Z5046,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2105 u42 42),(R Z5982 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3085,(R Z6725 u68 68),Z3085,Z3085⟩,⟨Z3811,(R Z7456 u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4387 u26 26) u38 38) u102 102),Z7720,(R u1 Z91 1)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5463 u87 87) u96 96),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R u49 Z2514 49),(R Z6146 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R (R Z6880 u68 68) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1531 86),(R (R Z5621 u38 38) u102 102),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2694 u120 120),(R Z6479 u110 110),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3491,(R Z7060 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z660 79),(R Z4975 u26 26),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1850,(R (R Z5792 u38 38) u102 102),Z1850,Z1850⟩,⟨Z2965,Z6646,Z2965,Z2965⟩,⟨Z3689,(R (R Z7153 u74 74) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z917,(R Z5103 u26 26),Z917,Z917⟩,⟨Z2189,(R (R Z6015 u68 68) u110 110),Z2189,Z2189⟩,⟨Z3115,(R (R (R Z6744 u68 68) u74 74) u110 110),Z3115,Z3115⟩,⟨Z3854,Z7590,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4478 u38 38) u102 102),(R (R Z7759 u108 108) u110 110),Z194⟩,⟨Z1382,(R (R Z5507 u87 87) u120 120),Z1382,Z1382⟩,⟨(R u113 Z2540 113),(R Z6167 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),Z6921,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4857 u72 72) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5678 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2750,Z6539,Z2750,Z2750⟩,⟨Z3540,(R Z7097 u74 74),Z3540,Z3540⟩⟩,⟨⟨(R Z721 u110 110),Z5000,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1918 u102 102),(R (R (R Z5814 u38 38) u102 102) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z3004,(R Z6678 u108 108),Z3004,Z3004⟩,⟨Z3727,Z7331,Z3727,Z3727⟩⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z5134,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6054,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),(R Z6808 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨Z3884,(R Z7627 u110 110),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4070,(R Z7668 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1154 u24 24),(R (R Z5161 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2364,Z6094,Z2364,Z2364⟩,⟨Z3199,(R Z6833 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4606 u38 38) u102 102),Z7832,(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1434 84),(R (R Z5541 u26 26) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2596 49),(R Z6330 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩,⟨⟨Z579,Z4908,Z579,Z579⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5731 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2849 127),(R Z6584 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3615,(R Z7120 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5026 u38 38) u102 102) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2040,(R Z5872 u120 120),Z2040,Z2040⟩,⟨(R u127 Z3056 127),Z6707,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3765,Z7397,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4154 u38 38) u102 102),Z7695,(R u1 Z39 1)⟩,⟨Z1282,(R (R (R (R Z5422 u26 26) u38 38) u87 87) u102 102),Z1282,Z1282⟩,⟨Z2465,(R Z6131 u74 74),Z2465,Z2465⟩,⟨(R u63 Z3234 63),(R (R Z6859 u68 68) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z354,(R Z4738 u72 72),Z354,Z354⟩,⟨Z1495,(R (R Z5581 u26 26) u120 120),Z1495,Z1495⟩,⟨Z2652,(R Z6436 u110 110),Z2652,Z2652⟩,⟨Z3413,(R Z7028 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z622 15),(R Z4960 u87 87),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,(R Z5762 u36 36),Z1800,Z1800⟩,⟨(R u49 Z2921 49),Z6622,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3649,(R Z7137 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z785 79),(R Z5051 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2112 106),(R Z5991 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3092,(R Z6729 u68 68),Z3092,Z3092⟩,⟨Z3817,(R Z7482 u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4418 u26 26),(R Z7726 u108 108),(R u1 Z104 1)⟩,⟨Z1344,(R (R (R Z5473 u38 38) u87 87) u102 102),Z1344,Z1344⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6151 u74 74) u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3256 127),(R Z6889 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1535 86),(R Z5640 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2707 49),Z6495,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7066 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z677,(R Z4980 u96 96),Z677,Z677⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5802 u38 38) u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2987 u26 26),(R Z6655 u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3697,(R Z7157 u74 74),Z3697,Z3697⟩⟩,⟨⟨(R u84 Z951 84),(R Z5109 u26 26),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2229,(R Z6020 u68 68),Z2229,Z2229⟩,⟨(R Z3121 u108 108),(R Z6767 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨Z3863,Z7595,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4498,Z7767,(R u1 Z201 1)⟩,⟨Z1392,(R (R Z5511 u26 26) u36 36),Z1392,Z1392⟩,⟨(R u49 Z2544 49),Z6250,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),Z6931,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,Z5707,Z1629,Z1629⟩,⟨(R Z2774 u38 38),(R Z6551 u108 108),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3557,(R Z7104 u74 74),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z728 15),(R Z5004 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1923,Z5824,Z1923,Z1923⟩,⟨(R u106 Z3008 106),(R Z6682 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3733,Z7344,Z3733,Z3733⟩⟩,⟨⟨Z1069,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1069,Z1069⟩,⟨Z2295,Z6066,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R Z6815 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R (R Z3939 u38 38) u102 102),Z7633,(R (R Z3939 u38 38) u102 102),(R (R Z3939 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4086 u38 38) u102 102),Z7676,(R u65 Z22 65)⟩,⟨Z1254,Z5166,Z1254,Z1254⟩,⟨(R Z2372 u38 38),(R Z6106 u74 74),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3210,(R Z6837 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u86 Z290 86),Z4634,(R (R Z7844 u108 108) u110 110),(R u86 Z290 86)⟩,⟨Z1447,(R (R (R Z5551 u26 26) u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2610 49),Z6338,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z6998,Z3359,Z3359⟩⟩,⟨⟨Z587,(R (R Z4912 u38 38) u102 102),Z587,Z587⟩,⟨(R Z1761 u102 102),(R (R Z5747 u96 96) u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2865,Z6591,Z2865,Z2865⟩,⟨Z3619,(R (R Z7124 u74 74) u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),Z5031,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2061,(R Z5954 u68 68),Z2061,Z2061⟩,⟨(R u127 Z3063 127),(R Z6715 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3774,Z7441,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R (R Z4334 u38 38) u87 87) u102 102),(R Z7707 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1287,(R (R Z5444 u36 36) u87 87),Z1287,Z1287⟩,⟨Z2479,(R Z6136 u74 74),Z2479,Z2479⟩,⟨(R u63 Z3241 63),(R (R Z6869 u68 68) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4745 u72 72),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1500,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1500,Z1500⟩,⟨(R (R Z2673 u20 20) u36 36),Z6450,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3437,(R Z7032 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z645 79),(R Z4966 u26 26),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1811,(R Z5775 u36 36),Z1811,Z1811⟩,⟨(R u49 Z2930 49),(R Z6634 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3665,(R Z7144 u74 74),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5056,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2119 106),(R Z5998 u68 68),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3096,(R (R Z6735 u68 68) u74 74),Z3096,Z3096⟩,⟨Z3830,Z7577,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4434 u38 38) u102 102),Z7731,(R Z139 u68 68)⟩,⟨Z1355,(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),Z1355,Z1355⟩,⟨(R u113 Z2528 113),(R (R Z6156 u74 74) u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z6893 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4822 u26 26) u72 72),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1545,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1545,Z1545⟩,⟨(R u113 Z2731 113),(R Z6514 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,(R Z7072 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z689,Z4986,Z689,Z689⟩,⟨(R Z1893 u38 38),(R (R Z5806 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6662,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3704,(R (R Z7166 u74 74) u108 108),Z3704,Z3704⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5114 u26 26),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2237 u108 108),(R Z6027 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3125 63),(R Z6782 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3873,Z7611,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z7788 u108 108),(R u65 Z225 65)⟩,⟨Z1401,(R Z5520 u26 26),Z1401,Z1401⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6276 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6970,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z545 79),(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5715 u36 36) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6558,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3581,(R Z7108 u74 74),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5009 u96 96) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2002,Z5831,Z2002,Z2002⟩,⟨Z3018,(R Z6690 u110 110),Z3018,Z3018⟩,⟨Z3742,Z7351,Z3742,Z3742⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5146 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2318,Z6074,Z2318,Z2318⟩,⟨Z3175,(R Z6819 u68 68),Z3175,Z3175⟩,⟨(R (R Z3994 u26 26) u72 72),Z7641,(R (R Z3994 u26 26) u72 72),(R (R Z3994 u26 26) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4106,(R Z7681 u108 108),(R u65 Z28 65)⟩,⟨Z1264,Z5179,Z1264,Z1264⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6119 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3224 u110 110),(R Z6841 u68 68),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4682 u120 120),(R Z7848 u108 108),(R u15 Z308 15)⟩,⟨Z1457,(R (R (R (R Z5556 u26 26) u38 38) u102 102) u120 120),Z1457,Z1457⟩,⟨(R u113 Z2624 113),Z6347,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R Z7011 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z4917,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R Z1787 u36 36),(R Z5752 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2881 u24 24),Z6602,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3635,(R Z7128 u74 74),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z761 15),Z5035,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5966 u68 68),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨Z3075,(R Z6721 u68 68),Z3075,Z3075⟩,⟨Z3797,Z7450,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),(R Z4375 u26 26),Z7715,(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1327,(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),Z1327,Z1327⟩,⟨(R Z2505 u108 108),(R Z6141 u74 74),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z6876 u68 68) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4750 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1516,(R Z5607 u96 96),Z1516,Z1516⟩,⟨Z2687,Z6470,Z2687,Z2687⟩,⟨Z3465,(R Z7056 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4970 u26 26) u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,(R Z5784 u36 36),Z1815,Z1815⟩,⟨(R u113 Z2947 113),(R Z6639 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3680,(R Z7149 u74 74),Z3680,Z3680⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z5094 u87 87),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R Z6007 u68 68),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110)⟩,⟨Z3106,(R (R Z6739 u68 68) u74 74),Z3106,Z3106⟩,⟨Z3843,(R Z7583 u108 108),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4458 u120 120),(R Z7750 u110 110),(R (R Z164 u20 20) u36 36)⟩,⟨Z1366,(R Z5495 u87 87),Z1366,Z1366⟩,⟨(R u113 Z2533 113),(R Z6162 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R (R Z6897 u74 74) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4836 u72 72),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5663 u36 36) u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z6524,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3525,(R (R Z7077 u74 74) u108 108),Z3525,Z3525⟩⟩,⟨⟨Z695,(R Z4991 u96 96),Z695,Z695⟩,⟨Z1911,(R (R Z5810 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u106 Z2997 106),Z6671,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3721,(R Z7170 u74 74),Z3721,Z3721⟩⟩,⟨⟨Z1023,Z5125,Z1023,Z1023⟩,⟨Z2248,Z6038,Z2248,Z2248⟩,⟨(R u63 Z3136 63),(R (R Z6788 u68 68) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨Z3880,(R (R Z7623 u108 108) u110 110),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4542 u96 96) u120 120),Z7815,(R u65 Z237 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5529 u26 26) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2568 113),Z6286,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,(R Z6977 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z556 79),(R Z4881 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6563,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3591,(R Z7112 u74 74),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z743 79),(R Z5015 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2024,Z5853,Z2024,Z2024⟩,⟨(R u63 Z3030 63),(R Z6696 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3749,Z7360,Z3749,Z3749⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z5152 u36 36),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2342 u110 110),(R Z6081 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3186,(R (R Z6824 u68 68) u108 108),Z3186,Z3186⟩,⟨(R (R Z4010 u36 36) u72 72),(R Z7647 u108 108),(R (R Z4010 u36 36) u72 72),(R (R Z4010 u36 36) u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27814 ok27814)
