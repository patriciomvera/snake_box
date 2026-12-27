import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s39260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 118760409694256) (lf 57349)) (node (lf 86441664369572614215221262) (lf 878307492667850806) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231151776) (lf 864791192066850870) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015))) (node (node (lf 22541666230281) (lf 3211591) (lf 107764756545596) (lf 22541666230281)) (node (lf 8486285992611741450374) (lf 138548129792016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120959836651660) (lf 9932890132) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194343) (lf 9003074034455920082956) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 3228021) (lf 134154512400466) (lf 1187857)) (node (lf 1071961176664260774) (lf 1135026961187029016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 129755190755384) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 801730896981262372) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 10469269532) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 100067235512366) (lf 66524816023607) (lf 66524816023607)) (node (lf 1013431976714764448) (lf 7453223270889304653832) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1056879) (lf 8117414160427787976742) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1204359) (lf 3211559) (lf 1062964968028782640) (lf 1204359)) (node (lf 4362346525) (lf 1080969474624847936) (lf 4362346525) (lf 4362346525)) (node (lf 5839118407) (lf 1008926171352268890) (lf 5839118407) (lf 5839118407)) (node (lf 131957033582820) (lf 972870987395973132) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2885787659) (lf 3195219) (lf 8707854098070271393852) (lf 2885787659)) (node (lf 57727649128485) (lf 9298140877041540218896) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978770998018190) (lf 990896932388569124) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323242088) (lf 846758097833033748) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 87970662170764) (lf 3539325) (lf 87970662170764) (lf 87970662170764)) (node (lf 11216124826914795094032) (lf 105563585773596) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825607806998102042) (lf 1098986074036666436) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872528070710259417144) (lf 1044925280483213348) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107144219) (lf 11274838056) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 12214796342) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 74770549178376) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 118758664699946) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9463472261) (lf 3211569) (lf 129754318340146) (lf 9463472261)) (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 4765294601) (lf 909832137216704520) (lf 4765294601) (lf 4765294601)) (node (lf 15906726091) (lf 1098955282677432332) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887580933094851559428) (lf 3277149) (lf 9002956971651933814852) (lf 9887580933094851559428)) (node (lf 1044928033423917192) (lf 864783491727163416) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8929206034056095482002) (lf 118760074985514) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 972880883537641492) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 10939924496) (lf 12013723795) (lf 12013723795)) (node (lf 133603213598867) (lf 8855419025868775440412) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103322218715) (lf 15839256684) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 972886382169604132) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 12214362166) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311931) (lf 119860592590926) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 103363220307976) (lf 7047258181) (lf 7047258181)) (node (lf 17248952545) (lf 14496907306) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 1098987168514752568) (lf 4765048839)) (node (lf 1368103) (lf 8043483056850111528976) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 12818939916) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091627) (lf 115458116829196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 3211625) (lf 115462277578826) (lf 3154255887)) (node (lf 1053944578863022218) (lf 1008901980485435416) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443449493) (lf 134153237332016) (lf 16443449493) (lf 16443449493)) (node (lf 68727597867123) (lf 127553281785876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1220755) (lf 1597464) (lf 1220755) (lf 1220755)) (node (lf 1098981675118133396) (lf 138549740404776) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 794719) (lf 8117197971152999383048) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 8707854084876131860516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521223348365) (lf 16107462768) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 16107110512) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 127552476479496) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 458800) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3522845) (lf 13288128560) (lf 548869)) (node (lf 1564833) (lf 1008913531129298998) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 1008906380142968886) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 8559955859918876213260) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79790579942186610048679940) (lf 3490121) (lf 972886383780216892) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 819734305072136208) (lf 26940786663461) (lf 26940786663461)) (node (lf 129757137633420) (lf 860280998322323492) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040943791) (lf 7453223277486374420500) (lf 16040943791) (lf 16040943791))) (node (node (lf 26940249612301) (lf 3252619) (lf 16376332404) (lf 26940249612301)) (node (lf 35737416622121) (lf 131949449314328) (lf 35737416622121) (lf 35737416622121)) (node (lf 8191327264458147414166) (lf 945860937725395004) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 909817289648767012) (lf 7986667575) (lf 7986667575))) (node (node (lf 31338296188949) (lf 878297595318222876) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953443865) (lf 117659421818926) (lf 35737953443865) (lf 35737953443865)) (node (lf 843877) (lf 8117306057544056471560) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 115459861659686) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597579) (lf 3424553) (lf 134154915053616) (lf 1597579)) (node (lf 6509830169) (lf 1008919579315667022) (lf 6509830169) (lf 6509830169)) (node (lf 5839052807) (lf 9298240000213807661152) (lf 5839052807) (lf 5839052807)) (node (lf 131957033582760) (lf 882782497342357516) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9597722763) (lf 3342675) (lf 108864805060676) (lf 9597722763)) (node (lf 31339370061833) (lf 1134986279257047056) (lf 31339370061833) (lf 31339370061833)) (node (lf 12470404365078690807826) (lf 12819152934) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13577380161132323209264) (lf 990873288056373268) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 11289920815357227327522) (lf 123155772080156) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9224371956933029609626) (lf 13556768842) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 103365099356196) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107389979) (lf 878307491728326696) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 119859250413626) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892547) (lf 9127198728) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 1044928579018096682) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000375941) (lf 3195187) (lf 12616958008) (lf 10000375941)) (node (lf 1368227) (lf 702640708586242064) (lf 1368227) (lf 1368227)) (node (lf 180326886850568) (lf 118760074706952) (lf 180326886850568) (lf 180326886850568)) (node (lf 16846250155) (lf 8560136003903971360780) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206980094371930116) (lf 3408225) (lf 8560280149878373056580) (lf 1206980094371930116)) (node (lf 1400875) (lf 12214255640) (lf 1400875) (lf 1400875)) (node (lf 14564352149) (lf 1098983323848310826) (lf 14564352149) (lf 14564352149)) (node (lf 7718199347) (lf 107762072190996) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 14161436819) (lf 14161436819)) (node (lf 16443220147) (lf 9298239962830412316700) (lf 16443220147) (lf 16443220147)) (node (lf 16980353243) (lf 16375513183) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084829) (lf 115459727441956) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 33537050976269) (lf 12885426211) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559227) (lf 138552290541646) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 7748515291257270468616) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 134151828045866) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3408193) (lf 1769528) (lf 13355786375)) (node (lf 88859811120685952419553314) (lf 92368640737296) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 1098983321835044876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 129751768203276) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301723143) (lf 3260781) (lf 129755928952906) (lf 5301723143)) (node (lf 26941189349391) (lf 1008906378532012056) (lf 26941189349391) (lf 26941189349391)) (node (lf 16443285653) (lf 12819251250) (lf 16443285653) (lf 16443285653)) (node (lf 1675405039932162148) (lf 8707809040083765051412) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1237015) (lf 107214866432024) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7084387486198430908456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843423) (lf 6051198663690790535176) (lf 1843423) (lf 1843423)) (node (lf 141304224653501) (lf 891803990382477350) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 121508719730829) (lf 1335416) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564859) (lf 8264961095818015064110) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 8707809033486695284744) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 127550328602672) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 1062960569982206000) (lf 286739)) (node (lf 1826971) (lf 1135014320695902262) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 1135009369001230394) (lf 1630403) (lf 1630403)) (node (lf 7584161893) (lf 7453223273088327909388) (lf 7584161893) (lf 7584161893))) (node (node (lf 79174032212100) (lf 3293515) (lf 14497054780) (lf 79174032212100)) (node (lf 31339370061863) (lf 8265006115321614434320) (lf 31339370061863) (lf 31339370061863)) (node (lf 12322920488879339946054) (lf 860290893927120932) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855513644349823500462) (lf 8707601874500905631764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035244966473436872716) (lf 3506553) (lf 129757942218856) (lf 10035244966473436872716)) (node (lf 62126769446959) (lf 7084306414808068325404) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101272279) (lf 1098983325056270396) (lf 15101272279) (lf 15101272279)) (node (lf 16577781943) (lf 990882084149395492) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 963877533110681628) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11511056563710617518104) (lf 11677925422) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 876647) (lf 747672308692598792) (lf 876647) (lf 876647)) (node (lf 2105567) (lf 129753513033766) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 1044932977064607794) (lf 2483101701)) (node (lf 10805813393) (lf 1080981571400237142) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 860277697908342792) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 1098955282677366796) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3473751) (lf 972888583340376132) (lf 11476787339)) (node (lf 89464347826474012186542088) (lf 864776894657298456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16309215443) (lf 860285396771553322) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837160) (lf 846758097833099284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570224147) (lf 1597475) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 7084333436405832597532) (lf 12282388627) (lf 12282388627)) (node (lf 53332555816989) (lf 1769663) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 7453367401470543560740) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 92369916461096) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 138550948364346) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 1098953083654111240) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 7748515309948968140842) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13221666949) (lf 3326259) (lf 1098981670956531768) (lf 13221666949)) (node (lf 1315073083908046852) (lf 864770297587499024) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12175328519692063694914) (lf 860268902083624972) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930667) (lf 8560172032700990390284) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321394720901) (lf 3514795) (lf 14497136710) (lf 86321394720901)) (node (lf 10994736874783047434250) (lf 14362001432) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443400389) (lf 107764957872176) (lf 16443400389) (lf 16443400389)) (node (lf 16443662515) (lf 108861583835156) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496389) (lf 1080971122617221136) (lf 15944596496389) (lf 15944596496389)) (node (lf 12684927125) (lf 102265856147496) (lf 12684927125) (lf 12684927125)) (node (lf 15101304989) (lf 127557845188703) (lf 15101304989) (lf 15101304989)) (node (lf 68727329235005) (lf 129753378816036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 13825761358) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091067) (lf 138552827412566) (lf 16980091067) (lf 16980091067)) (node (lf 15906709733) (lf 972886380290555912) (lf 15906709733) (lf 15906709733)) (node (lf 3260675) (lf 97860293378096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3522881) (lf 16375513144) (lf 13355901063)) (node (lf 96218610196615) (lf 102264245534736) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611403) (lf 105013292957716) (lf 15906611403) (lf 15906611403)) (node (lf 1957999) (lf 9002956940865608237068) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3375473) (lf 990910678834053194) (lf 11745239183)) (node (lf 61026049777679) (lf 1135009369000722456) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098997070428668052) (lf 108864469516344) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549875) (lf 8707908119275567382548) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838675991) (lf 117658683621400) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 864783495485456424) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 972858892499451912) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 846767993437749286) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222010417) (lf 8265006131814288850990) (lf 35738222010417) (lf 35738222010417)) (node (lf 7986798663) (lf 8560280116893024223240) (lf 7986798663) (lf 7986798663)) (node (lf 3522833) (lf 12616958000) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 15570108464) (lf 1204357)) (node (lf 8191210140627507527822) (lf 1008913531397734458) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 1080969471739166784) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8121032745) (lf 8560027917512914272268) (lf 8121032745) (lf 8121032745))) (node (node (lf 92368641532036) (lf 3457359) (lf 134153036005436) (lf 92368641532036)) (node (lf 57728185999399) (lf 9298086833846011674640) (lf 57728185999399) (lf 57728185999399)) (node (lf 113813078204559) (lf 12819136548) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856913457) (lf 972870987932844052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520417976457) (lf 3391869) (lf 1062970472834891868) (lf 88520417976457)) (node (lf 62125695639569) (lf 9297915703657241051164) (lf 62125695639569) (lf 62125695639569)) (node (lf 67626072694859) (lf 13154115652) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077753) (lf 846766893926121508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 107212853674012) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 117659958689846) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 8707610875103090622472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 93462246850602) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 108863597101106) (lf 4630618117)) (node (lf 15100813457) (lf 119859854639194) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 105012487716872) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255266859) (lf 945832893065134092) (lf 8255266859) (lf 8255266859))) (node (node (lf 7453250302387237781643) (lf 3391835) (lf 127556503011396) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 85769960259608) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309182611) (lf 891817740988891178) (lf 16309182611) (lf 16309182611)) (node (lf 140753663525096) (lf 7305757411287486660628) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10134659219) (lf 89619861536784) (lf 10134659219) (lf 10134659219)) (node (lf 16308920467) (lf 7600923335263932383260) (lf 16308920467) (lf 16308920467)) (node (lf 1567305453124927516) (lf 14764728412) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 8117450188125295378468) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 11677491246) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 123158187999296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 990866690986672136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 9002893906963499352106) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 1044942872669356088) (lf 1006706695)) (node (lf 1315106069256880132) (lf 1134986279256260624) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 105012756152332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1639371844329750628) (lf 111060070252556) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 702640716170477700) (lf 3260771) (lf 134153707094086) (lf 702640716170477700)) (node (lf 129205167022219) (lf 983064) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443482329) (lf 115461539381296) (lf 16443482329) (lf 16443482329)) (node (lf 16846315699) (lf 8117477200926966628372) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243008891726479364) (lf 107213658325016) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 103366039732372) (lf 119858042454056) (lf 103366039732372) (lf 103366039732372)) (node (lf 2072797) (lf 630578717843881992) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672121417788) (lf 990910676283916324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 15033172003) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 138553095848026) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 9002920909869565952008) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 103358120001584) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 1098999263142838328) (lf 13745036271623)) (node (lf 100617059360903) (lf 119856431841296) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832672909) (lf 882810540257738772) (lf 14832672909) (lf 14832672909)) (node (lf 7449960495) (lf 8707854071681992327180) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 3506545) (lf 14497235026) (lf 11745222791)) (node (lf 131403384971431) (lf 105561169854488) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426781003847) (lf 14497079352) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072821) (lf 972868789983297572) (lf 2072821) (lf 2072821))) (node (node (lf 12282159251) (lf 131954482479128) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 8265105207707556298792) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12987084341976450695200) (lf 738665108900970504) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513899808129212) (lf 1044926379994841126) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270351) (lf 1080959575597105187) (lf 270351) (lf 270351)) (node (lf 96718788228421268019740704) (lf 9297996782744185028662) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577798375) (lf 666609713886167052) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 1062952873400696880) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 990899676335603760) (lf 90117)) (node (lf 1319067) (lf 927848737836482614) (lf 1319067) (lf 1319067)) (node (lf 140750441922720) (lf 9298023804341949300790) (lf 140750441922720) (lf 140750441922720)) (node (lf 16577781959) (lf 7748299120674179547148) (lf 16577781959) (lf 16577781959))) (node (node (lf 1677860873) (lf 3375433) (lf 972885284268572732) (lf 1677860873)) (node (lf 8486322021408760414342) (lf 8264925050528321617936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129755929673868) (lf 990873288056496148) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175194319) (lf 738671705970737172) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854093) (lf 3277173) (lf 14765719644) (lf 26939175854093)) (node (lf 1071961176664260750) (lf 1080987063388209176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 134153237332024) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 90163711967268) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759301653) (lf 10940022812) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 102266258800686) (lf 31339772715033) (lf 31339772715033)) (node (lf 9445746397716005191840) (lf 90169080578056) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 1056831) (lf 8707709970787567370278) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1335431) (lf 3227943) (lf 120960775323696) (lf 1335431)) (node (lf 6509830173) (lf 1080971125838446656) (lf 6509830173) (lf 6509830173)) (node (lf 6912860231) (lf 9298239996915272777818) (lf 6912860231) (lf 6912860231)) (node (lf 1080992019110461608) (lf 9002776796880513089548) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033271307) (lf 3227987) (lf 9003002003250161090620) (lf 5033271307)) (node (lf 31338833158153) (lf 8855446040869469945872) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 1044940127917113380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184944) (lf 882786895388868628) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 87970662170760) (lf 3359103) (lf 87970662170760) (lf 87970662170760)) (node (lf 11216124835161333628944) (lf 113260167282716) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 9224371956933029675210) (lf 13289119814) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 1062939679261130788) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959644179) (lf 13087604776) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124557991190806554) (lf 138550679928886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876131) (lf 846751500763267080) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 846770192461004842) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 134152364916786) (lf 10000343173)) (node (lf 352291) (lf 131954482544752) (lf 352291) (lf 352291)) (node (lf 7047012361) (lf 9127321608) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 103363488743436) (lf 15906726059) (lf 15906726059))) (node (node (lf 1206973497100812292) (lf 3293533) (lf 1044953873959944260) (lf 1206973497100812292)) (node (lf 1044928033423917192) (lf 1080956277062172696) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14832836819) (lf 990896932791222314) (lf 14832836819) (lf 14832836819)) (node (lf 7986896979) (lf 8117414150532183326740) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 9664225296) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 981870488727535644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810651) (lf 15838576735) (lf 1810651) (lf 1810651)) (node (lf 9298289549712696230074) (lf 111061680865316) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 33537051025429) (lf 13087719478) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860061) (lf 123159127523406) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 8560136001704948105224) (lf 7047258149) (lf 7047258149)) (node (lf 17248952513) (lf 120957688315946) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9597689991) (lf 3326269) (lf 13556596792) (lf 9597689991)) (node (lf 30239724216359) (lf 8264843985735028801552) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504331) (lf 9396019212) (lf 14698504331) (lf 14698504331)) (node (lf 16175177963) (lf 14496661516) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301739535) (lf 3260777) (lf 14497169482) (lf 5301739535)) (node (lf 8633913991695749628042) (lf 1080959575597105176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482309) (lf 105015306289202) (lf 16443482309) (lf 16443482309)) (node (lf 68727597867109) (lf 129752305074196) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312389) (lf 107214061027352) (lf 10537312389) (lf 10537312389)) (node (lf 134153036398740) (lf 8264925063722461151272) (lf 134153036398740) (lf 134153036398740)) (node (lf 778331) (lf 8559919828922833928200) (lf 778331) (lf 778331)) (node (lf 139105067049149) (lf 8707908128071660404772) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914654638221) (lf 16107044931) (lf 103914654638221) (lf 103914654638221)) (node (lf 516151) (lf 138554572243056) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 129751499767816) (lf 15369543845) (lf 15369543845)) (node (lf 3260685) (lf 115454224302128) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3359007) (lf 118760543928368) (lf 90119)) (node (lf 1269911) (lf 1080971125167358006) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 1080963974181027894) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 8707529812508821061644) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454791) (lf 3162443) (lf 8707755018878469062716) (lf 92918464454791)) (node (lf 31338833174565) (lf 7084387473004291375120) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 105014366699556) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 90169885884436) (lf 16040911055) (lf 16040911055))) (node (node (lf 82208726765350394861289480) (lf 3375481) (lf 127558113624156) (lf 82208726765350394861289480)) (node (lf 26941189333009) (lf 138546787581976) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798002144061571222) (lf 990896933999181884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 11006246948) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023593) (lf 119858445107246) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 14496874534) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 1062970465587003440) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 1135020368882270286) (lf 4362346513) (lf 4362346513)) (node (lf 47834057990151) (lf 1135030259722158176) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033566376) (lf 9395634188) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10403029131) (lf 3359063) (lf 7748524331441874059332) (lf 10403029131)) (node (lf 57728186064937) (lf 10469212184) (lf 57728186064937) (lf 57728186064937)) (node (lf 12470512451469747699730) (lf 11140849702) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13577380161132188991536) (lf 1062930883168043028) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 131951865233436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 14094426194) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 8560136017098110894116) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 963862690173468712) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 123157785346106) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 118756382998536) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 8707709972986590625834) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074117765) (lf 3227955) (lf 990895278289027128) (lf 11074117765)) (node (lf 1400995) (lf 9663873040) (lf 1400995) (lf 1400995)) (node (lf 180326886834184) (lf 118756383383560) (lf 180326886834184) (lf 180326886834184)) (node (lf 15772246187) (lf 8707709956493916209164) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720907) (lf 3440993) (lf 8707908145663846449220) (lf 86321394720907)) (node (lf 32438747488267) (lf 12482723864) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832787653) (lf 105015306240048) (lf 14832787653) (lf 14832787653)) (node (lf 16577896691) (lf 7748515297854340235284) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 927848735286345744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 1134992876326813724) (lf 12013838485) (lf 12013838485)) (node (lf 14832853149) (lf 1062964973599031378) (lf 14832853149) (lf 14832853149)) (node (lf 68727732019261) (lf 14496858148) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237020685) (lf 12886237248) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187741) (lf 123159664394326) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 972885280778911752) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 990910676686569514) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 14764703800) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 8264898028930557345808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832722117) (lf 860277698713649172) (lf 14832722117) (lf 14832722117)) (node (lf 16980517101) (lf 134149814779916) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301985295) (lf 3309933) (lf 134153975529546) (lf 5301985295)) (node (lf 26941189316623) (lf 1080963973643681816) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854691524) (lf 11946156082) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1675407238955417700) (lf 990910675210174484) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1677910035) (lf 105564055535640) (lf 1677910035) (lf 1677910035)) (node (lf 93696104730989123407855654) (lf 9297996775047603634216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827035) (lf 7231790284410349322248) (lf 1827035) (lf 1827035)) (node (lf 141304224522429) (lf 11140464678) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6936696433977169445004) (lf 983107) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 819750797746552878) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 9002956938666584981512) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 129749620293680) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 14093533232) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 927848738104918074) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 8855446067257749012544) (lf 1663171) (lf 1663171)) (node (lf 8121098345) (lf 90169349013516) (lf 8121098345) (lf 8121098345))) (node (node (lf 756683911430455428) (lf 3342667) (lf 120958896275516) (lf 756683911430455428)) (node (lf 26940786663433) (lf 864770301345923088) (lf 26940786663433) (lf 26940786663433)) (node (lf 12322920488879339945998) (lf 882810541331480612) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 91269397528596) (lf 1974385) (lf 1974385))) (node (node (lf 10035244966473436872712) (lf 3539321) (lf 134155988795496) (lf 10035244966473436872712)) (node (lf 62125695688721) (lf 7600815248872875294748) (lf 62125695688721) (lf 62125695688721)) (node (lf 15034163414) (lf 909834889686761540) (lf 15034163414) (lf 15034163414)) (node (lf 16577650871) (lf 1044925280483147812) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 981891931620196380) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511308769138242404392) (lf 138550143057966) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 942183) (lf 91268592222216) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 134151559610406) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 107764085456946) (lf 4630585349)) (node (lf 12953329821) (lf 117660831383638) (lf 12953329821) (lf 12953329821)) (node (lf 127007486173319) (lf 860280996443275272) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 97865930522636) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3490135) (lf 115461874925636) (lf 13624270987)) (node (lf 89464347826477860678582280) (lf 981870486713761816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14430134419) (lf 105014769418282) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 9932570644) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3422773267) (lf 107214597963811) (lf 3422773267) (lf 3422773267)) (node (lf 16308953267) (lf 7084369465202851627036) (lf 16308953267) (lf 16308953267)) (node (lf 68725718605853) (lf 1769567) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 107763145932836) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 107213658980392) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 113262583201856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 882780298319167496) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 972885283060613162) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13153894456) (lf 13221798021)) (node (lf 1315106069458231330) (lf 1008885487810838544) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12175256455500754599946) (lf 860277698176778252) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727060930661) (lf 8707745985290935238668) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940485) (lf 3539297) (lf 120959567364166) (lf 9731940485)) (node (lf 10994736881380117200906) (lf 14630469656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14161584277) (lf 111063492804656) (lf 14161584277) (lf 14161584277)) (node (lf 16577880275) (lf 7748524305053594992660) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182728842672787832836) (lf 1135014318145765392) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16443220133) (lf 105564391079976) (lf 16443220133) (lf 16443220133)) (node (lf 16980386013) (lf 1099008064269221996) (lf 16980386013) (lf 16980386013)) (node (lf 68726792364093) (lf 134151425392676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127537679366701088780) (lf 13826023502) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021021) (lf 123159932829786) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 111059801817096) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 882803388063301680) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13356032135) (lf 3547567) (lf 127557845188664) (lf 13356032135)) (node (lf 127005338443943) (lf 105562780467216) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832722061) (lf 105013293023252) (lf 14832722061) (lf 14832722061)) (node (lf 7584211047) (lf 990910674673303564) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892722831) (lf 3441009) (lf 8560280153176907939914) (lf 13892722831)) (node (lf 91277957943850287122137102) (lf 981890277923356696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269451923604) (lf 1564728) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007283) (lf 747687701318516772) (lf 2007283) (lf 2007283))) (node (node (lf 3691175955) (lf 117660831105048) (lf 3691175955) (lf 3691175955)) (node (lf 855784546461073558) (lf 9298023796645367906344) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585337444088922204) (lf 8559955857719852957704) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445872513900345131228) (lf 11140530214) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8117414155484147122316) (lf 878301994572759086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35737953509409) (lf 864786794020339758) (lf 35737953509409) (lf 35737953509409)) (node (lf 6912794663) (lf 8707854069482969071624) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 118759872757808) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 15838576688) (lf 1335429)) (node (lf 1318945) (lf 107214866939962) (lf 1318945) (lf 1318945)) (node (lf 1876165) (lf 1135012667536113728) (lf 1876165) (lf 1876165)) (node (lf 108807751488355205487820840) (lf 8707601870102859120652) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1138699) (lf 3490127) (lf 8117513251714218213436) (lf 1138699)) (node (lf 57727112241161) (lf 9298122862643030704144) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 11006631972) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186217) (lf 8117333085738890510356) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 720655664502898824) (lf 3416479) (lf 1098999269853921372) (lf 720655664502898824)) (node (lf 62126769446929) (lf 95667980976156) (lf 62126769446929) (lf 62126769446929)) (node (lf 50033349713947) (lf 118760410701892) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710259515496) (lf 882795691481956388) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1946378259) (lf 1135014318951071772) (lf 1946378259) (lf 1946378259)) (node (lf 67623924949019) (lf 119858981978166) (lf 67623924949019) (lf 67623924949019)) (node (lf 1892581) (lf 7231889363602151653384) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 846770192460939306) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 14496972850) (lf 2483200005)) (node (lf 15101075617) (lf 1135026965952036954) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575395639430) (lf 860290892048072712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 118756651499532) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 3490139) (lf 129755526299716) (lf 1155085)) (node (lf 128104447385737) (lf 1134992876326060056) (lf 128104447385737) (lf 128104447385737)) (node (lf 133605361377491) (lf 12819185706) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 7453331363877431509012) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 878287698908119056) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 7896071240443822080028) (lf 102816619585683) (lf 102816619585683)) (node (lf 1567320846489067548) (lf 15570821224) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846315707) (lf 8707745998485074772004) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 13087653934) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 131954281152576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 1044909887320424456) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 108863060230186) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 1098986069003108408) (lf 2617319431)) (node (lf 11342749829) (lf 85771570872336) (lf 11342749829) (lf 11342749829)) (node (lf 14698537163) (lf 860290892316508172) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 7748542315054057996300) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1171471) (lf 3309923) (lf 990910678565617734) (lf 1171471)) (node (lf 837765199679471754) (lf 16912449560) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832836757) (lf 120959097602096) (lf 14832836757) (lf 14832836757)) (node (lf 16309182643) (lf 115458653700116) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243008891927830532) (lf 286744) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 134153036513444) (lf 123156577386536) (lf 134153036513444) (lf 134153036513444)) (node (lf 1810589) (lf 7231754255613330292744) (lf 1810589) (lf 1810589)) (node (lf 114852675792886373586534460) (lf 1044953871812460580) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86322065875085) (lf 15033720928) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980091037) (lf 131956428636256) (lf 16980091037) (lf 16980091037)) (node (lf 15906676933) (lf 115457848393736) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 107756703383600) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1677795335) (lf 3293509) (lf 1062977062656868408) (lf 1677795335)) (node (lf 127005875364007) (lf 123154966773776) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906414733) (lf 891817739512496148) (lf 15906414733) (lf 15906414733)) (node (lf 7449927727) (lf 9003001976861882023948) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706439) (lf 3539313) (lf 120960372670546) (lf 13892706439)) (node (lf 131403384971407) (lf 1135012667535654936) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834326425623) (lf 120959097602104) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007269) (lf 8560036937906308562980) (lf 2007269) (lf 2007269))) (node (node (lf 14429642899) (lf 10939727896) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 9298122875837170237480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922144) (lf 738665109437841416) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9335178535360133824700) (lf 1062940778772758566) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 221207) (lf 1080959575597277230) (lf 221207) (lf 221207)) (node (lf 141300197728417) (lf 8043645207327418089526) (lf 141300197728417) (lf 141300197728417)) (node (lf 15638257863) (lf 666609714423037964) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 1098981670956531760) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 1044942872669356080) (lf 155653)) (node (lf 1319063) (lf 963877534855512118) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 8265105215404137693238) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 972858892767887372) (lf 16577781927) (lf 16577781927))) (node (node (lf 2751602697) (lf 3424585) (lf 8117450201319434911804) (lf 2751602697)) (node (lf 8486322024707295297670) (lf 7084369458605781860368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137682572) (lf 1062954525352886292) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194287) (lf 738671706507608084) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175854089) (lf 3309941) (lf 15571026024) (lf 26939175854089)) (node (lf 1071961176664227982) (lf 123153356161048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441649815) (lf 882810542942093372) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 846766893926055972) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301641) (lf 10469531676) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136297) (lf 105564793733166) (lf 66524279136297) (lf 66524279136297)) (node (lf 1153045214564941984) (lf 7748371176069194350600) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007735) (lf 107763280150566) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597575) (lf 3260711) (lf 127557845188656) (lf 1597575)) (node (lf 2214797329) (lf 105564055994432) (lf 2214797329) (lf 2214797329)) (node (lf 5302181895) (lf 1135026961187274842) (lf 5302181895) (lf 5302181895)) (node (lf 1080992019110461608) (lf 76969572433932) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885804043) (lf 3277139) (lf 8707908141265799938108) (lf 2885804043)) (node (lf 57728185999397) (lf 1008885489422041104) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 1062954526426628132) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 9932505108) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 87970662154376) (lf 3383707) (lf 87970662154376) (lf 87970662154376)) (node (lf 1466419) (lf 117658213859356) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 13288333382) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 1098968476816965668) (lf 2056315) (lf 2056315))) (node (node (lf 3959644171) (lf 783718705078321192) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648939) (lf 105565599039546) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 882780298319101960) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 11408965674) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3326257) (lf 8707809056576439468082) (lf 11074084997)) (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 7046995977) (lf 12818907144) (lf 7046995977) (lf 7046995977)) (node (lf 16040943787) (lf 7748479264659274694668) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206980094371930122) (lf 3318163) (lf 1062968272469459012) (lf 1206980094371930122)) (node (lf 127554691580040) (lf 92367030124568) (lf 127554691580040) (lf 127554691580040)) (node (lf 14564352197) (lf 1044940128319766570) (lf 14564352197) (lf 14564352197)) (node (lf 8255332435) (lf 8560136008302017871892) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013756563) (lf 13087408144) (lf 12013756563) (lf 12013756563)) (node (lf 12685041829) (lf 8855446047466539712540) (lf 12685041829) (lf 12685041829)) (node (lf 16980353243) (lf 16375513151) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 7748542328248197529636) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 12483584058) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311901) (lf 131955220676686) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 7305793433487435923464) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 127554758180906) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 990902974870536248) (lf 10134560903)) (node (lf 56628540203047) (lf 702640714760290320) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772246155) (lf 945860934504169484) (lf 15772246155) (lf 15772246155)) (node (lf 16980484331) (lf 120955675049996) (lf 16980484331) (lf 16980484331))) (node (node (lf 3154239499) (lf 3178861) (lf 120959835799626) (lf 3154239499)) (node (lf 1433647) (lf 864791188308672536) (lf 1433647) (lf 1433647)) (node (lf 14832672917) (lf 860290894866645042) (lf 14832672917) (lf 14832672917)) (node (lf 13724936103172250681444) (lf 134150351650836) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1286293) (lf 100066497314840) (lf 1286293) (lf 1286293)) (node (lf 1499191) (lf 7084369471799921393704) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 8707493781512778776584) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 9003074047650059616292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 16107724912) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 16912449656) (lf 516143) (lf 516143)) (node (lf 9003074085041038983332) (lf 134149546344456) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293453) (lf 14495973424) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 13556596784) (lf 155659)) (node (lf 1269903) (lf 100066497855542) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 864793391090106426) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 738667307924226060) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 92918464454789) (lf 3244363) (lf 8117477222917199183932) (lf 92918464454789)) (node (lf 22542605918217) (lf 9297996761853464100880) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 860285396368900132) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 8117306064141126238228) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035172900632860393480) (lf 3424633) (lf 129757136912476) (lf 10035172900632860393480)) (node (lf 62125695688745) (lf 92369446043676) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076798002144061472918) (lf 1044940129527726140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880247) (lf 945846087204601892) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188937) (lf 878304192388087836) (lf 31338296188937) (lf 31338296188937)) (node (lf 66524816023577) (lf 123156980039726) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 9002749773083725561864) (lf 942181) (lf 942181)) (node (lf 2105591) (lf 120957419880486) (lf 2105591) (lf 2105591)))) (node (node (node (lf 872488965) (lf 3506473) (lf 1098999263142838320) (lf 872488965)) (node (lf 6509830161) (lf 981902379597906006) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 860264503768612872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 118756651433996) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3408215) (lf 972886384317087812) (lf 11476770955)) (node (lf 57727649128457) (lf 819740897712504856) (lf 57727649128457) (lf 57727649128457)) (node (lf 12470512453668770955282) (lf 118758396649510) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 132507192107241) (lf 8117369114535909539860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 3539327) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 10469965852) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 14093639762) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 8707709969688055742500) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 1008898686447255592) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 131953878499386) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 1044909887320358920) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 7453367404769078444074) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 1044938474622779448) (lf 13221601413)) (node (lf 1466531) (lf 783705503086870544) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 1062954524547579912) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 107761535320076) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940491) (lf 3473761) (lf 9003074065242245660740) (lf 9731940491)) (node (lf 10994520702000933650442) (lf 12885426200) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16443482323) (lf 12818251824) (lf 16443482323) (lf 16443482323)) (node (lf 16846332147) (lf 972885281584218132) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 963877532305375248) (lf 1220629) (lf 1220629)) (node (lf 16443138213) (lf 95668786282536) (lf 16443138213) (lf 16443138213)) (node (lf 1843421) (lf 1098993770618060882) (lf 1843421) (lf 1843421)) (node (lf 68727329366109) (lf 120957285662756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51131384569877) (lf 12885450816) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472891) (lf 131955757547606) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 9002893888271801679880) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 8560280135584721895466) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 15570108472) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 95667175669776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906463941) (lf 747678908379611156) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 8117513225325939146764) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956875) (lf 3342701) (lf 8117513259410799607882) (lf 9731956875)) (node (lf 61026184060967) (lf 100063611633688) (lf 61026184060967) (lf 61026184060967)) (node (lf 990910679371776148) (lf 105015977410616) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1675407239156768868) (lf 8560280123490093989908) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1677910023) (lf 107215269134360) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855638) (lf 8265006128515753967656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 7453151213295266594824) (lf 1827031) (lf 1827031)) (node (lf 139104664527069) (lf 118758396264486) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117288054694580748428) (lf 1597560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564847) (lf 8855274920576303972398) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 990910674404868104) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 134148203675696) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1769520) (lf 1106053)) (node (lf 1564823) (lf 963877535123947578) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 1008911877701107776) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 7748371178268217606156) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92368171745412) (lf 3359055) (lf 127555966140476) (lf 92368171745412)) (node (lf 57727649128487) (lf 9298023783451228373008) (lf 57727649128487) (lf 57727649128487)) (node (lf 12322920488879339913230) (lf 891817740586237988) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 7231889370199221420052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035244966473436856328) (lf 3187075) (lf 134156257230956) (lf 10035244966473436856328)) (node (lf 35737416572945) (lf 7895963154052764991516) (lf 35737416572945) (lf 35737416572945)) (node (lf 1794139) (lf 13153894463) (lf 1794139) (lf 1794139)) (node (lf 66528440393785) (lf 1062939679261065252) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330428900450345598984) (lf 1008913529384468508) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 972868788104249352) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 990910676418134054) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 7748515314347014651954) (lf 1409392645)) (node (lf 15100813469) (lf 1135024766928781398) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442498) (lf 105012487651336) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960523) (lf 846753699786588172) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476885643) (lf 3539287) (lf 14497120324) (lf 11476885643)) (node (lf 92919941079177) (lf 1008892084880637976) (lf 92919941079177) (lf 92919941079177)) (node (lf 16309248211) (lf 860290894329774122) (lf 16309248211) (lf 16309248211)) (node (lf 140753663541484) (lf 990873288056438804) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570256915) (lf 123158389325859) (lf 5570256915) (lf 5570256915)) (node (lf 12550824083) (lf 819740902141902876) (lf 12550824083) (lf 12550824083)) (node (lf 68725987057693) (lf 1827032) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 7748515306650433257508) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 11677319203) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 117660629778496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 9127264264) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 8117450191423830261802) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 118760409694264) (lf 7231862348606289805445)) (node (lf 10773348921001831055364) (lf 1080943082922508304) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328513094792527882) (lf 860280996711710732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 108861046964236) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537279629) (lf 3162467) (lf 127556637229126) (lf 10537279629)) (node (lf 102816082649227) (lf 15033171992) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443400341) (lf 1564720) (lf 16443400341) (lf 16443400341)) (node (lf 16577880243) (lf 8117459186528457113620) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243008891927830546) (lf 107212852920344) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 16443220117) (lf 113260972589096) (lf 16443220117) (lf 16443220117)) (node (lf 15101304989) (lf 5460866824533992112136) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419804) (lf 8707809048879858073636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280084) (lf 14362894422) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 131956025983066) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 8117477194329896861704) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 11945787440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 1044956066809086008) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 113259361976336) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906463885) (lf 846758098034458644) (lf 15906463885) (lf 15906463885)) (node (lf 7584211023) (lf 1098997065730392076) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3457393) (lf 9003002010946742485066) (lf 11745222795)) (node (lf 91277957943849737030778894) (lf 1008911876090232856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269854576788) (lf 778296) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549861) (lf 747687701855387684) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175943) (lf 119859854393368) (lf 3691175943) (lf 3691175943)) (node (lf 1107989974220161190) (lf 8265069178910537269288) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348640) (lf 8707529810309797806088) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445872513900345131196) (lf 118758396330022) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8117414157133615890572) (lf 878304193596047406) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268288241696) (lf 8855446057362144362542) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108203214782563847118569510) (lf 9003001974662858768392) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3277077) (lf 990895278289027120) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 16375513136) (lf 1597573)) (node (lf 2214830105) (lf 1135014320964337722) (lf 2214830105) (lf 2214830105)) (node (lf 1613957) (lf 8855446079352376918102) (lf 1613957) (lf 1613957)) (node (lf 132506789404841) (lf 9002749775282748817420) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 3539279) (lf 990910677894529084) (lf 1006739467)) (node (lf 31339370061861) (lf 8265123208911926280208) (lf 31339370061861) (lf 31339370061861)) (node (lf 999912930287337614) (lf 945860936114782244) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129722695729) (lf 8707628896098669903892) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 3441021) (lf 9003074085033454960744) (lf 720655664502898824)) (node (lf 11215908654132681310224) (lf 100066027552796) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357961242) (lf 990899682979577924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259515448) (lf 11006312484) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378251) (lf 11274616867) (lf 1946378251) (lf 1946378251)) (node (lf 94902964506261946789871642) (lf 123157516910646) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925349) (lf 93467615510536) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 882798990016774186) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 120958225186866) (lf 4630683653)) (node (lf 1008911880453062800) (lf 1080987068958376032) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8486466157489704943750) (lf 882810539452432392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 990868890009927692) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559947) (lf 3178845) (lf 134153572876356) (lf 15944059559947)) (node (lf 92919873962120) (lf 11274616856) (lf 92919873962120) (lf 92919873962120)) (node (lf 120410953375891) (lf 11409285162) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255348851) (lf 103364025614356) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013707411) (lf 756694357259911184) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 8265006121918684200988) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101305051) (lf 15570108511) (lf 15101305051) (lf 15101305051)) (node (lf 16846250203) (lf 9002893903664964468772) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 12214255651) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 12885884992) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 1062924286098341896) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 8707755008982864412714) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 13288128568) (lf 4764803079)) (node (lf 15369314469) (lf 6862891436130552741904) (lf 15369314469) (lf 15369314469)) (node (lf 15772278987) (lf 882810539720867852) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 8117477196528920117260) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1140973579) (lf 3342691) (lf 1044953874094161990) (lf 1140973579)) (node (lf 1053944579064422562) (lf 819750793317302296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443449541) (lf 127556167467056) (lf 16443449541) (lf 16443449541)) (node (lf 9224480056519836713138) (lf 14496727060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 1335320) (lf 10537312403) (lf 10537312403)) (node (lf 134153036513428) (lf 131952670539816) (lf 134153036513428) (lf 134153036513428)) (node (lf 16980353181) (lf 76974940848136) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 1062968270321975332) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914386186381) (lf 15033983072) (lf 103914386186381) (lf 103914386186381)) (node (lf 1135012671898730652) (lf 15033368672) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676901) (lf 14496628744) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 108856349229104) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271621) (lf 3342661) (lf 1099005860212703288) (lf 13745036271621)) (node (lf 6715398561535624495238) (lf 131951059927056) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906611341) (lf 9932627988) (lf 15906611341) (lf 15906611341)) (node (lf 7449731119) (lf 8707908114877520871436) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 3178869) (lf 127557442535506) (lf 13892968591)) (node (lf 131403384938639) (lf 1008926169741606936) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 127550328660024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 765702099828031524) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 13087211544) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 8855446054063609479208) (lf 35737953558569) (lf 35737953558569)) (node (lf 141302345474265) (lf 7231862342004387381256) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872510601273245884) (lf 1098969576328593446) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 221199) (lf 1135014320159031342) (lf 221199) (lf 221199)) (node (lf 106115624304800) (lf 8265006136212335362102) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638257831) (lf 7231790286609372577804) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 13153894448) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 1098986069003108400) (lf 286725)) (node (lf 1319055) (lf 981891933365026870) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 8855446061760190873654) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 8117234002149041668108) (lf 15503777959) (lf 15503777959))) (node (node (lf 2751668233) (lf 3457353) (lf 108864268189756) (lf 2751668233)) (node (lf 1384489) (lf 8264961079325340647440) (lf 1384489) (lf 1384489)) (node (lf 1062970471896088716) (lf 1098983322371915796) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040943823) (lf 7231862348601457147924) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175837705) (lf 3342709) (lf 15839461484) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 1135030259721961496) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 12617244732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798647) (lf 882795691481890852) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 13087506460) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279136281) (lf 113261375242286) (lf 66524279136281) (lf 66524279136281)) (node (lf 1153045214564909216) (lf 972867688592605192) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 974959) (lf 972885282792177702) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3309863) (lf 129756868476976) (lf 1204363)) (node (lf 4362346521) (lf 107215269593152) (lf 4362346521) (lf 4362346521)) (node (lf 6912925767) (lf 1080987063925211232) (lf 6912925767) (lf 6912925767)) (node (lf 128108541542568) (lf 846753699786522636) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5033517067) (lf 3293523) (lf 9003074060844199149628) (lf 5033517067)) (node (lf 57727112224777) (lf 9298167898639304491024) (lf 57727112224777) (lf 57727112224777)) (node (lf 12470512453668972421186) (lf 1098983323445657636) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13577380161132323242032) (lf 118757188304916) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 63225878470707) (lf 119857237147676) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675162) (lf 13557555274) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 7231970443788607258660) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107127819) (lf 864783498371137576) (lf 6107127819) (lf 6107127819)) (node (lf 103916399648923) (lf 113262180548666) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 891787497708060680) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 990885382684344362) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 8707908135768241799218) (lf 13221568645)) (node (lf 1351843) (lf 138551552344184) (lf 1351843) (lf 1351843)) (node (lf 180326886850628) (lf 9127583752) (lf 180326886850628) (lf 180326886850628)) (node (lf 16846250187) (lf 972880883000770572) (lf 16846250187) (lf 16846250187))) (node (node (lf 1206980094170578948) (lf 3375457) (lf 1098997069488488516) (lf 1206980094170578948)) (node (lf 127554691563656) (lf 11677319192) (lf 127554691563656) (lf 127554691563656)) (node (lf 16443449555) (lf 1062954526829281322) (lf 16443449555) (lf 16443449555)) (node (lf 8255332403) (lf 8707709960891962720276) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 878297594512916496) (lf 14161240211) (lf 14161240211)) (node (lf 12685041813) (lf 1008892086491807772) (lf 12685041813) (lf 12685041813)) (node (lf 14832853149) (lf 16376127604) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 8117477209723059650596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129505521685) (lf 13087752250) (lf 51129505521685) (lf 51129505521685)) (node (lf 1423205656265465884) (lf 13825409102) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7315693637) (lf 107761266884616) (lf 7315693637) (lf 7315693637)) (node (lf 1157563658807279808) (lf 129753781469226) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11208302727) (lf 3375425) (lf 14093533240) (lf 11208302727)) (node (lf 56628540137479) (lf 9297861653864642740240) (lf 56628540137479) (lf 56628540137479)) (node (lf 129207314800843) (lf 1062954524816015372) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 127552744914956) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723147) (lf 3244397) (lf 127556905664586) (lf 5301723147)) (node (lf 26941189349415) (lf 981884780365135896) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443482261) (lf 882810542271004722) (lf 16443482261) (lf 16443482261)) (node (lf 1675407239156768882) (lf 8117513229723985657876) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1220741) (lf 107214597963800) (lf 1220741) (lf 1220741)) (node (lf 31339772796967) (lf 819747499211669544) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 9002641686692668473352) (lf 778319) (lf 778319)) (node (lf 141304224653533) (lf 91263223595046) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506572181645) (lf 983075) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581247) (lf 7084369475098456277038) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 8560235080896750436360) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 120952453529648) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548875) (lf 3490079) (lf 118760812396592) (lf 548875)) (node (lf 1564827) (lf 107214598504502) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 8855446063959214129210) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 738667308461096972) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 756683911430455428) (lf 3260747) (lf 115461338054716) (lf 756683911430455428)) (node (lf 57727112241189) (lf 8043645186436697161744) (lf 57727112241189) (lf 57727112241189)) (node (lf 43435743043599) (lf 105014366765092) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 8560027921910960783380) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035244958226898321416) (lf 3449251) (lf 134155183489116) (lf 10035244958226898321416)) (node (lf 35737416622097) (lf 6862945485923151052828) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 1062954528037240892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 118758262046756) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330320810210796666888) (lf 927848736091652124) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279021593) (lf 131953073193006) (lf 66524279021593) (lf 66524279021593)) (node (lf 827459) (lf 747672308155727880) (lf 827459) (lf 827459)) (node (lf 2105583) (lf 127554489745446) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1099008059235991600) (lf 1409359877)) (node (lf 6510092321) (lf 1008923977362178134) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 860268901815189512) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449976939) (lf 990868890009862156) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3424599) (lf 111063828348996) (lf 13624254603)) (node (lf 57728185999369) (lf 837755296490422296) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698602707) (lf 105014769352746) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347177) (lf 8707664924895688933396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570207763) (lf 107212852977692) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 138548935098396) (lf 12550856883) (lf 12550856883)) (node (lf 68725987057755) (lf 1769535) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 9002857874867945439268) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 1080956280485314600) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 12483231802) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 1062924286098276360) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 107763548586026) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 1062952873400696888) (lf 11074183301)) (node (lf 1351717) (lf 819734300642705424) (lf 1351717) (lf 1351717)) (node (lf 58829979607051) (lf 1098983321566609416) (lf 58829979607051) (lf 58829979607051)) (node (lf 1941613) (lf 972885281047347212) (lf 1941613) (lf 1941613))) (node (node (lf 10537246859) (lf 3490145) (lf 115462009143366) (lf 10537246859)) (node (lf 10994736881380318601250) (lf 13825064984) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14832787605) (lf 105015977410608) (lf 14832787605) (lf 14832787605)) (node (lf 16443662547) (lf 8117450179329202356244) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 1008913528579162128) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443138197) (lf 100066832859176) (lf 16443138197) (lf 16443138197)) (node (lf 16980386013) (lf 120960775323711) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 127554355527716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569869) (lf 13087801408) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685107357) (lf 14362280022) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 108860778528776) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 8707908131370195288106) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 15838576696) (lf 11208417415)) (node (lf 100617059377319) (lf 100065222246416) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624713357) (lf 860280997248581652) (lf 13624713357) (lf 13624713357)) (node (lf 1135039063399416036) (lf 8707809035685718540300) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9731956871) (lf 3285391) (lf 9002956974950468698186) (lf 9731956871)) (node (lf 61026049810447) (lf 864793387331960856) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098999269854691476) (lf 107764957872184) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549875) (lf 8707854076080038838292) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691192343) (lf 113262784528408) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 8855301938875533361192) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 81372987424776) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 1044926379994775590) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615939732) (lf 16912769148) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 9297996778346138517550) (lf 1581121) (lf 1581121)) (node (lf 7449927751) (lf 1044953869933412360) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 882808885621522480) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 14764703792) (lf 1138821)) (node (lf 1564815) (lf 981891933633462330) (lf 1564815) (lf 1564815)) (node (lf 1613893) (lf 9298167925027583557696) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 8117306059743079727116) (lf 7584161833) (lf 7584161833))) (node (node (lf 92368641532038) (lf 3440975) (lf 129754989428796) (lf 92368641532038)) (node (lf 31338833174537) (lf 8265069165716397735952) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717255) (lf 909832139095752740) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946225) (lf 93468420816916) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79724190736521) (lf 3219847) (lf 990910679370924114) (lf 79724190736521)) (node (lf 62126769446953) (lf 756690507358601244) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133398278219) (lf 13154902084) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621122617) (lf 1098968476816900132) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10330428900450345582600) (lf 1080971123422527516) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 105565330604086) (lf 33539064487979) (lf 33539064487979)) (node (lf 876611) (lf 8560036922513145774088) (lf 876611) (lf 876611)) (node (lf 2056431) (lf 1044953871946678310) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 972885283597484082) (lf 2483134469)) (node (lf 12953329809) (lf 1008926176385433690) (lf 12953329809) (lf 12953329809)) (node (lf 963883583311200390) (lf 860285394489851912) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255266891) (lf 9395699724) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 3359067) (lf 120959433146436) (lf 13624500363)) (node (lf 128104447402149) (lf 1080949679992307736) (lf 128104447402149) (lf 128104447402149)) (node (lf 14698569875) (lf 882810541734133802) (lf 14698569875) (lf 14698569875)) (node (lf 140753663541480) (lf 1044916484390191124) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570453523) (lf 13087211555) (lf 5570453523) (lf 5570453523)) (node (lf 16308986035) (lf 837755300651417628) (lf 16308986035) (lf 16308986035)) (node (lf 1567320846489067610) (lf 14765514844) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 972885282657959972) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 11678277678) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 119859653066816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1597603) (lf 118756383064072) (lf 1597603) (lf 1597603)) (node (lf 8657969217) (lf 8707746001783609655338) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1105927) (lf 3506487) (lf 990899676335603768) (lf 1105927)) (node (lf 10773348921001831055364) (lf 79172890460176) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 105012756086796) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 8707754992490189996044) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3228003) (lf 129755660517446) (lf 10537246853)) (node (lf 129205167055019) (lf 16107044888) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832836805) (lf 778288) (lf 14832836805) (lf 14832836805)) (node (lf 16846315731) (lf 111060607123476) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243006692703223812) (lf 92369915805720) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443023509) (lf 117659019165736) (lf 16443023509) (lf 16443023509)) (node (lf 139103322218653) (lf 6051162634893771505672) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 9002956954059747770404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 14631329882) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980123837) (lf 14630715482) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 8560199052099731406856) (lf 15638241445) (lf 15638241445)) (node (lf 3318163) (lf 118759201587248) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1062970465587003448) (lf 1122313)) (node (lf 127005875314855) (lf 117657408552976) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611397) (lf 860290892853379092) (lf 15906611397) (lf 15906611397)) (node (lf 7584210991) (lf 8560280119092047478796) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3482023) (lf 9003056054142271029322) (lf 13892706443)) (node (lf 96218744414351) (lf 1080969471201902616) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 115461539381304) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 91270471270436) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 123158389325848) (lf 5838921751) (lf 5838921751)) (node (lf 1107989974220161174) (lf 9298086847040151207976) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12987084341976450695200) (lf 6125057697579801018376) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345000124) (lf 990883183661088806) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270359) (lf 1008913530592428078) (lf 270359) (lf 270359)) (node (lf 96718788228421268288176160) (lf 7084387493895012302902) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040927463) (lf 6051198665889813790732) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 1044938474622779440) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 118761349333040) (lf 1138823)) (node (lf 2214830097) (lf 1008913531800387648) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 8855446081551400173658) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 91268860657676) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812045835) (lf 3162451) (lf 8560280145480326545468) (lf 1812045835)) (node (lf 26940786647049) (lf 981863891657768976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071978770998050958) (lf 118760074936356) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084186161) (lf 81367618945044) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 79724123619464) (lf 3506557) (lf 79724123619464) (lf 79724123619464)) (node (lf 11216124835161333678120) (lf 102265050841116) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 104576584825608357357895706) (lf 1062957277017636932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872496543863466164280) (lf 118758262112292) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959660571) (lf 11275624488) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 8707628889501600137224) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 11408900138) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 127555295051826) (lf 4630814725)) (node (lf 303139) (lf 123158389522528) (lf 303139) (lf 303139)) (node (lf 7047012421) (lf 891817738707189768) (lf 7047012421) (lf 7047012421)) (node (lf 16846266603) (lf 1044912086343680012) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559941) (lf 3244381) (lf 972892981386952772) (lf 15944059559941)) (node (lf 127554691580068) (lf 819747494782369816) (lf 127554691580068) (lf 127554691580068)) (node (lf 133605092909203) (lf 945860936517435434) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 7748479269057321205780) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 9663963152) (lf 14161191059) (lf 14161191059)) (node (lf 133602945163411) (lf 864776898415689756) (lf 133602945163411) (lf 133602945163411)) (node (lf 15101305051) (lf 15838576703) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 108862657576996) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 12215148598) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 138551351017536) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1098953083654176776) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 111062083518506) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 990900775847247928) (lf 2617368583)) (node (lf 1026913085091496068) (lf 7084252365015470014480) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893197963) (lf 909832137485139980) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868452) (lf 9002920912068589207564) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1140973575) (lf 3424615) (lf 8560280150977884684358) (lf 1140973575)) (node (lf 1053937981793255562) (lf 864786790262095896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14564237461) (lf 129755190755376) (lf 14564237461) (lf 14564237461)) (node (lf 2007157) (lf 120956211920916) (lf 2007157) (lf 2007157))) (node (node (lf 10537312403) (lf 548888) (lf 10537312403) (lf 10537312403)) (node (lf 134152365310100) (lf 11275272232) (lf 134152365310100) (lf 134152365310100)) (node (lf 16980353181) (lf 7748263089678137262088) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180253) (lf 8560280132286187012132) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 16107044899) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 138553498501216) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 120955406614536) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 111055640920112) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1677795333) (lf 3162439) (lf 1099008059235991608) (lf 1677795333)) (node (lf 8486322024707362447522) (lf 9664659472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129757137682628) (lf 12819005460) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194347) (lf 9003056020057410568204) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 3195253) (lf 129756465823826) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 119854821228568) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248573974) (lf 127550328922168) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147507) (lf 93469494558756) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429642887) (lf 138551552344088) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558553) (lf 1080956277599633448) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564942040) (lf 7305649318299359805448) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1056887) (lf 103365233573926) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 864791194952532022) (lf 188431) (lf 188431)) (node (lf 140750441922748) (lf 8855301946572114755638) (lf 140750441922748) (lf 140750441922748)) (node (lf 16040911047) (lf 7453151215494289850380) (lf 16040911047) (lf 16040911047)) (node (lf 3473689) (lf 945863679390810160) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p39260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f6208843c8873104421c4435882210d221bc411086d141e2b685068a1315b428443ff87ce0ffa1fec3e707f9160e2b48582a2631a0c898452b8ad614aa293c56b0a4d14962b585248a5315ac29445818ad216022bfc5690afd16162b48584a3fb17748e34c01849647f22dbc5b718010f6611983d8a2e715b48b9518387d6460a91dc12300d60a02402c5610aee232448d880507c2067c8b881d701b602ec08d5239832248de46587fd921e1ff2181c27d050618041814829921e20a2459c8d1116521564878854a46b21ec482523384661002918c7f7120948be12687370e620d0a916c0f901ea00aa915c01d0b42097a754c5610f7215da717cea91fea0724717522987da03c48ac5227848e17f48e580150505489611083bf2447067c0ea52218ba2189a6e1c22311a60754404c873101135ce39b83b48af715842bd4b658bfa189a572c6810cfe16e2560c71b157f232c486c90f121926a64d48ae515820e0455f4ae5871a0e1c5b249a9871e0e141c58ae492b335cc4ac838d135135ce1c7838b12d9358e6e18d63039235ca90fc5fd0c4547962f191e495db1e343ca8772958b2bb4562521da4322cb24d9c9b3144e0e244be521b8826192c2dc5219977a0efc5d74c018b52009414143b787d20eda5b8c04500ce023a5b3c6330142166416888dd1073219441c4aed95da0e241bf8b6695db2dc41c18c00958b2bb4562837d15f1485e00e8025011d48569079210a4270d0c01582d5036e0ee2908c0670505483e30286010f450cae122832aa41b1cdc1db47dd918a1f72905c043012948261bc817d0129481e20885fb0871481612485fd04fd480e07082f287730fa41dc520187d21cdc1dc51ff835e07c28fec64b016e0b82182c3ed060947ee1f3823307f90b3612180a1059947e618091f78d1a1a242dc51f58486028416951f3a3e6430c22190aca3e7111422090dc88071f1420151f18f521d5a8a3c40b0c76451c8f651ef807210628f6c243014e0b4a20cc5c7083120be2e38633080e090c050803905a620bc20c487b918a21ea8f5c12f007645d48b581568fef23143fb51e9871e1ba28f3c407039645e48d3887d0ff321943fc51e580a6097a8f1c5a50b4e1d0a8f0c59d0b3e1d0a899c6072265477e3e28584a3bb1efc3bc51db8f8a08ec20051d981e204821ecc3d923af1efc20051d58f5a0fd22bcc5610f6a15e28e9c23708013eb62e28faca3a317243198243014245f416891cfa29a204a8ddc2392375161e3e28586908f029c1684125922a211a08fc125040e047a2c3c5690476161a79ec0f302393cee79d85cd0b92433279dcf3b0b8a3cf28e6c14909810db61f1836ca397175c12f51af87be46ba19fc02b22720cfc1bb51c98bae471e025825ea38b15b489d802b0356086241dc9251075470e46491c1923620128dfc7330e6216e28dec237237703c4091425f848e097a140c249050144ce1249132a3730f9c20151b78342147a8dac677061a1aa224fc56f01fa127a8d9c739096a149a8d8c86f119f234446751af845e0fe28d6c049027200aa8d5c72f03520e7a8d4c3e90e7e19fc3d141f58476100a0f9c1f3040607d28c9c599232619728d3c12d02b1095e2e182568fb7205448b87daa34b1a1435a5199a33236da8d1c7370f4546863dd8772a33f196c8cec8e7102d466e45589250ff546662229054a32f1d3432e51958b32464e472891511a9464634e8658a31f1d343754253847e094a8bec23f22f946363188658a317101c20c51898c6619628c3c0d903b6078410c518590ee239e48488e683c7078c08c80d8a2ff1d3c375482fa2fe20ba3e9c7d312061baa8c1c71303020dda8c0c23f04b1222e445917f922a21d28bec03704b145ee00f8017012145e62e5803d083145de0978158a2eb173412c51738e2606042855171844608042bb880b124a231a8b7c40d0d7e04bc256516d82b245ae40c87f591de1fd28b4c88b122a1f7a8b3c1cb019145960b8870322c706548b0c72122bf20044688910a2bb1a0c35a515b840e0814182879b06f145663428304a2af0f8c0b7870506de1c8435cc853124a242a04cc0ad01b1025e04c8015012d197e2b485868cb7197c2c5865a8d671acc3c786b8a2ab18c432e413b8e7e0ed209cc13b027208628a9c847122a23f224fc68f093d45461f683028efb15bc34784a28ef71dec3c5877ca29f15bc24f487f922a222a3e5c7cb10fd453648a882ea29318cc8a44007800e000c31982d09f5b1d3c32e48e18c6618c47d648a58fa622923e6c7cd11c121363e9884c91031f34440514b911a242445148219042245c424514991ca19728a3c4550fae20da8a2c88b122a23928a1c34b1d49432e48b88209123175c2f185dd21950bfe1f682fe8faf1f5c44851419042245c418484b8f5e1c7240fc915103d20ce4258909106544fe46687ed91ee1fb289ec23101a207b289dc17b02fe00aa89cc17d02f200aa200c3e7080144de070830f022544d635a85d10d6d44ce0398282a26315ac22d849ea25f0f2c119840087ef0f7c1fb512d81160234015512b8f221e3c2088413094544a612480250b520a12893c207041a07c26e8c43f088a374212ac23f04a944963c9878b035e0eda891c06b00de0862890d121224600b40188df6a24744846b480371aa9448601780350076355a88fc22f07e9) (ReplayFast.packedGroup 6 0xee2975c7c910264602974c19f077e075a973c3c50f5a0fda972c88508914b8e1e1867aa5c31eac2bb52df8e5a0e8296ec7c10b094b6e32182dca5331f0494c52d98f5a4b5296bc7c30d6d4b561fb8759120621a2969c44b25a3221c46652cf85723572966c26f06f2084c8ac52cb915e13fa964c08302254b1e06d81fd0d554b1692d86a6a58708b404192c18af648dc0ca52458f6a49142bc52bf80ee098416052bd8f7a154c92f52bb85fe0c1434482e0a573020c08a92b7a27e15ea92cc3f524b2065295ad13906f14ace0758494a5631d0429552af88424ab6384817709fd19ee396819f07c214d43d582230ac2231c464885d2382240c1d0839f03aa075c3ac875722b6028431986c1025a1964472914d024a2354168832b0e0e19ec46c5271863649c2339c12511aa0cac383867311b149be33a926ea5571cec0d9834107754aa60dd8528924311a4241480990122482953c23901e6048a952c1a90e5e0e82951c06705014a862fe8280a53f4a041fb529d82e206522abc2350aae161294dc5530b094a6611a9214a52f17ec24d5295836214a2949c67509254a460428112823b083408e528f834214cc395851e923f222448f5277844649da946c0d504624a0a945c45b093d4a26079928781aa04823c0c1bb0e8214a2355c3a105924542352c6ab0f021a92942c7b707ed4a0e0798120a5031fbc437527f81e2454293ec7b907ed49ee33692798dea1dca93bc5792386075a93ac1a103ad49ce0789252a4e31ee41fb91b10aed49be0718492a4db03cc898526b8ba6189a934c8f50d51499e3da926583ae498e8e18576a4c319d42108494a4bf08e42c2525d83fe063a92dd2550af54966400886ea4af10842245255919e23e23f8c7f10225494e3429150a4a31a3c8a8524f82ae1fe4408524d8baa17ec313524b914a21e2924c72b0a39491e2bb92458eb2490e48188c8a4830f9c20152158aaa1612909c839102148260708112a4071f6446351f9846646e28f5c06300ca08628f3c7d5101d477e2e8862291f7080446e47f18fe223ea8eac683094146de02080d9003e023a8d3c5d1243d465e3958908a31f038c08951878f5645d629a8576a2e31a1418051678742218643088d2a2b71d5c2e28758900b088c4025157849a484a8a3c049230d2d9e1218b66867f0fac19f51378ac245c2181c2490605447e1f59208958b0fb48fc49b3849248524d4c03522cd25662e2918e925b17148cb492b870e455a494c0a7228d249e4ac89b2924b0f94901492393522b1248dc56923bd24661ef91d4922f08fc8f54419880e106248ac03d23cd211e31d8846921f1f0c35a49098ac646da47bc20922b507d63e081f491a300ec8ba4257847e095a0f1c04103c5231601e91a684a308fc12843f987be0fe2167c243059d0b4e12182d285a3090c16844598816116245dc22b226d0dbe1f1836e84db09041364269848209a2135c24104d50bce1f282f288ab102c22a436b87c60daa1b4c3e306d10bd61f282f4865b09141964329848a0ca2439c3df223d0fd61ef83f489571034255442d881210b2253c40d094d12a620684a88a3f158c28f44938ace124a406c873101921c6439887090c321cc430485990e621623f8c8730fe108064688200900f2344403489b91a2226a444c8d111751fbe46887ee90cb2344444480191a22002009c8650025218e4328862908b2194422481d90ca20723f3c8650fcd214643288508fab23143ea48c3918a230a3f2c8c50fc9229e46288a691eb23dc47a489991ee2262443c8f7110d20ae47b882a8beb243c2fa48af921e22ba442c90f1109240e48d89189173246c45c48d9924a23623ecc9250fb122de49288b6915724944554895924a225242ec92510b9214e492885291df23bc48148c191de230242dc8ef10b522fe48488be911b242444648439212210a3f0c9090fc1210648b884091ab245446a47c9922a1f2244fc915113d1e26494878891bf24b43c448dd92561e2246dc9270f11236649187888beb237c2fa459991b2166246bc8d70b31235646a8598902323742cc480f91b61662100c80f0401203640882009017203410047d990160802009c7d900251f563ea80128fa31f4400947cf8f9e004a3e4c7c90025096611f85c504b10e8e1f083a2873b0f841ce439f87c20e7a1d0c3e1074114862b185208a3b158c28e44fd8aca13f227fc56509fd12462b38490892b159c24a44538816114a22bc40b08ad11462058450895b103425645778ac215da2b9c5610ae515d62b085749d5308bc7545227856e489a6b9c3e91ae52dc615a8b70880708ec20152118492484290dc24b243548361f4920c8af308b42bc51af8f7246ba8f6c63b23d948fe11b91d8a39b1b6c8e65179880e45e291ec5c922f946ae1f091aaa36715ac8d9515987da456209dc3e902750c061f68300860f0fb418344a38ade128a16dc24b05b50b7e12582de85bb092c16e45238ad6148a234c41308d112762b7849c893715bc24d44a18ade12821bac3eb06e90de61f5837886f70fac1bd43bb87d20eea1dac3e907690ece1f483b285070924141427f849209fa142c24905090b8612582e089831054260427d849209f221dc4110875143e2b6850e8a1b15b4286450b8ada142a1b9c3eb06e50dde1f58376a25f0fa48974343849a0d0a171c24b05c5)) (q (ReplayFast.packedGroup 6 0x517605682e2a8b702840615459a87e0fac1f685e70bd60a140338c3ea8af0fa41f694558c9602dc1715441a88212aaa29c81304a551463fb8158a89f18ec22a544d806200bc635544b9a6e145c6954c7f9a6e072c63f5449820e3352a23c2850b4e0d0aa22c6bf0955510e2b380eb0401293e527838114a15106453881aa87f0fac1f6943d8c0e01cc142543b8b4a007c14254398b9246048ce9154a86f00fc2e7918b10fa20748c05435814650a2a19c501286301a421d542f814e18ec22b542d83d20f72a15c87b231550a640d87e5018d2f9e1f583ed07ce2f9c1c38adea84f0f0c5d2542587d20faca11c1490db60d0aa10c8e70cad507e128941da7fe030aa0dcc19070e2ffaa0cc37f15b1505e1f38acca82b0fa41f693fca8272ef45cb8387159950461f583e7281f2ef41bf8ba0a81b0fa41f692daa8170e5c5d854098d8204b4a03832b109e04943fb88fd02ae0e34374540787020dfca0154058d8204b4a02832b109e04943fb88fd23d347a40ab540587060e14a01c15724621ba22dec5bd2321500605080c6a3eb18cc8fa53ff8fc2205a9fec0ad05b54fee40a87cd102e239c2e1869d0cb24fe62c8861aa2d700ec0ab916b04a94fde28093f58bf610ea9f9c6c9026e12aa9f8d1810dd24fbe4778818a7db0fac1f693eb80ce09f29f4c3e10e5a23629f3c85310cd4f8e2d3843927c54f96125824906014f8e25f850e8dab1b6436a53e18e5a1d629efc6cf06bd4f7601d8250a7b71f0492f53d98f1a14329ebc7030e354f5611c87c10cbd4f4e103914ea7a31fcc0ab53cf8f1a1e6c358535b845a038c9ad857a83e3035411881f0a79b06ec3a08526a4871eac92153cb8452020c98053c981da03bc015529b8f7a4a6a940d28107f14f1e0cf872d073d4f1611d891aa7871ee49e041c1843e231c46687d90fda070408653c1845a15ea9dfc70902ee0dba897c30525761e3c897538b87862eb2201c23701e2100c9c553bd8a6a075a9ddc17127731c0c27e53b7864a1b7c1b053a985463c4a9c6d38d27523c8414f8fe8a7530ab41538f02a71b36846dd82a11af54dc646588cd121a23d439087870d412e6e2bd93b110b321644694403846e03c491f80ad17360be4125840326e246e41fe878d07920b842d780d3235b44e4015833106ed2e6e182878f080216de1e492ba8807100c91f80ad049603c411b8b9b08021e2c3c783050b6e46f40208067242200ac2d282e103660cd41db5167898e143a5cdc403247e02b407883c925760b842d2938c8807100c8de4791815a092c8d6462b8c420b1a201d23f015a08dc1fe83c905c216bc07891b90f1e0c14138826107aa0ef43e187910f161e941f38403267a0b2412580bb271e01dc020912d02864ea431593af17b918ae3158b9b15564ecc58e4b9ba76a459c9d98b9a8c572ebc596862b17ad4ed611181a10a624992315c2230c554ece1c38146a2cf2b2c5558adb033e088c8c3872d22cd4ec61c3816f0e0a0dba9d7cad517b62e74309892aa75b07340e78e04a7574eac5ec8531165d4eae2978535164d4ea6600824b0a5602d40da82e10b5e00aa9d3c1810a1d4e962978abaa7471cac92353a1845206529cfc7030e39437621090dca73b05bc0b88b98828f05bc9ca4143828e050c10c539b8c2e11229ccc04701294e5e00b801f01294e563d892c184524b029c9c23727231f0c8dc538f87ae4c0a9c6d21123794e2e8a893898f1e46e29c3c3d707fd4e160d783cf03d54e0e1f581f4a7030fa40d78218a6ff06bc1dc537d8f8645729bdc1b108c214a2982c08326094c5e16f8687262d4de606a811ea6ef1a3c07e84a0a69305dc9a45375815a4aa632182dea4030f4c900527d845e49f242fd34503764aa41dc462b833e1cbc29883a110be075a314c6290b3618aa9b9d13f02214dc607c827906094dbe11692b702254db602080d8a6d712bc285536980b609b29a6c68f26994d9e0418194a6cb192417053638e561d629b0c80110ad4d7e0218090a6bb47ac048535b89264d6644c88cc82bf06ac0af81eca6af0604286535586322d7a921c57724861d5a46fc85911bd4d4e13892baa48f1eac9235351a45a0c129a7c415082614929a6c0fd06094d2e0d781eea6931c241b65347893e3004928534588c606e429452cba596225a44ec80d11394d0e0bb870911f54d060da8218a67f14a4106914ea67b46e499dc78d0f1e4caa99cc80903ad217e403885ea66f1f142a68584a66b1ff4405533380920262998c04901b14cbe1f0885d0fb20e7c0b4832506ed4cb61068528a65309bc18082ff0f364ca2995c26f060a4ca61098378a64f181c039843aa4a303f4928532581861f9e3f3887ca6471f5441b532180ee098498fc60b05894c7611a92dc9e7b035479e52f987d24be298dd2430aed4c661068122a62f192c8a752a985be0b6c32592a8a62b22bc465531388fa1612988c8b911914c3e1fb81d7100e21ba2abc7bd0aad4c3645588c70af54c2e033802aa38b03448e2530982da05ac195884d0fa14b7e0cf92dea60f06ac0d6802aa5bf0f0c96f530582de0652981c23723ad48060d79200a60315ec91b8196a5ff1e343ca8778a5fb1ef439b8778a5f71c2c3d152f98e760edc36ac6d50f454bde11987c3080147fe11991fea5eb1e3c18252f390de4bc6467857aa5df01a404852ed8e7e) (q (ReplayFast.packedGroup 6 0xf42e085c70b1a163c004824107d20fac368834300420d241a68c911946314c6528adf1912327c3f9889f095613dc23a8c97014e1f2403093f51929327e0ac81cd193e13646504d1b99260d346904c3f801230fc2e785cd1a420d241a78cef1a0a31e4145803b1a4e4f7440d87f702b2073468d84d91a39312667c8c490011345e8c591850cb133c604882bc987f33c468b8009007e30fa693c12728e52fde36f9425064a0fa41f583e7070e0e345fb819f09e614b40eb880310ba0e7c9e386bd0dd5348e10b8209024133c668b8cf119f1344e43d917899f300fc6184cf180120a246664ce98512334265cc6330cba0f0c8f64ca98d7e45fa643c083158d31fe00483ed07ce3344630c2e7189f0fc45c24c4985120a2c6664be780120fc41738be6988b0fa41f6945c987f0a2c618cc3104a930de38c86e8986350ac40d4c2f85ce334256fc3e907da190ca2e492d8c6624b210ac0a30a2e115a004cc4f15be002461882150b8632a4a1f83eb07da30dc6918d4119d2094c40d87e5187e30bc6228067050a169ca328c49087e345a624c47b08ee318463f9400986f30dc617c215195250fc6174c37801232a41f483eb07da30dc6748c45189232ea61bc00919520fa41f583ed0b4a16b4142802100ce0d0c61b4c85804e0d0a624c2e300ce009ca234adf989e3124a2b8cbb0c662b7a62fc253189b467432c4c499a4e18c456fc2151862170c129881711ce464466a4009986208542e1823f0012312456f846f08f2317c20485eb189e0954409881711ce31346938d370c62455446a874d0d92351c2688d2a989b31246268ade98bf32a4a1f8d2295bf2b7c627c215186232a414382a1054e313a56fc21515be002461885c304aa205c4738cd50b7a18cc3188cbb28ae349a56fcd4118c2085c624846d08ee002461882150b8632a41f583ed225209241078c5f27da019c023828704aa204c40d887f0fca2b7c05c802b19760284a008d2718fe18ec09f944b08ad317e0048c31042a170c1f483ed188a0a9ca24825510361f94a2d80c318be026ca374c5f842a32a4a1f8cb9088630ca624cc491a2d313e9f68c3498930854654943f087e348a61ecc3d102500260048c3f986200fc68b8c31006e11ec63040099952085461885c3187e4fb414382530012335261fcc3100620854654943f187d00266188037007e085440b88e7189e00246248c66989f30c410a85c31a3e464431986311a2500262378008987f313c61f40099a8200243188d268013205c473881319520854618803128b200ec00485c3047e235436086c9232232146a984d51a9531262de86330c623122627c4431889313623d8d40842b085469d4c4998aa515c62f4c2d985a23aa620c06726bd30c610a8c99186234ea61ec87f08a930c6654946b287e3114617c4431a4530b63f2945a95bf50ec654477986260c6c56f421599520fac1f69205056e32643bc8ca907d60fb4902828705720adc62482150b9e1734128881b185a31e46178c8718e530b6654877907d60fb490282150b9a30c42e485cf0b1e0adc15c8c49047e17f4142802100ae204c40d8cf1189e30f462687c908f611b461680a3188108561f58ca907da481415b82b90ef23124143821504a9312601d944d185d085610a877919520fac1f692050572206c43d8cf9185e00ec6244c4f825a04bca388c369893313c8c58c3d09ba312267ccca9287e51dc6548779042a206c61883eb07da481415b944d19e3345c643c7f71a6213742628c871a9a062c63dc12f02ad30c66818cf119de137467c42158ef20fac65483ed240a0a1c15b9475289a09543bc9475103621ec10a8ca9287e45e42208c7a842b345c65485fd0f421e4c2ea821508ee1ad431042158dbe0fac65483ed240a1de415b821506be5094277421599520854a1f879d098a143c3c982090b0a144a3bcc3eb19520fb490282b9188a1de461885cd07d632a41f69205050e00c412a8c310062334c3bc85cd103621ec8c58d1699a7137c6984cc18e9a50e2618cca907d60fb490282b9056e50fc64a8c311926137c64f477999520fac1f69205056e51e43bc84e9194d1de61f58ca907da481410482b928f2085c660847908de11ec09183eb07da17f4142801f002a481415c943b01b2079466987930f321de41f4941119da32cca3d8cfb1a021d4ca054cd3986a336c6698cdf199e00c4a3fc75328713306a3c8cc109d23382660c3eb19520fb490282b9042e082408d947909be3304a088d0306aa33b2a08c3eb282251fc1878a4b06fe29baa3fc3eb07da2b1ca3ec37f170150461f3941099830fac1f692050572085c104811b07ce50ec660947b07e25046a088acca8f7340c1a78ce299830fa466083f1187231646598107072e29c2660c3e907ce2e941cb8cc0a8f351e46548cef19a234841a78ce706aa34141f883e907ce50ec5d28397196d51e6a3c9475a8ea32a2a3ccca9287e51de2208d22a8eb0fac1f6920505723112a39c12f28e30fa41f5942506861b446a64c31888230c2646c12d025e3234a128c9c9a2732dca2b8d12a8df190c1714cf187d60fb490282b9187250fc2208cf0a8230fac1f3941128db0e1c1c68b96a8770fa41f583ed05ba50ec16d546b856a4fb2a34cb4d061e2d4aa33c899116151961f483eb28c704f41a15461a2be0642a2fc8ef0dd1) (ReplayFast.packedGroup 6 0x862a24c2270321511e12484110c0e46fa9d3d3a70302131c28649738a6215da4b8c97112e616e2a1fc2210456089c524542d917e228aa15c22f044e2c12a12c22504522a92a0cc6870b714dce18980e126e615e2a0bc0e30cea1252a08c23b0f8a160aa05c0ad05c14d063c787970ee515ae2b59340a80f08e40904f3d84623cf2355c199041a1aaa9fac1a127e94fe611181d4a7eb088c0eb52e984424ba29f7c0e301ce1f7c06153a587020dfc58253338f624e7a987c03b1a214c36360832aa5ab1ec4114930d27752f9e0978be6a4d3079499952558d9e1302918c0670121486618c8112a2db00ec8b68254a39f22ac4854c8b8f624ed210ac517191608528e6c23f11a2473c42351a383ca4cc28c8c067056a011404a517f8e3235328bed3ef04a9452e1528254a25302b416f4c2380ce4e62471c6e911c6186a5a4cc231691356e09b86c918651b963a686e49aa7101c496918523dd353635f86e89847308c2988c289a9700dc2e182a104a9351e09b832c9a831f9c0634d3b8bda016c14d826a9a571c1446c4d278c860b8244ec22f0f720fe48d88ea8901f227424947d781c64dba008c5170816085444787d7114a203c00884ac9a43102c68b81370fa1347e321866e9a3b170c8be4d1b854a095a68bc5171889344e62b83f49a231afc67b91768fa322943e84d0f84521ec42bb8d0d957e1c82684c63111462294446887908ae000c20c4d0580b61f22633c6310a2e11423e9c56d0ade32a227dc7d310f113e605b864b08d1123e01e8c6722f1123627d84f9091e123447d40e9803e0362073c0e701d21f22680c15719ef48c43754b0786ee0de41998b0184ee16e257ec52f15b52ace5598b0715fa14d45804b078a6214cc5834ce987b61dda633cc6710f9337666e83f899bf1ed42bc87e1a4aa1aa23e7c7e10f9d3376934886c99b3019c04a4cc785ce09aa662c13f0981238e47788e2997f10548e64ca980d210da653c66f0c8212023adc7ab0eb5329638181710f660e341fc886b0ffa22bc4868195194713fc221872099431d040dd83b895df0f141e18aee993f1eb439592d4993b18c464bc5c71a2d3256363872d0659324e1248247057d32461e8920c95672acc9d28ab4991f1eec8d1411d84060472646c06104d5322e2ca84ac8d8b1b14364839e8fc705643fa87e299133114427c8a7109d31fe1d282e098f31cd42914c77a7f2195a639c0a3018531c62f6805b04d51156051863108a931be65481c9120a1fdc8bb4c6b8e6e1dd2624cc4904a931a64548c678ff2055a632c6f70ee9317638993a698b300dc0188d5a9893432c40a4c2f903621ec56ec03f0b9e462a134c2691932173c62442699932163c0048ce718ba31e4a0a803b025a32dc62c8add185e09a262dc5cd0d820954195812510252b76674800884d32b7440982550b1a1624195882104d12b7640f812515b931662c78ce700120d9c6774c578fb2219a629c221261d311609b8c4498a3173c01f9180988b1b242564c3fa886237261dc871122530ce196885110212fde1e28bb080bf05643fa88792315004e12080a500be004a5f5c6330cb92f9e28b84ac95bf17eca194add84d2164e2c9832a8b1f30fc56e8c530b1e329c1a48c8f192250546448c611915163e61f8add18a6163ca0a8c888b1f30fc56e8c930b1e314c56f946518d600f41f483eb0686049ca128c9d0d7e30cc3748beb22f2329443e8ca90ff205640ab821d17ee323a56fd425193a1afc2d68c4519122b7c6528be717d711f423a8ca1192e029c31d8517095a452c22b4be78b5a31146449425193a1afc0028c8d18d60d1c6478c91231621e447786e917ce322a56fc5ad188a32243199425193a1afc56f8c6b068e32443a786eb1202239c7d64adfa84a327435f8d13120a1bac3a283e907ce1d3c3a68c91285a328256ecadd0696163ca12834515be2fac6778c7319ee30ec6764beb95be0d1456e834d0696163ca128beb18ba3414a0a8c7f196d2fae5f58c5118ee50546378c6118e12fae3c9864f0f321dd45f58c571876316a62bc3e7282a315c65a8caf0e9e0fc45df4c57825e1afc01e800907da0f9c61d8ccf05ce3154a038b8498ab0fac1f68b80987732a4619cd1312092fae6328d09282a33646308cbe95bf0d141a68c691a22340ca0a8beb19912b761a68c3f15ba2b7a5f5cc6119c12b7664a8add18ce34041a28d0f282a331c6308cde95bb163c56e8beb18b12fce40f826a97d70d1462d940d18aa318462b4adda81a50941f483e723fa0d2c1a28add18de32fc6598cb5007a04bc5f5917702ae062c61982bb198a1c6490c4beb8fea21e48bc4add8dbe00241f483ed07ce2b746768ccd05ce2e145c184f307820efc5c9855d16352b768fe8c9f18ee342401e86bf025e333c63b800907d60fb41738beb1876062ca0b940715b92fae1f583ed07ce0aec686871917e650645f54c9fa3fa0fa41f38c6118e2336401e86bf025e327c15d8cdd0e324864374923102b1327e63883eb186a062ca0b94071591325668f940d196e0d146828c7f19dd318600483ed07ce31822c7cc3f00120fb41f3858f0b9617146498d1f068a50346688d0519de318465b458f987e50941f483eb1a36171c56f86d106860d341a78127193a163c6354adf80120fb41f38ca71aa60d14a068d111a0633846308cc88b1f)))) (q (q (ReplayFast.packedGroup 6 0x19cc1338cfd0733292c18c8abc84cf19442ce85bb0ce241f482c8eb720620e643708407007a45e4122812d296a0b8443a8f790136049446a87c904ce0caa67ec387071e2d3a1ccccfd20fa33fc82c8eb720620e647d4552996fe175c12e950520da5494a93cabd062e2b32a92c38d071e2d4aa91cb97062e2d3aa90c22f1a19547e1118d0caa3b02b417f551b8a2229daa8cd2390af553c621084fea8132b3418d8a4aa6ab4d5453f5405a80a0c4418b8b4ca80b2d4c1868b84a23b154c3b95047845e541a448c5d70dee2dfc83d889117c253c4778c38f15ad22462eb85e1223a22442dd825d20f61e3ca8c950906a20d147789047007a5014a048b52aa331e3c3cd8f612372081483d8351068a3bc48238377007a5014a8bcb4f16be0e1c55e4b7f96fe09745f095158c322d72064c0c90426046aa89d1bd2a23048ca87c0f30d215436754950ba36221caa83c7b925e621ca5bfc78f16fe542412e9506aa1308dc8dc55078c2654165de831716bd2dfe12e8b7eaa072ef4a80c31b14fd53fe8378719222953f653f94fb86262e42a7cce69020e378aa7bcb9306262a02a73c02701b153362ac8772a09b4134189831114e541365c2831b14d92dfea6683190c2a29fa37bc6f716fe41343c783ff0f2e3ca47a785d30eea539c5df83f11e393436686857aa9eb1c0c3828bd1174653ce0c094eb84de0de2a73c5d329d541363c783ff0f2e17842eb877529ce2eec5f18be1209a0fc43a7907ca09b175c826838b29e309745ae54e78f1e53cc3c785e10bae53c41ff874f20fa0fc45de825d29cd53ce12e8f62a9e3175c84a54ef8632296a064c59d0b361e8408e811b0ade03c434840c58e0a1c82001c0c900060312a76c12f0f9153ae3a78f52a9d301a49034f6396c219cc18b91d3177d3d867b08a73062e29a27b0c31906362d4a7aecabf0af51c1e0d783b68ce72d8418c8a80873304b4360863304861a7c01e84070e9a1d1c8bc887510fa049433988d50ff24c3419688c710061c1c4628157073215dc46e816f03ae08040818a7a96ff1bdc3cb878f16fe3d8c3ba83ff29d23c8c1f88f65177e1d441b18f6109b63d72a74c5d704ba1e3c1ff907b07e22ef4a73cb5329cb0e3c5664f638ba617847b154e38e0a1a8439090a7921a23ca796c0f105fd3c9654083c114e13c6611b80989b7b233447a86a096ff42942eb8f2c8def1bdc6de4ac396de2dfc1c68ac28def1a743c783ff0c162eec79285e1214e3c64a7182c7057e019c2cd87970f1e1bdca708be3297e0a141e282f926fe2caaa71c5e10f1e0ffc5dd90a71e32182c3cb879f16ba0a549c68ef5136653862ce878f0dee52fc19794b8a14f2f847bec38d15ad3cbe1878b8e9e4b1a743c783ff17761e5c3ba8be317c23cbc1f894bf0e9e0f147928b2b04ba4dfc5ae94bd052a3df2797c69d0c322d7412e8f2f0e323c626decf5104ba36f27bdc2f90d2136f63c785e10f2e1dd41ff90a729c236f47bd930ba99a2d727bdc29505563dea6dec5e10f1e429c3cb87750b4252f41dc81b70366535415582ad1b7a011498554e1a97e538430a8317177953865a98b6107822d42853d0a7209e1c641558b5ea9bf03c4a6ec2310245536e58d83111641536611881eaa9af05c496054d596c253545a88203035e1004a6254d587820f0c5a992331619534e034843891bf1cb446f54d18d8204b419654cf8d1e51d2a5ec59d0b3652f2a66c61316bd532e0ac800d018d5326118811aa98f04b498654c596c22c341e28b52a9870c545dd54c192161c72a5fcbe3175a4e2c1e09233177552f617c82812977007c16f54b98f2e0ed41db82f9296f02d416f54b585f20b72a59ca5b14e20f0c5404c658f2e1e3c63254b188de37129c5cb2b27162f8a6adc40d1ab534861228d2098bf172462f530184524c0295cc22525710cfe2d9833e986f16fc61b46e58b8a1b92a57c03d231531be2e28c6ea7f70a849fd53a38a5e4e8a9dec22327794c16112930490bf1d0442f49b3a7da26caa26d4a51281512ea26944a92e7088c4b95373845a4dca9fac53127e952b601b8254a95700ec12a4c8f87d2323aa54c039231545562e39154a8870f94a21527b8ab249ea938c22d24e152863d8892aa8e30ae4a5053c782fa51c29d3c713274d316601f8c58a6f70f0c9e3454b8a964dea973c22125cd461e1119186a3df101c8f7491b846e246a423c243108d07d61f381f491a308fc46848738f7221caa46c0452919475607991d4a94f080c1068120a94b0c2c4cf54a3814218cc168514b8b8200fc8a553578e264d5aa50c5d316c9527e2fb85f90f45527611f87c910260942a4dc535248952462a39490a9331c141b65497857a175c1625495815a02a48a854938aee4d6424a5491895e522aa47c6b308f6047aa46c2bb2395522e0d88526a91308d42c05487808e0242a42c08707064e82a41c79b0f2e1b74572548188d211faa3dc5a90b42188225dc739097551e60388436a8ef082c10281ec897706c425d854b0a4d4f8e010817b27c551d62ff8438a8e701b410c547184ea0de29d4c2a9055e4ea2a37d01528d737740838e62a8cb08c407782189b8b3714a32944d088642e2a32d44b1b8d3716a32944b1b895196a2690a8a8bb10fc79f5459a1b210fc88954578bda09aaa26c44508824352a25cde1087e373a2b7c56f01e6) (q (ReplayFast.packedGroup 6 0xb9408085bb1f06474401b82551026206c40f87e50186002c08f8fab0ce63d8c13590a50be653a4845527984d649de40f9452a48b065c0ce810104ce16ec37a8e68a3a3392c7d5cc6529891bd601b86f528b53e0e078823102412d6601b80030deb4ffc12a46739f5652f47c144bd83424ce49b1442b8f1e54220cec267033a065c144829d0b420334069954d2b0a3dca0cec19704ce2d743c79509033a07763c781d98a9a497a0cecb530f6e02ec5ad822f033a076458691d10dea23248e092e916a20f4463241d9a80a03c42d0859b0f421e7c11880cb01a219cc63281dd07a60864abc92ba833b50143478b5516b62d4c11787b7134202ec11f85a10b761e5c3388b6101aa2c34a628535230e076446388c9007622548e0825527ea4ef44098b5903fa06640cd819d2926124c3e4844d00ae10ac2958b57097a0334aac51d18f2e1e3c29692788deb1bd42bb91870a5a4d045b04f638d3a425a46dc72b11b519ce3d0879f22724e0410c92bb035609e401541f7961a2d4c7b194c52a16461a0cbc267032e3d8411f878f07fe49048dc8bdb04662cac1de89e307920f5c5d68be30cf6461a0cbd24529860b947b0878f063249dca7783ff248246e453d821b077a0f241eb8a710ce6067c3968535230e491c46388c910ba470496f91d12779064e0cb81f70325395e21f8e56ab2b07ec0ea52779ec21e3c8fc52459ec21e3c1ff9241237208cc1de94c305ca3d841e483d716ba53bc5348b5b16a219cc29a9187033e1cb44639277248a21748e892dea8231444a08559390aa52620ecc535230e470c0ec554d853a0a7c6da54efa9de2c32a61d54d16ba29f41858b8e9ec33d845ae94c314f956462cd94cf0b3a166c348958f887203e417f54cfaa8201cca67550f8b3a166c8ec950eab1b144c261850eab1706cc8965589815e1272ac3c3a506bd56163cb879f0f1e1e6c4d980672359560e3d99258ab030ddc142557f868a0ddaabed06f0d3a41b2abdc38f15ed55e60378282aaef55dc6dd82951b2155de15682931ef155d630c8dbaaae716742cd923f2a1f543c0905259844e4962aaac0ab2aa94d768bd80412aaa45ec3d0879f0082078c9ae557180ca143a9d1c229274555be3d88d0c8a9315243b9554180e60a0277ccd8705263be28b0c70522c24c12a8ec0f52a394f9e3d9822727cd30ee61d83f49ba3360caa08f32987730ec3904dcb9bde37446e5556d80e2141421d55678d3a42ea88ec7970f1e44726a9d1050d3a441a37bcee30d3a3b82064c23101aa0322133c6f704ce354cab3556b87920f5c5d68b7f17c555a602383490bc9559e4ef89e3077a1e3c5f08f1d1efa2eec920950907920f5c1ea8bdb14fa2eb45f18b2b0f6219ec9e05565a72e0b7aab1c70502de23eaab0cf5b052a3be2aafce13020e360aaaec7b12ab708a42bd40e9802a03a2aacc0d300554166a88812317b608c42bb8b2b0a5a14d482c555791362442aaac1dd01b15536aa6830d063229b2aa9cac7061a2af2a89c59d0b36544aaa8ca4b14f608a46864c878626321aaa7d14104d555365348313169954fe041808714d13c8e28884349aa7099c37b83bd0b3a1e3c3cd8f2307920f5c1ea92412372542410d8203040a081ca9f88910ba617546a982b906f23c748bd92bb29fa55241c3954b94960c4c563554997020c4c53754b585ce2b1a6a9c671057a52d47a8869f1e3a354c5658adb15562b5456c83e10e5a15848c385352486231caa3c71511b1354e34f87971aa5551652d8a7b276a29e26a9cd831dfe3ccc7a9818b1e963a2c26d84c91e9a149c3a68d5317b22f7c9da8b2ea937292c5658adb1556526c56a553f812e0e6478e8d830552020c534553794d2021c525549b8e5a526a791c2670dee1e6c79188910c1654fc78e953705722b64aa1868f159a4b9603b8381159e2b241bc816903022b44381953c912f4b9444b55378dee099c791953f1e3a54dcaa1cacd06222b1aa9bc2bd04de54dc56c554188823cfaa9fc8910c160ef42ce8f1d2a7e01dc15c879b073a0e341c38b9706ea0de4197816903022ed4381953d17661a3c5c282dd1dfe0b9c77b553d8842495c27f88ab11050e76338879b2a062ef4a9d953d06fe1a3c796844917422f1c164888306ea217444a8325065e12545d781fd073954fe15e9539071a0e1c5cb826f209a3d2c6c195110316144c7458347230554f63cd8bbd2a760dfc3478ba1178e0de42108181179d54eea998bbca7cf4ec49f383f4aa732ef4188837f172209bc5d05537959a54d61c08ac8aa670c445c84f2384ce549ca8295251e461a743148f20aa634b442bd552f86fe0e0c5a9552da3762e72a88c2390b3a166c8dd9510a9c72ef45cb87af29c554ae0178d7caa5308e432f489191223d3a83ec3ab05c140c60438b5291231a747a842678dee099c8188890a0b34d045f1503193be278c1de878f07920f5c1ea924123722eb45f18b2b17c22f6c10d8cff8f4e2dfe33d91749123099c5bf88910dee33fc5dd4ef1844e541a67fc5d70bc2178c1de825d06a20d145ae8be10f663bc483e8cff20b23adc818952907ea089c56b5529807a04b436087b307be16ec3cb878f0ce2219c8c5927b10ea2f8c09287471a560caa133cb7f11221bdca94878f2372081410d95092482175c2f0879b0bc60ef412e8351068a0f241eb935506ee) (ReplayFast.packedGroup 6 0x177c735871917c1186e0cb94c504cd0b3e0038a7d050e0b3a2f5c3810bd6186a167c5bb0b36444473494f91a96534c40a90d70f9a17ac21f861b2176177ca7f40078f1e001c3cd82cf0c16310c34f886500ee0ae492091b9040a0de4643868f29fa55243828c310626292c1c39550990f1e3c8dc820707fe45ec6cc48658b760a1c16785d518b2095440b8843102621fc8a68c430d3e1e3c00383ef049e16743388d9b09161a3c4328455057a49048dc82610436321c18e8a7b0af6231c41d825510361f9437a80c301ca0bd2643c313190e528c6ce8dd308be0b7a432cd5d1c9a11044328e549b3745341f782870b3a166c34882e5063a366ca5181072a5e36726cdc5d51aba393415e8271088251d472a4c43859e001c62182b90f361e3c8dc820506f245ec2ce8d9b0d1e53f416f954920de3e447e383872969366e3c791b9040e0ffc6ccc59d0b3616dc3484c438b760b3c2ea8c59050e095440b8843000e0fbc2ce859b1bc653e485d831d08820b9486b869110cb125c24142cf850e16eca6282cf10ca00dca5688131036453440f87e50d3a45ec2ce8bf30d1e0b7c7e280a129460c4c0614bf38b3a166c34894d305ca4354a518fc505f232347c748658d3a399a167d111298a093c7348d4b103621ec3c485bb217602940348091008652bc37b41758f5e24aa0b9c03f04a9001e826868f05fa0b9400382870b76166ca698173059e175415c8865006e52b4409881b103e21ec5f9817508323e125f9c41921512196826868f05fa0b9472a8425084649e470f42cf800e093c1678789857e011c91842cf82e6093c15f85bb050e1a743c482cf10251e2612a94ad007e3942167c69d0f124134172914d29460b3a3c4d04d05f252e47d442cf8d3a52e471f4173800e01dc14385bb0ce205cc30582b92a061ebc35088f3110a112493b904d0d1e0bf417281751f2105ce003807702e6105c167459797e6204a248c02101210b3e33895030f5e184c350844b10ca23e20b9c007049e16ec0b982be82eb1094211826a82e7413434782fd05ca0a1c338806704de0be4a3a819d059e00dc12a817502e6204a0bacfcf1f6e10fc7de4173a29a00dc12a881b0fca0f8c2b3823f108e028416694010dea0b440cf821f01c6165c407817302ea1f22167ce7d1cae394a052d0bb222210fc86b400fa29a159c42382d1059e003c05283e10e5a124c44c87890dfe1c0446a4007800e16ec14394c50baa316482682e52a9a095440d887b10264534a5184191c99001ea62860b209a1a3c33895030f5e1a8447c889b0baa001a17ecbb3063629d20fbc31b17660bf45da4007a97e53e4241841f14ea11342484001832e099c0fb8c43000e0fbc05d82870b762b5c53e8225010600045c780e124822f6c5f087b128a5000653e80bb0ce20b94347831f178a20fc422884101c6453440f88ed102a043412a87e90002225424a84930846211c135918d1b3e0be46cc4c438f1e4d748bd923326d930c656393b317190bf62109416800f52f405d8287049e16742dd859b05fa1a4489482c70ba61754a7e80071f5e366c6184007850e1a7c3c7867107fe49048dc83bd0466001caa2845b0a8611fa003c6330d3e0c4c643950b000e310c6f28db5188e231c32e87472a8d0bf6a5e869d0b7652c42ea82fd2a9b525c845c68f05f209c4a3a8faa85fb525c2ea85d305ca0a1c3c7826f05fa46e41028233211554be17c9496a9631a3c1728287049e0b046f082f904e200c47e2947504aa204c8a688472962439aa85c31327822e32a5ed4bd298a182ca7e87af0f1e19c492091b90436378c3508c8711f24bc453d54c5849e0b1aa5ed4bd0baa525c347827128ea52fe9228de2a97b1a3c12782c104e251d46f191110886435aa5cd04d04de0674a0483872a05366e018803f1b355086a108816800f2394476914d103a001c12a5245a176110486b41f7832e099c12781f729722eec53e830f248a2e3aa5cc1f7032e099c12792452099312682992e9007e3122a29c22d0af64e0689f810ca5d33dcc82e8c8d8be63232922c0410f421e7c9ae809122f6018c1388065057e451c2e9836283ef065c133824f03ee2eec53e830f171e0b1c15e860b04c209bc5f08b9f0f6624ac56b41f7a09a065c133824f058e0af4305826104de540c3d781f6a3a3414c6da90a588824172845c24f0b3e16ec3d0879f04a6204c40d914d10f6422c8a380d906be00641a18395059e18cc88a8ee322f242ea845c847013602bc168863321d13eae7d78fbb088236720fbd409125606765cb831b14dd065e0cb819d03ee08dcab94f83844219ce1e2891883ef099c0fb829f053a06740cb867317760c245c780f1280e3e0c5ed4869917221a27c1cad70f7216743c7879b25823bc40b4816f077a2e7c63294bf065e52e41bd4673853e0a8418b940501e2501c5dc87b52a4e08a47c141f7833a065c1338f6301e219cc5ae869d03ee501c5ad807716a608bc3da8f838af6232c4429437089507dea038b5b16a608bc3da87970f1e1e6c08d820504622af42bd88c710ba07dc1de8ef12a5e548c1bb832f24f60f720fbcb0d0f1e3e0c63281f69f071e6ca97952306ee3194192832f16c24dec5a84f63a80a2d72339d245032e06741338b5d0ce60ef4078812116a608e455e8b5b1f8e3bc4a5e952f11ee548a339c68f16ba))) (q (ReplayFast.packedGroup 6 0x5262064c0c9190e0c5c5ad80010c9e19c47b195048193321c7b0951101913ea67a7829f1bc13d8e309822f04cd03266438f610002193c33880c916a62ee459086170446099a79ec7b11cad3cbe21084ff8e0613fa73ec86710e5395e1148b9a9ca71ed42bd4e5182de06426e5c61304cd367e2a085289b3b03248238b2b078a19b45f14d9997722b341148d989b37411c5ce4d99959a2ee45cb8bbd0f6a2e6a643c0010ba2176c64385dd058209c434794751b8934fe8f98dca82eb184c0ba4c8791e2310a62cd04d14fa31267978bba98873d8ca028bbb06122e3a5f9cd831e6611147a748f1800220562ee85d1058d1ffe5668ac706222b5a37dc0d3227117d638283870e41099e3da8dbd0af5065e3dc92c0800f08c406a950e8003001c5f080070b4600040cb8101050e099c2dd88150b46000400382670bea01dc0cb8ad70f1e54245dd87ff17b608e41c69069011a022c2d0859d0b361e843cf879b0d222e3c079950f22523e941738f73050a1bec896913906ee220e0a282188df703cc37d47ff8f660e34127879b25823bc49d9930102d20ef45cf814d06f253841b1465f8e0a05bc8b1439d8f6a4b02003c0072afa168c0cb8267049e001c15f878f000254242fa808d011601dc2d0859d0b361e843cd861b159a2ef41ce838704722e5c13791ad0d2203b4a87865f0df702ac057856f2ada127230dc61b2a862b641379534873b2b345dc8bbd04521ed4309857b1196221422584170df61792003c5a3032e17d4000878f2a12220c1ce8267011a1ffc18885a3032e17d415c85d5050e099c2dd859b000e1a3ca698c4891c31d4c3a79078800f168c00082390baa1e3c0cb828704ce16742dd859b0d22122ca87906f0b0a414c8948473000d220e2d1800104ce065c2fa808d0f1e54243ff82b91106168c0cb85f50572000408082870b362384172868f063a534c41f881f25d123862d1800104721e3ca84859d170a543c7b9912905ce3e92441c78f0b460004a848bbd032e17d45668239011a022c080828704ce16842ce85bb0b361e6c1c38b9704a60de440b91ad04260604421843b063a0b9434895892a1d1ffe15c85d30c1601dc14387970f1e19c43cd88830f6e23845ee8ad5044e0e344789583032a0ef43ff88010eea23d44888bdf0d421d3c39148f182d205bc1bc8b9c91c31edc18882b90c1601dc3cd839d11c22b64960816902de0de45d048e1845e1edc3cb878f0ce21e6c686857b2a0e232c46683bd121a23d43ba87230d421d3ca7a8b92873b0ae4305807707e223841ce8ad891c30ae4305879b071a550c34792e4910708fc2d185a10b7627345668bb9177a08a43da93b30af62e5c46583790ffa22140b481812272063c2248bb5013600eca55842925aa53b4409481585ca0c84420881504a517d62fa85a3000204040cb828704ce093c2dd878f2a120b1c15e8bbb0baa2f8444182e504de0c845cf88410702205412a8031007e36ca441c5f50b4600040cb8267049e0b1c15e82610ba6182c2ce859b0d222f84a888bdb0f1e54245dd822f01e61ecc2d185a10f2e1e6c79e811f02460334069820515ae0e34a509059173e234c9e3837710e249ec01583f506764e2a432c74711b11f7625785128d7b2ee432bc311171917d62d180010202065c1438267049e16742dd859b0f1e047ca889509058e17544328691225203cc091821b040a08c43ee824f058e54ec3d782bd04c217542e9860b050e08fc2dd86710062095440986571a8634fc85d906f222a3f1c350840708821c5447988f10bea236431c86bd11a9195e2dd828700620954409887f229a093c163953b0f5e122c2ea85d30c160af42cd86710f36195c20f8073264e125c142918317e634648298d15217a42bc7d788e10e2a029c8f6844708b2220c61ec72f11b12fce143803104aa205c473953b000e2fcc618cb85071a2b1a5f9c7af06222ee45908acd0ac215ec5f988c6800f418c0038fa497e7217418883e5064a06141978ba5033e4dec3ec915505d23efa32bc24f057a3eac319865706222b34618844120a642d40c5851317e63b22618d05d21a2062c2898ed117e713242874865849e0af43c7950902020a1c172868f04e2422ca3a87dd0cae18cc92247dd99f2371a32bc28700620954409881b102e45343ee884305a20c7400580890c364294829461b871a54e22f5c4f70a25001e31880a7000d10b61738c8d2282211a007c5f30859001e01f8c3d04a9000613381970002003c34780070f1e1e6c53e8b8f061e2eec56b80830bd649048dc8bdb040a186c15c8be106f24ecc5cf461b800e17ac347878f14fa2e3c1878bbb049e166c3cd82bf07fe46e40338205050a0244ab483768bd7001c53e8287049e16eca7c82c70baa316412a881b10f62b5c04184191b8d0c7e0c08378859f125444a8882801f099c0cb8001000e0b3c5f085d5178a16742cd869105ca0a1c2dd800f0572534c2f594ad1026205c40f884325d23df418f45eb850e395470f92771919003e13381970002001c53e82e5050e08fc2dd867129f2316412a8813102e210c473831f0f665534319800f0cad0b3e133819700020b3c003824f0c360afc2cd94d30b3a1a4417282870b760be41378b9f10ca52b44098817102a453440f88430f9a528c5f9831f1f4a17ac7dd48659caa399c71b843f1c9a) (q (ReplayFast.packedGroup 6 0x10fc868548582de521291cc22902de48e2aa8c0eb0b7705dc2dd48099012075298dd31b27c1543e1c68ef08b77108438485baa9f3543c2894423800253e400084230d0a544caa3554d85be02c408d554796be2ef41848b90aa8b05bca9cc7ab258154be39482651865422e836908b20b9542e097916ca9ff13142874fbd878a2ca2211d4ff084600047de94d58a9a4f6a7ded51300021a14a9794d52a160c247de8b8caa171a147de8b5a9f1f542c7c754d5957a0c245634fbd845e1d143cb878f2a4a517477888cb077a0f0442a950706122d44a6a8fbd076d54be00086830f4e544c5a98acd17722ecc1c7822920620db430c8bb50af64ecc9ca8d0d1196231c5cb81fb0f0a221445b8449083e317425284af176e14bc28e55138856108aa88c6190895543e2578c5c9f1f3d3c1448f8ea4774a8c91d550b85420a5477b5507970a0e3477883bd07820f145c18b1b035e0edc192832f1f6e2e02211c42329ff0004a7cc61f28b153d65d9830f170d53b65da94e381060db2a70cb93297b0c3c5df54b9958e0c3c56654b597720c3c5c647cf8f9e031aa58d4610e39526e1d282dca8d351745f29187165951763d8857aa8b319a43595239a47215d2211c0010d0a108ca29d45328b229cc1848a6ca8b329a4a29d469062a0c2c5c25405865e460a9aec18106f5319611d929a88470004342935d25ee025c34186710cd23194a2e938b2626001c1c7842314ea29b4075953f280a08741b68a770f4e14d4a4993b3083e51645374423871e0004342866918ca001c97b93130d060c2c0408b87084650169209404884719c42118b8901c61e9c10e879b0a6a514c9ad94930176113420f92c102d21434287841b0986121aa2ecb6124824bdc58689a1133a1a4c3c78b5b230e0ffc1de83c90cf62d42a2ccc5d26ae130c6dc542b96de29da632c3d718c950963348000a5ef0f5497b540594f60c2c5c6475b843a1e9c29a931b0eb54e2e525830b158d4d765af8a7f06162e42989ca5b06162c6a458d11305423d4a003ca8106162e4a000c00111622b5a000c8b1000e0004327878f2a120ffc92083bd07920f5c1ea949aa5d31dc49e252e5973e4ecc5f052cb82de1ff44868195055a031295fc08127654a1e5ee8387173949e695f93b2a4ef01dc1604dc39b8615da535c229044a29aa888cbdd179e1ed4a6b48b1800e490445848f387920d0c1af48b1800e22c44799110a25f399c38c8e6aa2231e3c3cd8bdb14fa2f8411480830f624ecc2bd8b9f07fe46e44638205046621741bb8b2b064a0f5c5f1937b07922eb2458c0072482444445894c30d1e025c00380010bb617742e8859b1b8a3ea420f9591299e10e417d801f225e53bc10e8b5b16aa29a43da857b26b2505a922cd5d1cce111472651118002001c45882370b3a166c201869101e6544cab9804108ea0254478c069093922c600380010bba1744478807711e622c4888924129fa1a3c3c791b90466466ea128a7f17ba2e845e38b2d0ac21ed42bd83e302de038c46581c10ffa063a888c2bf04de53f2458c8f3000e00042ee85d10c9e490488886711162098415f51118f1e19c415f91b904de086c6e5907994f60c4c5c648f38f1e542400348b182ea29bc5ce82251b95001e00388f315ad03261189286800f001c621868f1ec223cc06480010bb2166ca6988b101e201dc3c78b5d2282302e1c4822717b61ee4778819702d207ec0b78171173e2f3462e9357094a2f6c2bd88c7116e232c48683bd0f2e1e3c3cd8be12b1a186439184af0eee34345ea8be30f0a1d4428e48b191e62eea44cc7ed02191b1e10185268b774b2c24a4493871a0dfc605442388422dbc1b688b103f2226424a4133a0f23d3a003c8f3177600042ee85d10b76001c53e830f171e2b5c3478bc50ce24354099436d82e22dbc8cd819482672eec5f0838d0f66038c2b3822b07be278c4ef8b9f0e0a05bc98287fb10a6225446c87d906da12542498637073604cc36384231865001e5f08ad70b3a166c3c7800722222f6a003c38d0cda001c918cbe31656455629a83c52a1936762ae877691e723cc6ce8c43062e3d8407880010c9e1e3c33895051ec645045ad48f39b3a310c34780c90002193c5d98b530b36534c33895052a4e185c3d786a111e622bc1c78b6f29c62ed49ab85111772435e11482669b3b4554a818d9d22aa413486b8000a3e715342bf50d78f6e193c33886130d4223cc48690d7033a458e1c080c49b3b166c0649155209a1a3ca698d9d00021a3c327867114e6540c3d786130d4223e444d81f722c6538c2889356a2c717742e894b9057d45566ce80010b3a166c3c79111a2221a440789141a80e11f492f511184721e3c07993130241435e2ee85d121ab09bc15f4fbb9f7610fc7d750a5a8b242f283cd45d1e6541660b792c09b3b000432785d1019201dc6ce87b70bb6177433890590d1e41e456c942b17ba2f1c1338e53118e225430d92c103fe1254845c43f20a5186e30d82bea0f300042e885db0bba184c7a794372171416635e8f632a7536763388bb9159a08a4643c2670c262ef2064cc871ec254440644b6f82e23cba064c0c9190e2d745b78f611b3a2f827e7c32f192136761c58bdb1b3a00025b7c0c9190e2dbc00085d10bba3ea67d482ad0542360a064cc871ec254440644fbd864a0cbc5a78fb782de) (ReplayFast.packedGroup 6 0x231aacac6712b29569e0ce8561043a1ebc1b687970ce21e6c29a85771196231c3fe885d2b46460c1bb950302d2082c10282130e0606549f4807729ee046c1dd95a58c8a44a2ad1c325065e4deca7b559f957e1c7aaced3412b2b193c6e555898f2e1e3cab0c5590eed552610e8577119623243fe91c12b2a0642a9fc6130e41540e5c48311176953f65df8311172553de5d28311170553ce42e91ab176d50662fb8620a73f10ac1b6531f86222c6a24ac6130e3d0db61b6819d248241321b6c19d29fa1ebc3c7904d2a961e6c83c82290af6231c42e931f2a9246e41ff820504660ddc24a8325209a0f5c1e494f726f60db298fc2290f5e15ec465890d0d26530c1c38705276601dc5cd8261263e1c823e7c68b2831125658d831314b50db65c18369862629c20cec00105ca0db4143819d092a0404190883f103e1a143c7836903b22f6a1b4c68515ae1a145f087b113c227948fb82290f9e2f341b48b9f070e16dc465945c8f9f08a43428be10f621a3c344868d05ca1e6c3e78b9f02de0e1c38292c1273e395a3e7c6210f9d4e7e69d8d0c892b1a140ce800106da2b5c3428be10d0a12545ed8a7d0d1e2f144f089e523ee44449cf8bcd29c70894a71539f8d1e1a343cd90898a22567224ac68514fa08944f089e523ee1e6c5f087b128ba232c24a8bcd03ee2e7c1c385b6892b1a3c3428bc514fa038c338822517c251744638895092a107c4f0953f21114b9619b83b6a4bf2cac1e28be2a2230e349208bba86d31a144f089e506d247da0c7d237031d422604192e48383155492f419d838207740ce461ba2be512217ec53d2365067630d94090c36540c3d786130d1e0bf4000868d0d12567c1b6879b03ee503c0ce8d9b02de0314488890b1002214c982949914ee3cb61928d989b3756245b7461ba48207022dbc90d02ee1b7c9cf41c186da00042db81c10c362ee24e8c14d06b9186e56a8bdd0c261a1434686210f6e1a3c344879b044e0e3430d87cf2b4e2f2c4e4c07722c9186e1c682270f6e2e749d7816f1ec6098448888012ac206521b4c79b03ed07063da836d0d0a1a24346868f00021e6c4e4822f1ca6232c442890d03820da47b18ad886d3188456495a70f9e2b3c56c807715a2184c92b41c18b6e27241178e531196243442a88af03824d243da86890d1a1a3c00089d10c36503c6cd904702de4b0403b8f63178e0da49578bcf1b331e5c3cd84b10de61b721b4c0f1064a0cdc1b48d991e593d8e30991628c370004347868d0d1227242db86850c420db43cd826f2b4e1f3c03b94d30a263d8c5e38bcf222210841f8861b21120d141ba4f63845e394c465890d0f6a1e5c3c786710c263d8c1c6950f22ca1c7c32783bd0dbe1d3c3ba8bd09b3708bc72988cb121a1e5c3c78671281e2e846cd86131ec60ef438f864f0dbe1d3cad249d193a254942dc8b6f0c26458c638c4150822275462e89c2939316dc5668001038216dc5de868f17661a14346862102020b941b682870d121e6c114945d119622bc4868b6f176a1f3ca078c708f9f09bcad3818129a60dec8cd8c5c83ef09bcad141c18b6e07041178e531196243434287b506da1a34000879b0c42540c309910522c60674137831f0a2507062db868f05fa1ed42b0836d0ce21e6c4e489cd14e608b407193c126b6232c46388cd0ffa22543f681f7282e1094a048083021a028ca79819d07c605bc3ec818f0256070401a87ceab531b7c36e55a784de0b12796c2611e5956963ba8ba2ab470ccc1ba55a18a562edaacfd5850636272c4e785b8ab3b12c4acdc50b0a0e05fc21c5599882a1044283556180ee0b12a07d46d281d366690e940b299131c63da831d172e366441f93b3018a207c638519b849a105436d85b8a1bb12c428745b78f1e0db4342868d0d1e000431085b7086a144c8cd8acf15b22b4430990dca337144c47b9509237208cc88290d10c26110c8cd45b78d0a1a34000862106da1e3c344868f0f360ffc8dc8c93040a081c2db850f267b105425885b891ef4cf413788f68b6f10e400f82710b6d4c8672b93b326420312a93c95d12c216e2a92c9e913da16e24e8c9d113a616e227ec9db13ba16e21ccc33306ed0db6342800107323d84a92868515ae2eec5ae8389044e021c3478bc517c254543d9836d179a13f432f8b9e89fb1a1456b934913ca47dc27e879b03020ccc1bd827901e25582605c041012913f63428b5d0712021c3cd8bdb0f724b040b4816f02e22e7c5e684fd0a1e1b3c60555258732549ca8295250d0a5454000868d0c4a41b2ab0d1bb2ac2025227ec6890d1a1a3c3cd94cf08723cb41bd801f067a0b820bbc70902ee1e5c3cd88af10aa13f2acbc22928ba4b2c46555918e5e06a428e439988060e62ac4c7031156242c39055618082501aa9fcc5d082a12c48fb43998d0a0e64a9f809700021a343128de126aa54563099514a693092c1248f2c8e471c8cab0477fa2761432391c2a10e4513f627e9349094a0c9436e472385123e5a38fc7230efe1c7aac2c945128216e21ccc39915ad4d569aa8be0aa3f29fc1878b90a96b52d453d55138a5a14d42978b21176e03540d881eca84b1ec4a8f5313a6262c32003c00716c1108e05882de800300043cb878f24f50006a89842300021a14ab9861f284a1acaab9cb9316c20c245df556985ce3f02aacd105216a))))) (q (q (q (ReplayFast.packedGroup 6 0x236c59349cd8f6208a459089310a6a485219ecf25000e077400089cd02ca540c33f86812a3e2efc19e8ef106661bcc1de835caa3f1e6cad587972b5a059411887b104521584000867128d2541c20a8411138e31741e089d510e61c0c9f48866aa0f08c40af54698f62158433889cb139e544c5d28ae50aee0ccc4638d9928d1540e11889e113ca057aa7ac9ef13e2057a4e6cf25000e07740ce80010f3648c433f8681139a55cc4f789f1067a0e64102821302f2048c09080cd2259273600087970f36536c8aa898713062b9419986f31b321b744e68b24a9b71ec411487970f36272c4e78b2115ca14d419986f30aee366436e88cb176a129445793baa96f0ed4a5b83b6a46348c45dd4e7da7d239f29cfc1af079e4e7aa52d155163951a661e8bb4a6ff06dc16f53218dde146e3cb878f0a354c4eac9880aa597084c0915215919615da792c78f2a12001a0afc0d50ab6047c09094a702be07b402193c896ff084c090451b8cd6533219ec9ef13e216e2003c1dd033a00040039453296a33fc901851b14fa29cc1c6833d14de2afe114945d157e4c8219eca6d0d0629d4075838d1282251457283e50f2e1e3c3cd9047077a2dfc52d833d1e4a1bc46ce4b7f871a2ec40b483988a3706740038cff240652d4114945328ba232c486851b281e2dfc990830f172d146e0ce9203296a08a40ee8c490d0653d4a2e88c70f6219c49ad844d01c6158400087970f3656ac90a838d170a273c1f28ae5073205a410581810fb22ed496a84a50a36568290ac79b2b56067490194b504520774624945d119621543d880010f2e485418790471376541c5c983bd15ca0e6419986f102d20d740a69518a42b1e6cad5822928ba232c4868797139e2b941cc833303022ed496a9333094a56a2901d4b9149533fea8f8bbc97631ec4114856128ba411ca8c88c703861f625bfc22928ba232c3fe9305170124c642a89cb139e2e5c572816f0b6e52647968bb4867b19fc3cb81af26fe0edc12582df067a485233dcb21061e2c6a003c1dd033a00043c7800717c227ac4f38a7f17ba08b48dc83ff04660ef4596950307ae2ebc5f2867b28d1001e0ee819d00021e3c338879b000e2f6c53d8b8d13b6277456a8683044a0f945728bc30ace46e41ff820504662ca4a8183d717562f7c0cf87a70e5a0e645ce816f0e0a30fa003c1dd033a00043c787b123720ffc10d8233077a001c56b895b12be2aaca8183d715962dfc56d40078f1e0ffc1de91b90466086c3d8856103ba0674000879b000e29f45368a5b0d060f94a8183d714ea29c454080eb033e1cb429a8577226e231c0b7932f14dd001e3c783ff077a46e4119820504361ec40ee819d00024b2c003838712622c744de89c12a060f5c5ca8cff174524c63d892cb077a1e6cad58377294a0f241998ae5080a24c44c38cff138d001e0ee87b10f1e0ffc8dc821b04664b2c10280010f36001c5d8898713062b94a2e88cb121a4c841cc8b1c976307743d8878f07fe46e410d8233259608142b0819d00024c4ca5283c907ae2ec45c98ba307c2067c070816f24065172a52c79b2b560ddc1eb833313e22b92989c1dd0f621e3c1ff91b9043608cc96583bd040a067400085350aee232c463890d10ba4c4ca81932113825292990c7b1264152965ca89bd0cf54c4e3cd95ab06ee0c949bd83c9138e0ccc572400783ba1ec43c783ff2372086c11992cb040a0674000879b26265294a6d800707322b92965c3bd13be278cab58b2a800f00040ce94c32a0607743cb878f294a536c9658ae5000e1bcc1eb866b0ee9540e3c783c9273e53f61018400a5971ec411485350aee232c9658b51078653f2965c30b25962e02a7ec99d16a2268433d54db93760c2c4d154a5a94a26da9cfc67f0f2e0edc1dc824d066e0b7c90ac02915c907760ce81dd273e550a61ec70327d12e6ead18bb28d7b16bc348436d8f2e0f3c9bf95a503d5099621c8c5c83bb0db43c781d9033a4e7c34981dd0b4e16b4348836d0d7a4a340ce939f2a7607743cb879b04ca51b419991832a061bcc36e89cd894a4b52132c19d273e536ca9d8265187a53da0eec19d273e54ec90a940f29ee067413286bd03ba0db2132c19d04ca53f437c82292b29099611485610e0a05bc1f187af033a1e5c338945d2a322e6c46588c70482215448693e911b25264a83871d0e4e1ca4096831104ca1b8c4e68c32a9ef2e041888b96a9e718f4337521586da1e3ca798231242a53da930c0eb16de519c93055a386222e1aa7bd4f3033a4e7ca9d94f729fa1be41ed9588a9ef06743cb95ad29ee1af411487af0af6232c42a88c70ac219c4a8393e92b461c0ca8155ad835e0f3cad3c32f076d568e188819d02ca1af411487af0af6231c42e836d0f2e52448c18bb7064a0cbca7b91ab077a0354acec55b03e553ce1b6878f03b206749cf94db043a54ec35e8c3d071a273ca7994fd0df2067435e95958f2e1e3caca94cca9e71e6c0ce95ab0ac21ebc00087a10f2e1e7c3c786710a6a15dc463885d2b46460c1ba83772a06483c10587030b724fa432283bb29ed30f610e819d2b4e53f437c819d0ac21ebc3389589077a0f44a7b83e129e6540c381959d0a5a15142bb950d118e30f45db559d8ce25672ad5c249049a0dd2a79d589077a1ebc3cb878f23060c94aca87730a5a15142bb950d29e6) (ReplayFast.packedGroup 6 0x544e2d585b10d21541e3d983f4a9eb1044a7a5503a12e1a7484a4de19bc21a746f154f588261af4a77c0f3093953b63d887b3182530ee3d98c3aa9c303bc03a54db85ce3232a0dcaeb07022bda249c493283552660379088a8d310443cd82bd285601cc8445461845e088c1148ab0a8574f1c8d653b98c8a0b8a9cfcddd216a110486853839bba441422190d0a6b3377485a844522094d4e0c58edca6431754a0c53198bfe10d2965c07328e9498e3cd850f21ba10543e75231a78e0cfa3bfd5990efd485610292ca967b2bd410e8b3ca1bf17dc30082c09f471744a0c4f719ee20b9c7d150c98f2e1e6c2d986dd097200aa35ec5a90d7942263d087970f3e1e3c8444df18c2637c486f84412191471e05580a90431459e02680d8a23b01b421c51118c8a0b7a844d20f05093cb61a283ba9e4b17dc30082c49cfb080c98c4d9d865e3244695c20b06ed33a68b38512994712c42894c498a9e4f6a5bfc20516fd15761c6855c97ff19ac88e49d5837627525e5c531034244da5d8c54327992e2620a93cd14752afe1028376940314d493193bc93cb007c07c92ba93bb1c0c0b894610e4127562a191b2939b4ecc5ff49c5868a3662498c04b013124662da85b306720cdc9a9802a90171bc43bac7970f1e1dd423e87768e0f0f3c19b87068ddf1bc436e467b870e2afa2ddc96d070e28022dbd4ef1655146e7a582891f150bf621082fd0af512d62fb8624867b104c23f42fda6b24aca17ac0230871077635c80c4833b11ec359419b8492091c15e4177853e3652003c19d0f1e001c0bb819b03b2480a0cdc1dd15ae1a0c567800112c225745728681033a19c43cd908915a22b1c07593830b762b220bbc007033a1e3c0bb924103b233fa0bbc00702ee4a640ee819d0f1e066c62481c114f9066e1ea91da82ef001c0ee819d00021e6c0bb819b071a4444a3695ab170a273c590868307ca2b9410e8bb305fa0e642b380eb02d206044058bb5115e2dba0cdc78f03b219ec341819d00021e5c3c7851b043a066c2a786f9067a1ddc3d984b5077a15fc1fa851110d622bc37785b7061e50ac53a419b833a000417a87a7123208743d383c507ea21ac48688af10ce12d435d8683033a19c437785b7061e24fc4a18a7514de159c075870522c64fa438e85bf033516de42a8b8102de16dca4c8f2d17111bbe25a86f30b6a16cc000879b0666460c1cc948302d2129492c93bb0ddd246610e8683170a272c4e78bb314e60f9457280eb05fa1a0c5d98567139e272c572891912622e5c0b7880a85fb06640d082fd176d2466199918329d91bbe0418a768cf707740ce878f1892076453e455d82e21c0c11387b3078a246492c886b115e243465144b58d0219fc0ce80012b0a12d418789b68a3719ec52d44b58d0219fc0ce80012b0a2b9418789ba86db08142c242f5a9c22a020cdc70502de0f943d3821d10a61f6446c93b12932066ca974177a482001e0ee819d00021e5c33880071e4a05dc56b8ac712ba258456c8ad5159a1a0c572822f159e0bd4555851b0f6215841f28adb0af6231c44a92b3083e108456884b1292231745698ac90e5634aa17ac95d12c22b9417a932115b50bd6566822f0f6225744b08ae50f3614d48aa85770702232c3798ac9115e0ccc1cc8d99290605a456884a5277105de792800703ba067400087970f1e05dc5f089e913da2f74aa38ae505ea2cb41b6855d0dde33a21b6c23113d227b45728bbd0f362f949cf81650de62ebc1e08ef1281e4f1c1cc833304260dd41af825b056a46b4065811a85eb2e443418bc701d627a44f68ae507ca0bd49908be485eb2f745de87b9045215844f489ed15ca1e6c29a857722aa234ca07839906661bcc0b49483101a12d40d08bd682ef0774000817706da2f6c4ed89dd05e90db60bb87970f1e0db41ed86f91b39146e2ae823101aa19ac28d8489294e13a40f648db882a104462e89d486db05dc792800703ba00041b6940f11b627141ef82290ac207740ce8b8f16562e7c0b786f92b120ef41e8887327ce2eb443382eb033e1f6246dcbbb067b272c19e436d83ba00043cd95ab06da236c4e2c6f90a35237e8e3825f008a047a46dc38d0f360674ad581dd0f2e27946218b2b278e1be4ac483bd2a1a14b42988bd5268a46b404680d3023d0db65dd833d939e0bd69908ae482ef3c940ee819d000219c43cd817717b62ee44ed89dd17be19fc34187b3071a089c5728bc30ace0bd49cf8bab07820fd443393e90e0a1c0c5ce8bcb03020e6217ac5671772089c1c687b317be2e343cb867116520f141fa886b10de219c42a883b05ea2e740b787052932510c9f48325033206845d58bd307760b7c05b84b50a550bd607587970ce21e6c199839906ea05a4105826128860bd40cf82c907762eaa0bbcf25000e07740008797045205dc1c6946d17762efca6d823102ca56b4a3441779e4a001c19e8177046253d40ce823102ca0db400081dd11b61ec42b08671138a541c4e188df138d27163d88561137e271446fc705078239f21b6c1af06d9236e3d8822917762efc4989513242905de19e8f2503ba067400092310d0605dc5d18bbf165e2e4c5e483e302de03ac5d841778f62158433889cd07be455458e8987130605bc3828ae502ee0c9419b949911be2c7a0bbc983130e2b9437986711b32520c59284b502ee)) (q (ReplayFast.packedGroup 6 0xa646bd4d919b220a941458d969b2336446dd4ef59dea0abc14b82a31df53bd67bc8ef505363c827bcc2a7051a3de2942c601050136461478d90a4f336b41528d78a35b23bc86fc6bf0dd52bae7fe8aeb1b5143766c78d7905163682853cdab1eda0a347875005837632425f8caf90cd605ec5f88c138bee477a5f8c47b000e3fca5becc13061a2fc25b1cb7d06222d8a789d005286e3c4a7f9cda9203211147fe4fa3a42a39f4091856f2239364e7ba8fa31b26360a7d1c29705463bda7bacf731e3a0a346da4d938516364a7b4d0531b6a11148364f259eea41cc14d8db682f705ec57c4e5780ba016c7b44e2d8142507a604d3ff04a12cf601d8d6a966b171c79d4af98f2e1e3c37c94cc95d711048044ae99fb63f742208da0956b3ff4804843f20312736ae589cc9487091c12d802a944f503ca9a8ad894470f441dc4a1fa9fe144a4b6c96d16692736a308b3c938b5744595496d871a2ab2441c6130d51202e9d28c09071a2ba22ddc5bb144d1e7e0d0853127f105ee3358fa302f51a8e1e8956082f705ec347868d0d46534c95e879b000e1e7c209840f10162dfc240958d0d21202e338864f0f1e542495e866b02f6001c3cf880b081e105406a847d2b961be4ac484f306a2435400386710eea0ef4441480b95f2288c309880a9107220c48cd2850d4f21b447a86a69107395c521479f8d46001c0bd868f0d1a534c9a4866d257a1e6c8fb86f10f3e2dfc86e851320291e7e04680f126921e843cb879f0f36033408c912d1232050c36e46a382f603c49a4866d0cd6047c23d80cd1f461a8a405c96d1446435c50f46a38d461af62088dc48d471a3c8fb880b07a24aec9658dc482f705ec335823107b603542af81f1251206b40d5811d0d7a544c8964691a04a402c21f900082f719ac4e28883048e001c31e86910bfe1e3c12d817b2a12193c3cd811f16fe54c480a811f00ee2dfc35e92bd0ce21e6c28986f92b12143c1e895c92792048410d8ab515f21a8c4e68aea938b220c123817b0cda19ac95e878f2a1218f43cd868b29ea047c5bf85b9214e5234a9886f1000e2714335864f0ce238b47f2927d243a2be47f995cf166a0d4481181cb1d4d27163788513138a5622441c66b1f4605ec5bf863d0cd653d4336879b160e49e2377ce2d204a3c3c7d085c30de905ee336866b257a1e843cf879b26ea11ec23a847d019a53d486f82471e4a022c08c82b5022e44b444181390286001c37787cf28ea05ec8059001201e3db48118ea71f423f5c80f8061014e00f469046ef8f2e1e6c3774f258cd618f479286911f4646b2931c0071fc146b63cd863d0cd653d43369215160e11d4079849d24c60b1286fc66b1f46437c045866b29ea034c066879b192646b493c417b82f613ca86fc66b01a6033423a863d21be1a44079849d057a0924a3452f18f6e0fe22ddd58b071a16ea1b5c70506d5395e51e89791cae282a03fc07f03291a9e3db86a6a58b4bcc8d7527d9fca409438c9028a14f0f449bf90a7049a1f3a853c3d1066e4dfa57ccaf9183230541148af78f6a4b124e6c7b1258a2732351caf517fa0e1c6098bfd0f5e184c3514aeb9b962bda351c0c5214e1a8a4b2c38d0702259255ad5cb156a572c3cd95cd17ba21bc3dc92f0956b19c43d98ab515d621bc97895d2956f08bc3dc857b236249f255ac7b307f20fdc1c68ab71569574e3388bdd0f660fe443688f50d4e2f6aa4cd499165157461df8baca9330efc5d55263a932498c99355cf8f3614b4ae6886f119e3aa45ee46fb819a1bea583d5ab160d2c06ad58181063e0e645804aeb871a0e04575537f9ae64dfc906526384921804844869100e6498aae6d5cb2b9a573c6ce921d24fa4a1461355cfa81e2b62ae6c3f90f6e2f8255bc3bf15952ad655a8dcb156d2bae5748dcb15d5572ea30822704422ad2ae4c4b30a2533a60a484f082f7144c0bd8ce8901320243ac4b35966a0dfc55c4c11a30e218496f487390e221ca604d3a51811289e513897c966f30441e083c5166d30465a583bf18212a6654d84211531571e3d88f5d2665571652e8a94a7731e843cf864505c64ee40588218ab8738dc0838db4ab83018413655bf82ca07caadec1652b3945d63d39174aa7b020c309870302e254f2545c5650e0623ea52fc54d0909297652e8a5f07862a2aa08c53d282156ee2a78776982f1ecc60b55b99f860b9c7c64a5d87820f1452e55b7844e087452f55b5a0d256ce8848719220956c6379835aa70308bc2bd5279858e0afc03390889caf1ec493c8e56a0b74e042bb4d0d8f621c0c6864dbf9b7e110482d55afa17a43642208de4aa431c14a9055a9a23a143aad1c8d90e8e1c6a695c32f1a560eda9efc33706b12a4e1e28a898e0a0e0461d4a85a3364f7a007c061001d295e0208090949f295c527838d070e2a1252bca9314ae0dfc54455a1845a55baa90c7b32a412b8e101858494ab0b9c8e64a4d8d5a3e8a3bcca550ef229441888a4c94ab2bdc52a830f15c556668dc9595840a0de29a9cddd26a641a2ac9c3330db9351e3608d46955b2ac41c08aacab1716ec1c08966982f1e9c60b4a27944e0dfc50755858826103c241531b8a6a4c6aab5c6f106660d6a441c7a10f3e05044415547836e562aaa1c239250554ee3db83f4aa630ad41bc53b9816a4ee2a97d5310891547e01f803b1d99) (q (ReplayFast.packedGroup 6 0x304a3d0d66d0f421e4cb3586b519a233bc64283eb062232de5cf837f15ad321600483e907d60fb41f38b85172e32dc1b382dd05b6339c2d68c84acdb3344a068cb72cd70fac1f683e7170a2e04677837f158d55463d08217229d32de00482e7196d289e1f78a2694a7089c1158a529bf319f4aa84b7d96fa37e40e68e26a397013c8e55669848602843e44ef584823bd2aa7c2b9184545f617385888b2317348be90de8b171afc2564589814216442c585892a9e0b422c8c2550b2e204c2c8914d05a1165e2cb8254accf1f0c358566597e203f49b256638a6a088c92148b9840a46e2456c8b91159598657286b6a4cb088c932565f8692460ab2ec5fb086906d60dc81b4ac670104b19565b86a60d341db5339a6721d5ab2cc23707f92fee2a68af384721602573caf3071a0e045734af395e60e1c5fd533f88b64cfab2bc1bb0e820edab2ac5fb2861594e4729188885f1a2c21784a0ac77104c2ec963a836b06d401556518d0650628b0c38722c158163de9604a65b126c24e879b0426143a958c49b093a1e5c9964d9f8bf6143a63cc1bb25612b8e2a28c788d7317d435c8fb68a831ef42a08ae31b3d1ce639c873d0b71593e341914eac9b17343a890deac97577cb0656498b9652a2b23c0f309415916a0c86210bf6128224bc79b092e143ab21c5f90e1616e2b20d14f01e60242b1fc04b01b158f631f86410a4558ee32085b8914f229c48244598ace158c053863b08b158e635f9637113e23f461b562788a2589cb1a44538ace158c22941e783ce4cc2b1bc5630aca1afc253542d8ac6159435f9635285a129ab1ac5630ac258d2b19c0af005510662b185650d7e58cc20c56358e9a14dab19d24b094d58c605480af229d11462b385630c621142b17c2a52955114e0518452ac5b072c29c562b8ac6159409784a8ac53114cb13c87f1179589609f802aac470814284432b8d920caa989c7bf07fd115e3188456a4e314d41e29270a333090c8cc4129825604a40969312a6cb01cc9b2562187b61deab0fc78f094158760009134a247448c14253658c0e10e2147c723051d1436387850c875b0eb49b246cd8d9a0c02b0dc5a50b3a189a9f8c5cd27e15866180915101f20a0ab0bc01f01ea0a0c8ac46d38dae1b4c3d156158e161e8c36b850e8d9b03d417046cb8d9a1b2c3d1561382ba058c9165611878a1e7ab07c7b9045e0fe4435890d2a7f1c0ca9f560d8ba21882b05c3f903fe582643587fd26cd4a061159280ac0f1c0c390533784724cdab02c54f0afd580e10984a0a2d331cc8b48454a5034a04089560186364bc2affc68324b71f0435b44ff82e213fa8dad25b23694d9e1129366abfb021c1ce55fb8f6a4f02afcc7870d5146be1c691aeabef07b405d8268abeb01c421d48c58b9623143608cf681af058c06b81f2abe7190423455f18c061e8aaf7d49f0c4157b6af38628a0c317f415e4dbf9b7e4182af5d327060a1a3c98c529fa7ca00ac916806706090fde11583f691071ebc4414b7396e63b82085c22b253e042aaf4c413081e16bc2d0866f08fd579e15e95e58bfa1882af1c67711b10bd62d582f4abc3169c88e525589ea495427655df8b36169433740938126018c03484a0abbb10ec036914eabb7186449555b78c7e19baab8c7970f161ac2aa0c5590ef553b63d992c5845e4b12a67c7970f161ad2912c14d24491f6e30e861f237d056e2e7812f22d5022608387db011105560ad800502a94fbe2fd8624a06b4e4410391588b7b18c42de4ea1825e04b481a4b0f87822c3a5bec1cb039e3a825b9cec9087e3b425b4cb1116e60f0c5b44b45983e30a42998b4496c72df45b1530f8b9a4c3a637c03518dd3dee3228f7a966b193c59a4c178f62305a511c73714454f8e11295b6a70f1ebca764d9f8e6a367a984c7bf270d0e66386839883ef1c340fb4fb7870e3eda959c67d256530ce38593e298271724a5647078e761c1a18fc713063d2fc630395408a971cf42a5448d8ace123204ec09d27dd203e2b3880e95f30914619492782de4c22348c0692ae105ee0bd8af88c031804a67417b97e2249c0bd938f1826001c3cd8fe5124657640338095008e1a42aecd11f06f201045bf46918c02533c3484927a57a05ec9318bf1271e249aaebc3590ede0d7a493c63d0f36562c49189270a260c7c8c183330c0219b42dc4c138d5a304aaeac06900ca574e287851285173e1c1458f36aba31ec42bb418f8452063aae7c01900420252ae6c0250129572e02294688bef17dc2ea8624a89f3e3ca2743af816a0ebc0a281bcab17006c0118094ab1301a49cc5535a86e430a812c06928e90a3e7879025051e3db2a89cc0109014a160339284a9ff082c29354f58a6e22fc43b54cd8396056400680c0a93300f401f8e8aa8d3177412f544f9e1640641478f6aa42743f486784431bb509fe300827e855b3f9483982ad1b6d2df65be8309062e2fd28ccc63b2426211a5b6d19920e52d8e5b18b6c8d4f1a9c978541f86f20d0a9ffc32f1ae536f63da8dbd0aed3dee3008f7a9b4336847f4829b1ecd4e965a98abd071a2d7a979cb4f16b62af49d98b5ea59752645dc5289810e06528f3cb53208e2d6a652c22719493de6053944e938b27145dd4efb9c1a3a0c0e58f1097e32fc408f4ef580c2479a3edc7db04a1364623c87729aef3bd46c88d8b1aee) (ReplayFast.packedGroup 6 0x5c36b81801d004a0254b85c28719f3173c67c5709853a4002b80c40f2e02420a2c4c0370b115c1e01885c9189a0952b82c7ab14015c0e2078411273d5c06b3c967f87e2273a141c2b705053be6197837506e61e54b3f41779df20a240bb56ff882610543c587bf0a4628eaae0c5f32b815bee62e8a32add3110472a56dd9422317451a568395c600a4207855f01aa59aa892c66b081e104c89252918df21dea915c41108265b5246dc8db0806273a90cc6852d05485e4ca96e9133544962ac847ea0b705ec93f48db939e236c4e94d7f879644924e9d66f130d270e11280812431268eb37898a928b59bc4e748db939e5b74b7d8945043e5b642d985a10b5e16a44e989f10ace038c46d88f71386490427e918711a6268cb4089609347104c20a81a1033e275c63c89c691b725144f8852d0b6616842d785a920b6236cb7f89a32db2274c071821f230e23343f6929091b725144d1922b2db2274c0718567043e16cc2d085af0b52041c92084fd0f56461c46588d30ffa485ca938d7f053a150c4eb81a12d02270ca6b88da9aff10446bf8421290a31c282dc9a32db2274c07189f1043e16cc2d085af0b52490427e87ab20b602044b056ffa48213f2b7ec3c923b55bee98489ceadf3104420a816f02e22824b7bcc5d145d5bd610391b8ade70f24b3c56f191ba1c143818949929231744a656ef804a103c00e84112ddb02446e256dd939e59bcb6e56e9add22902b75c98b18ba2642b74c53114755b9e33a8af6adcb4c2433756e38f7e0f34a7e920c932b26542998535146d26564ca852f13255b86197835aadbf4a64b6ec029081e007420980d909015b6e37c84eaa7c30f0c9f04de78a2e379a571c413082a2b8ab6cc68f0822104c07e84a2adaf082c10281ee867b103c19e56d58d06126a919c1b1269d1df607e877ca24b449491941ab835605740f756d38e060e349dd91cf0e39561e11983d503dd2166114917510b23eda89ed3a52d711aae1e0872d0d5532a6ac38362885f10bc654913d26ca44cca029346ada32f74b3ecbe522aa2cb2b32d66522a159d6590831514b5576e2ca865899534c9c9a68ca8a8eb4d34a3a8304aa6b54d47ad55d98ece1d7c3d1541188e2453a92ac5d92d7944f62178069269a51d418280f1012d10be2178096a2631ad435b85fb24411f4ea0883788f8b0cbc1bd442fabb22fc43e996c50d6644f45f887d32d8a001c3e2857100d2025402380432b16573c60595d9082203ccb4e92830c822dfc35b82310f4a1eec21795db2cfa5b4a217c571085e144c898847124a944f65f887d32da21f1403480950086302caec8ca92d8a15c400394a70d6e1eec18f89232d72156c89e47d3800e01a460595d907ce08dcb6a87d30c0659d2b6ac7c52da2001caec8077083e599c5ae8b5f157a08a4b6756d3a8b216e2a08c6030e2650c23e9c2370fa65b4ca08859b2ce95b4e11b85a52ceb4a0ca695411a8224b5c33754118f7e59d498147c580d2025402295d917e23e3c0348c0b0f8a550c5ad47c596b601a421c85a50c06169c2cd8ca9000e562caec8bf10fa61044b6996c507ce1f143d191db271e0f24a088742ada71f04b304897912e4acab68c069012a0114aec8bf11f1d5b3e3da86132a5d5b3630c952eabb32fc403486290bf653a4b658627226a1e943c687c10f761f0c60580f3024208c4aec95da90c321849bd55dbaae6248cb5c96cd177a2b345c295db172d5b361848b1b22aa2e32a9dc5350446491a62bcc572a755b2e3419024934b26bc4d28311134d5b2631e863f0f455b16b628c42ad8f05bc1c393a0ad635ac420056c59ec25b0e00396a0ad7b47dc2dc864322a15aa6b5e96a908e213b2b60c78b0db95afe11c858108fa0482b5ec47109e95aee31e864324fd5ae65ad8b53161a45545b056b7840e1e3c8a85567aace42e2b5ac45d229d54065de950117c131ae3df8c6aad670b9c319945700160b42992d1ef00724c92000c00129e55a9632196a4ad63081c18256af856a097ab56c6c106595aae3dd86b6ad531b3cb1d56a78f1a1e6c35b56a59a4e0b740588304ad4738640e58e8ead4303c4182569f8122011415f569d81e6593ab4dc66b0d6954de321940aa737394c4658885273546d630b87b523695176116945c8d63001c358535daa6e02140418abc90831c4c9ae48319062210419056998b4e167c3105697850648140359150ad2b010c03382b901295a4e13783048d4f0dfc18886a6ad23067c1e181d6897b14cc25e568f8d0610c4250568d920e2074129568b87ce289a97dc56d25f55a262d3859f0c4d5a1e07880c8976312bc5d856858daa0d0ab41c0f1280e58963e093db08fa1ad2a01c6bf025e500a1d3c3a706852c262498b08822b010cb12410f821e07e408a55f98f5e21ac436890d11ea57e4390568187c605bc406567f84160eda629c7ad034214cc629567d8e1a0ccc1bd451f8aee4c4428f567b852e0a6c39056798f860ffa972c73b25c9477639b91dcacef577c8ef56758ec21e8ab39c3c907f959c613f92050d6d59be1ea91fa8fc30c4c33b87b50fc257eaaedc2632bb50cae09b832aacdb1e6c9428378acd71204af98488a82716ac2d18620944f289ca09557b871655ea60ccb0907123062677c5a50b3a1882673d35717e20c7a668c33106e5186e3d981710c36581a642c5c9189a)))) (q (q (ReplayFast.packedGroup 6 0x5643fb8826867b103c2088415140e17d4221844521550b8e01785bf1a210a2e2b8851283a7104420a817102de5b720e1c40f08261b7c0e1897f148e1ec40e9855b0516120406a93c112a50a2e465890d05c60e344a241d38386291c4bf86df13360a2c3d882290ac2104420a81d311b6273c4fe83e5067a244417183871422317451a81712aba231c2468bcb01b603840758953145644aca84448d87ca28ecb7f934f2a1206644a980e10fb10cf63d882290822104c20a88cf12e628ec9a785232562066410587951456510c287817114690b8e3d88411082a0b8a0e9c7b10452104420a838d03a60b8e38e93330e0a5b720e9c9111226233c438897307ea2e241df8a1c83871b7c171828b0386236c0e98987082610541e291550a6a12341c687250e56148c4ba41d3882610544cc83c50a6a1234392872b0a4628e20e1c1d305c60a2c3d586df0ae2104c20a86c90a46485c0e189cf28c23aa446588c911a624344818871067a266451c83c510910cf619e89550e960e3438e433d878a19cc424838d12e9070e20a84130a461eac36f8561067a0ef43aa878d0f86070c4be897512aa258c4bc872b12e60f0c1f28677118e2364381870512d2259a0e1c7c3077a105420985230f5615842d985a10b5e16a41148577118e1d6c1e181c32a4a08a42bb88cb121a1f0c3c6882f26661c7c38e870512d226263098a0a92d3104420a8c5d1a562852417c78d070e060c41789f51a5627ca417c78d07ca44dc06d80eb2256284c6958a028eb726644c48993132e1d2c1f2872b2bc51d564c386df067a0ef401485af0786100416f89c704060ee2364c5710d924d3c90b89610dbe1c9424683bd0f161eac2b082290aee232c46388c9121a240c3aa864f0eb60f141ff89ce8eb71e5c392899913120f943a5871d11b21c6c1c686770c16273cb3389968e97104420a87030e0a5baa364c7970e4a1e543d585610822104c20a81990416083428784a30d9214d44aa8999131226444c7822907ca05c4381844e8d9310443ca84150416143c101878b0e4a1b7c24685f1139e3aa41e288cb12aa26644c8890d071a4cca2f8c3bd0801113e33e8c3e867b103c2098415091a1c94396872b0e4e148c50b8a39132625d41e4875b029e4214846909b1a1212b2171c6df0ab617c491987ab0b6616842d785a92a4e275c114872b0aee232448187550c9e0cf20e9c28b03a648cc0b2844f0be23b0c1a982e28be348cc29789d6889f17c491985b30b4200a42d785a908261054a9389ed13ae14bc7738ed91d5a3ad4364844f071a3a6c46d82de8be348cc1a682e3881e275c29790bf1d9d0a2e26c828a83a71b7c2b88415051613840e983bd06920b8c90b8ee71d5a04dc246872b19123252246d663248608a44aa42e38f5610442098415269e148c10587950e4a143c1bb96631322262c4aa899902e21c0c1c382292961074e3d585710822104c20a81d31d763ae463a8ebf1d8614d44ca8955269e148c1148199041608343ca87250f2e143c2518991091a263a0e9c7ab0dbe15c42b0840f0822104c20a90b1242e3b9c7678ed91daa074c1ca85f112aa264c114872b0aee231c464890305c61d522f8c4111daa104c76c840f1d9e105477387ab0dbe158411185771196231c464890d12060b8c3aa87850e5628e421f871a85c7320c3a586310b8e50dc746834d1d5a09146ad85ef0be223620e9c40f0ae2485c76787ab0dbe00a42d790c312d2263450b822903420f144b988db11920b8c8e089031d36074c4179082a18715c490b840f1d9e00a42d783c111b60b8c74d83971d5a0d3485fd4371d1942c6209841518f24d3c29182030f1642fc1e090b0a17f26341e290b18802273a856c6c9089d420e3aa872d0e56285a81bc3df07ca236c4fb4fb388424aca7c3c6750cee3d0651496d913ed3cde2a8898e9b7b19d46de4ecd91364a4a424c72b0f5a1d5a108c2110f4505ce2e781729067172c360832b10a2241c37444ed86ce0cac42490cb2b81113e09b8397065a20cc8f6442981765612213d1ad11d10a2e214828b2e060aec2134429ae060074ae6428b85165c0c012801d08220254143842919f23d02214d703003a009404a842705720a1c14580290b5e40547c58f4b00c217cc2e7803f0b2e0b9417382df1f81109e208840f2ab10a2e207828b218e113c79b84ed09ce103c11f9703004a0074a8f8ecd084e204c9ee82870129109e20a840f217e04dc36484132162104485680290b5e1014092889f065a12ac1ca84290f92029c1708fb28517105420790bf089e3cdc20990b1082242b4b8184050b9a109c76690551f0e094c152828b2d2a430a7c3c415081e42fc36497031026206409288ef065630dc1b390c32d2a3e1a727c23f1c9d113e2078405082242b420990b1082a42fc79b90372106431c213844f1d99393e01b80a325d5113e20a840f217e1afc2e6834720aa113c3748907103a5c24129444f881e1c648618e4f28f5109e35f85cd047e00ec468812f1026207444f84ab095a109c2148811089e1f22841c349081e420c82a9703004a0074b3f80909c9f5c0480044ed9e96440cb818025081e00742098415012a0a1cb8690b1217e145c27584ed069e0d5481b9083188a1b2409b88a910a22074196825104a60e541cb80370b923ecc7279537218959fe80096592cfd) (q (ReplayFast.packedGroup 6 0xe5c7cf4625936e092412591710b4616ac143824704921894a274725810a021c49c46c98aaa449a361c3c107ed16c62d185b10cdd1af61ba83730f1a22e233cc7950f1a0f24a7e83b68ce7006c0118090882b10549e140c58f6203122f8c70502de1ff442a890d03223edc38e814d276d17a62fe82b9242116ee28093268b670edc1d98649225116beb0391cf09fd16a6342966c8b432df471745739c86424c0e58ebc8a9f0604389958d26ad14660c58daa89fb1edc66e448d8f724b12209c6770825113e2f9812f1de910a63cb8776882b44fc45d441384c20bca0e8c7d910060742208c3d10eed103e33a8dca880b1c141c0871c867b1e543bb42fd82f61ad214dc567089d07563d7861322c1069e0b78387266a4c12014c17b2d41007600e829a804b18641c295a0803b00748928028803b104420a802518ba00740d38029082651ec99696ef0f622b8c0ea955d0ae625d4298968312a907563d8856115c6103c2088413082a232c46387fd1b8a01dc17e897512ce07544bc896f07c6184c33a90fd21ce146446c42fd95c6104c20a96c7140e262487e90e70a2e156488540e787ae1dda04ec2292a31009600e8029081e105428985592db50076014854f003a3124b6f401d8b5e16a404e80290b4216cc3de854f05fa25c4518861301ce009400e92bd0121039e01487bd0a9e0bf4a3d8ae3257a104c4a680e70106375a17ec411082a1444b118582813b13dc01486f9013a00a420784150ab2144c275409d8052153c04e42f18f6225ca100d2372ba10276012840f003a104495e96df013907f60b8944883ab16cc2d085af0b52104420a87030e0a25c462e896683a703c4b4941c38cfa0bf202cc38b22a900a602c8029034f16cc2d085af0b5213f2014c1a700510276a3d96ec8053009400e809100520274a3d840f0d7904ae1e7934a81cf16cc2d085af081e16a4208841512e228cc4a68a31145a020c3098de71be1027604e94d5253224ea04ec09d2532255204ec1012456009400e8091013a3cdcb6f409d8822020c04e84211b9d0276b81851125322642014c059005229044bf821d148e25fc2a6812b2dbe29144a981d3278a273c1c696092c0100a602c802912ee28fc04e894f01ce27dc0ea8a2901d619f40e141d58822104ca7740e7813a253c3d3821d2df224d4202841108261054b6c88db14520f141c681d50ace560c435886f10ce01dc3fe880711122174a24814f02a2080451e8f87038607f407387df05e228dc63c85430a4628649a7879527d2082c2878703145d0bc6299919718e6075a100c8db078a06fc209841524e60b2408f92df0176286463c921724ea28da04ed6f9013a070c7c38a3d245628a433e89f711b60f141c680832b0507561c68f8283871e9c10e96f9206e10442098415038628dc2a1934f0a46066410587950e4a143c5458a2e83871e9c10e96f9206e104420a85630e560684100956311ba282438196f6813b038c0708f40805306fc014801d013a03640d3c54d02574f6caf4409d881e104c2a6848080f71f0435a405992c227c402c81c300f602744e7812b13ad0696192835c83070f0c911412b8a6a1eac1118577119247042078413082a150c279934f0a4605340cc82030f1617c40ea409d8a6a1eac1118577119247042078413082a45541c68a3918f2150c50d922509e501ee29a87ab044615dc46988711192240c46388b7080a1cac0d091970256053c0a8807b139e0f7c1e2915525ce28043ac838d126e069c04e810322d101ee03d83bd0a6a1eac11185771192240c39587590c9e06842148a0080f70fbc46d812b0a6a1cac3d582230aee231c45b81a10a3a0a6c0d283ef11b601ecb2c894680f7053c29a87ab044615dc463885d119624344698561082210541f282f1226e5a040b48171030601ec25588a910a20cac9bd833d23a61e343c5850f12d2281219ec411082a2522178c0eb01b610442099659093a252a14dc5b30b4216bc2d49524834f088c2bb88d30ac2104420a91372d0205c4b7d8a0e825716cc2d085af0b5254943d585350342088c2bb88c92382584446d879f0e56273c1de812b034b088c2bb88d30ac226ec1f280e1226e5a040b88c70825704acb2c967912a104ae3d58577119e158420884152cb2251c1f286772de101660e1840f082a0164095895480b3070c207841500b204ac4cc405980b21ff402dc8cb2ab901664f881c3081e104420a805918ba016c0958571132205c49d080770a265c0a02dc38d13a6273a02cc059070e268c2dd405984521eac207841500b613cc29685771196243402c96c70ab6262a02dc14d02ca06440b7898a80b308a43d58561080a103c20a885500b201ec0d2816f0e0a3edc2fa93b103221c74122812d0b7e0a6c2f6805b029a00bc8bb84f30fe614b440f812511aa15dca2b82f1118e19e49f441a5881e10544c5812b82ca156c279407b8d861b8438e405990aa08a42078411082a01640c8816f1316059476584411da5016611487ab0ac210142078415029a00bc279852d0aee231c4698059025605643f98125034a0cf40d481a705e224cc03d87c885e31c147db96ad0e3906962028413082a31e42a3898d125e262c0d28d052761016645b852d005e104c20a9249067a31e42a3898d0e96262c9f487211f6e5a049d882f10bd204b402c829b04d6) (ReplayFast.packedGroup 6 0x1d345104f638e7214a2213c5c50e9a109c4c44f418c62102c2e286bf232a4632788cfdf11ae3f8a227c409089d085609781cb006a08543f981589e131afc5f34d11806a3442572c0a315c93bce78b8f091e2a3bcc7888f0d0482235a522c121090a03b44d284b708d1235e2e286310816145c35f88d70b3222344528a44889f1afc2e280a3006a18c42274f3787ce1f0c6384ef5a2aa2f72773c4630a493b6609094a70296269276ac1b71da706cc01540938baa12d40238092896b1a0c25a4ecf8a1a3a32765c5810afe08149ec4ec3956a40947f94ebf9f462baa75dd15d08ea5a7275cd55d236246ba454d6c7088617d2428c229010e4e6a042c7b1045a0214b664093ac8e024a362c9fd0efd19e619783c90cf1004e39782232ba2231c45b89090816068428e88c923822174465885507c21ec49fa93f907420e7c36280a302a2053c12293f3226e22a4009885127620caa756d21b0c86120a48fd363123e492274dc5db00393a362ea86269c5f25541834e2d80de01ac10c4df98d7e023a6f8c035039645da6f3c6012cca2fc26ebc737079a1dda6e7d1832879370e341914f093e108a6adc6f3140934d63d885f522be5b1a68ec0b50431342639683c32cc534163cd860319e3236c21c4a2b8b92094a2b4c569145501c62b48070940f15a45034cdd8ad25b22668c5692bb132562b49684991f15a4b0a4c898ad257ba641c569238d1b4e2b486d28d9715a43654c798ad2448a63ac56928c931c62b4949e98a715a464746d58ad21b523c8c5690f21050e2b48142989315a497c4c3f8ad247aa5e5c569228d2e262b4920e936715a44d94b7d8ad246a209cc56902711e8e2b487a2843315a410c4b3ba7523ea493c415f8462057a59cc56900e210e2599c00d000a030a598c56904921d743b28665241e16e258bc38d2c1d2c1e35f844e8fcf1f9c8bc4b01870e570257cc06705724a82577d41d1a392b9691e80372839188e2d3859f0c452b8e3608367298e454c61b4ac5a5ca16e2529c6630d6915b62ec8a528ad315a42b685131a692abeb0d8468842b21fc44f8214891f45e443a8125025a1b04a6385cb22f2123c43c838728bd2a2e1b3832a850717f41414a6381aa3162530c29f2e0d294e321876f0cdd291e01b93f0948b115c006858a9487299c530852f14c529063098617162d28fe3dc9058947b1704a574a3b8ff223b248cc311123128e60b29586946f05c404e4a35844e24cc544816f04c2182c93b893894671eac9614a3195de2abc1e08ab083ef435413781f704b609740bc89a314051d6e1e0950c8cf319e469583770f161d6a517c6630cd216e2516c2270f66197a515c3e70f861b4a4a0d3931245200eb4f80968f3f062ca01408f825e12aa00dc80312820a1c3cf862510062504185801b050e008c1238249011e4372401c99f0046091c4014a29845a0442434c53310d12886a17887f2291287610782092bed286e2e8866e80e301c4a3940e78f7e1be40734a1993e207b250bc0b70c960b7a07dc0fb005521a60d0924910d23e0a50acbf1093e4d9228fc1a10446147a509c5cd054a5a3461b48319062528a508c12f0959168e2d585a30c4d283e2d585fd0bf601d40154a0d96622ccc59c8df91675282e9e6847318f1282629e85110b0608149b547f1844a020c3f88882940f17fcaf8401d803a5af2502c01d24a9280e00e9350822b007408a4a01803a58ca39cc01d0e7127f600e9642836b00740da49f7803a59824fac01d253d27ce00e91c493e3007498347db803a1f6a4f7c01d2c2527b600e92b48df7007437d49d7803a2c1a4e9c01d1601273e00e8a42938f0074aa349bb803a50aa3e7c01d0f9d057e00e815e936f0074a4149a5803a4f223c8c01d0f21268e00e91f6933700745724999803a455a4cbc01d1589265600e91be9327007489c4991803a44ea4c7c01d225900ae00e802a8b7300742dc498da94e02e24c5c171032d26263a6865a930f23bc3fa91e892f7091c124897b1aed246e29f891a92ff04b43608af892fb4de44bdc2872b1525e63cb86b68423083c108494d844625324bbc2232e09249e3d889268d871eb436140258e0a009245cc8b9134925d6079941092e70f1462949718f5e54fa4b7c2292369152639a8548928b174ca0c45b58b6a2512132c4b104c90cfe2da833e92db1ee49c0496981f65a3a1d3c145074d259e2e1962e92cb08bc529417982f233424b1c3d127fd258605683ac92ab007417286252459254e1f1956292a300d4a66494f8446370a4a6c7ab2635252e2da90c8924f0e1cacb4245848a249a4a4c0371c59251e1f7896c928b1c34918493d8f663d8a132c5a704c924ee33a90d692730e34ac1433f8e1a0cfa49bc21d22e924d61c3930492670dfc9f3492f8f66458a489c55f294e07c246dc0f3229d22eeaae83870be2232a417c965105e283245cc62506120c3451047258e4a093412386f906b521262988908905f0dfc1c0897a8e4b25744f78725049a091c4f4838d105e0d641e28165130520be312824904963dc47ec47259396596412387250046200e124801b19e11d6e10284008e4b1d6c392879f810a267a392c72512791d6e8ed89db13de1eac312944d0c4a2504070936e8ce7182c1614625936e18949a489408c4b18944cf82490202091c33982bc8eab081c9c4474b9faa))) (q (ReplayFast.packedGroup 6 0x304c0e5898710350bae0e285d50c4217e42d580232a9e011c41780cd13da289a0e2c5d50c4217e42f385ab0b4a4c8433f8d2f050e5234aa7801129d2011c92081c523f659648bd80d90b2d0716aa782eb07ce1754310874918e20fec011867f291a0044a748047144a29140e28484948b048407694a70b5616942358469148a149a512d3212a9e34bc17596a107ce1754310874918e20fec01185ab0b4a19fc143948d002253a423c846f2252045c066898f024e050c52a84dd21a23e2c7a58fc121c61024030803b014e5272175c3e70baa18843a48c7107f6011c512955505d5289692085d50c4217e42f385ab0b4a4c8433f8d2f050e5234aa7801129d2165a4ffc1b50a4d165e023917b012223ec02b8021220e40547c58f4b1406172401d82df2ad2165a3a4d2410baa18842fc8d2f050e5234aa7801129d2011c3c59509237245ec04881e3075a015c47d90151f163d2c7318fc1007645f233fc67f0cd658343a483e70f7e4c4c4b5c76118e11d2633f866b008e1754aa780230e9220be5848a268cff17547468011029a34bc3a4867f003611dc23d948d0baa393c35686af1d260d7c1b183370daa0f74107820903d919fe00d84770baa011c1f392411d1a1abc3568e4f0ad20244365867f09dd1d263a493932a1208dc1fe960d0ed2577a3a4c47b16fe34bc045948d0046553c008814d0baa011c3a485ab049a18841b9866b105d1d2623d8b7f1a5e022ca4680232a9e00440a685d5008e057c3a4882f06f21c5c2fc870d145d1d26aa794e90022008c23d8477149a5a845bf85d5257a19ac38b8b072c1a14343a4482f9d2e20bc512896b070e27fa74bd4a708da17540af8e9306be3a4c1b183dd074a0cd44d280b900553a4e3798e4f1d1b577c3104e4f8c3a28ba697c023012e3304aa780471d1a17e488f892299834e4c3144c7d88f211ac0e24b798e72148a5bbc01b13260de45848b018f1a1e6c35a4a5596022ddc01d85c92302204c40f8a55203a3e4c86c8fc9053a536a52ac03b0b92460440b88e714aa3f0c6608fbe94ab17245f5874d21ca3e3452a901696ef3d347a18f491dfe3d4c28b8f7096033e4480d911521d23d4452a8fc695cb008452b4987806a1fdc3f294ca838b138c26584d71cc600d488489871e863d4477b8f3f1e92102c0e24987806a2b94097803511a2173448b86bf102620644c38a47103e43445808f8a95cb43fc8678f892202438480985c50c622b9403085f305223214189859696131c5c0328090960f175431085f911f5283601a81cb014650a412848fb808e1314289850f0d222dfc04847498a261d2473181cb22051d264a38a0c8927124ca0d8b088e2f0de42fc86208cbb1e6429442ed800e1ad2011c0232a9e52345ba402385da11bc235948d0022008c78e803b089e206c3fb87e51c6e532c0e5906a80f7001c182807b18b118d62888eca8a2b143c3c687950f361e7435a8c8885db5234176802300223c7401d844f10361f94831851508f641ac71b80a30396031a28ac44f102e239c83785cd0c6219743a6906a889f1734a5542ed8046553c00894e908ee132c23c8f7320c638dc82e906f089e419a0e2c0a30c6217145834109839617245ac4023a0e21374834401180223acc26f90688023004401184e909be4422011c1090a2a004426984e509be008c1438716821318d428a801109a613a427284df16f2008c15c828729d211ec88490d11cc6173401b80a304aa204c40d887f0fca114c63980c70206042487c85cd006e0954409889f103e1afc2c893f10f4e3e2c6979103191a570428b81c50e920bb49a184a68c6b145431a801109a6139426f8023050e438c2368717a20e43e4881874d16ed18de7ec8c008c6b004427494e921b2145400884d309d213945bc802305720a1c31a91150b9243ac2378e6b1f2600dc03085f30b2e0b9417390251f9118d623690ea8a2b008c15d801109be3d2a175cc3f012104d68ce89888263165431684ad0a2a11a2008cedd098a135c5bc802305720aec14394e91da23a4c745840900c217cc0088ed708de11b474b4011898a3b6c26e8ee50d7e173412084d71dbe31f464088d71dc611ec70080371c9e00449f885971e2204d409886350c6e1c5c38a82eb021223ea74bcee30b92121470080370b2e0b9417390251d2d3c4601b84dd09ae13147728edf1db617342c88b5904aa14cc409881b113e1f94599858a98e700dc6394ecf931e2dee25b93cc96f33a9426f901494a73f747b38feb048217cc7f68f111fcd19fe2ea84c50a261a443c6851b13f917de0bd83dc8a3719fc5294289890a46cc2344023a732018c03385f7003e025c0118ea51d2647947458289169a0b9cb0d82df1d2d008e8f2939909ca137c57984d309d2019c7a59109220643e428d8b770e8a008a5bbc5cd0b22437c002803711fa398c44f846f0b16145c8714b759e3a3f841448f728a37146c80a4b15936e1ad22fbd1590bee0c12589d45b2cd21f7a011c02329d24e640328ecf00ce182c03b8417202a434428d8b15162610845ba4b13a9d243449cc8067202a146c3058077082e112c210888716ee2c4c4669186962b2c545bc8b7b08964b448c34023a732008c81bc15f012d4096a2a8fd9a79a13e27d4c0350fc6000a323c64708d13e1e87c903b1f82424485690e298070fc46014f718b8a) (q (ReplayFast.packedGroup 6 0x25f64be815ea7132cb41e28be497ef0efc5fb53818e6a1e8a9bcc48d17b908be1178ad491a35104468536395b60f045654fbd9f7a2f7a9a8cb25078a2f429a7c15d02c600aa9a5c7b30f5a2f929a1cadb078a2aaa117c22f0f722b4456381c3159d30b66169188a60b4c1497d533997e21f4a99ac5130e26287a999cf1f20e60a9c6db4e3b9e3e41cc71d932d806e2bba49ccb5316be24e455e438b87162ef41c48ad887170e2ca7252c593e24b12818c45d2d392e260048b888cbb281c8b84525a0622b320dac1b50a49083e107865c8173082c05c89928b670cbc2d952f98e824be276ccb7f1db12cee59d938c887b10f46e2531b8e260604ad583990b714c56a478ff2a60f117cb4e530583b2153a97dc1d90a251c3e3878608a5f314a4261852aa32b1a0c76141e583ca465297ac47927b54bae2a78512a5a32134b565195868e465295accd925694b1676a83dc8f3f00bc3cf52c3987e302a95ad39713d94ac69588010a567139424252b1a49a024a282c6490f4501c6038850504313d6e7ad82af1b0d02d605a82e105be06cc34289f4957728c455d502984ee199a36cc6d906b5199e3308667132a458a800cea7200240a42478fd6a53f13dc80090071fa61404427c84f1ffd4a0e1bb92370f1a1e6c89a4f019e023c344278f16a4f340747ea884f20252cd608c8b34a4ef136c26f847e85fb1eec17e52759906468a92ac47b273d492e320914ea487566c109914ea46f44ac1bb52339ece4d7a8f1c6ad23c53cb679683dca463285c240522d8a260db41b951e38daa478a2b4c3e70ad21b2c279513f8daa44fa8f1c6cb06bd41f605a907c9e6f189c4fe85fb1e6e478c3ee850e924314fc490522b89061224912c53f09f12b063d88ac12781488e389932aa2931b2c8a4464d8c9a16e28efd22305793d9605a82e092d759dc4b591de98531ec43d38c28966b045c09c898e8e7f172c2e78b351ec90eee1dd873b0e7d488e2fe8c78a42f1744b0695df0ed21d8464450c98316056a5a4c32f07b92d065a485350a5e2d02822c713137514362fd850c96fb0fa43d18b7d21913abe092889f208a1afc42784ab025e3aba822cee929a241126a3c1610055213e6a3884f27e5483e39d83baa3ef57240a551eba0a61c6485e42f584624a0c3c6878b0f822dfc2898121292203b4af9815f05ea473a8f4ceb320ce38dc831821520d5474e759906720e2414c8bc924b1bf1473e50f958d0901471e66e866e93e7032c4f951c5819a26428dfd42309e546d61a283bb036e06cc4e751b18bb2347a8d6c66d0cca44aa8d4c1b3043205041dd519da5ae514a8cbd183264d46561dd83dca2fb117c8a7468788f61a1c6e249798f1625e28bac78d137545c6038843aa2d30aa41488d948ed750f46e247638ec61daa8b1d12b0f450ea63ca83a906ed0006aef80012c313d9e00f8f66a2bf4c549dd51578c7e432639d85b89ecf00547b34c15a5f61c3c2dc4bfd97fa432460a5153845229428a4c6d309e51cfe39f85b8890f3004243476b8ed61e8a8a3d37709f144fe369814aa277281c21c51399b6a41b4221905ca25f0f44896d537023d44ae388870d0b71449e39c81b50a51063e0c7955aa24b3954726843f1ccd448e788811ea1d35a9418050dd8c8616e286bc3ab016a349a867c7610ed21e8a865d4051a4d43261c38af48d131a244d1870705c1431e0bd94f2842f082410b8122a18b30cc2894fa38246085c7d150c3863e144a85fc4d70909421e4c789a501713f168409095087e421a67bccf702b13eee7dd8fc48d0f0974a1e932726ca01cc8c1871313a61a1cb188331139d3c4623d847511b63c42858d5c92ba542b6600908ca15744bc71b508da29e3c42842c3fd07fe081c97a50838eee1e547ecc60913293f261dc873f15893e7e7cf8e429f8f02ac06c4f9f820e37027c4c5dd1a3d1ac63dd86b086e3098400486d506e233742dc4f7185ae2b16392825d15893d9e01089f483df083410381ee9e234d946e24ecb840e06aa037c0ad00de4cc2505c0ad0c9630045058468979701a49b29474928b1e5c4a2877680df02b45e581e100de1e4274bd0871b8211048404e938eca1b2a282c505086d3a3602392ee9a5f08dc0904b7b8d5a2dea63ed17b255131268bd936c96f71c9430e85d10d5e31242dc4b779c321c6470e4b07866a00aa52ac13d0055291646f85d728b127a6003820d040604843418e7d0d660044342948d2b4a1a4c4f44a258e9a1d4c7fd49e99f3e3ff480d86330b8e1964475887b15ba3c2a478c1a10e564ce2417c06311e119fe8858597a21a1a7480b43fb841a084c0a541c5932a1dca011c007060a3162008c67f0046553c2ea8047038a00441fd8597144e1d26b3c939122f6078a2cbd17b16ed0fee0088479038a34bc011954f019a4e4c9ed8a2707f605e44c743fb8e4a272c4ae89db13d20ef4a874289a2f60362008c5d52a9e008c33f81c507f6006c2cb87c30022266c35a4011838a008c2cb939104060044aa7867f07f645eca4694e90b5a31f41444597aa9e008c33f81c507f61754023917b16ee289a1fdd39316fe289c175cb0106f10716011954f0baa071417583fb16fe1c5c51343fb85d607142ea86210b564c8433f8d2f050e5234011954f002253a40238c7d090a0fec62c8a03060230045bd84f887f7406c78590171c56) (ReplayFast.packedGroup 6 0x9fc9c982f5144e0fcc17e8309019a035406989cd067608bc5de8b8517662ed460b81c2845f4d2c117433b86760c7c389818123064d5c62e854f049217f450f94f92b921b6c0158a2f04ea2abc23f422f8a2608bc80a433ba6ca17ec18f84348613047c5bf8af906f20dcc3c6879b0bf22c04126913506f50bf68ea9307206217ec1849215023e034c75d878d2b560de45f8861f0b6a16e217ac27f2726016419f84bf2d72273442082fd17722ef45df8b8517662c8460b80eb0cfa14d483482f5292641ac20f92ea85fb4e4c13f833f097e0164b5c843120d20cec17e831f0e26060415b8a1f0aef3c74a1b905285fb4e4c13f833f097e2734420843100b25ae419d905d20d2065c17e8441242a047c829847b1602287a19dd0691fc213dc305869326ca481ca748501063e3dcc00f811f1cfa0af4833833b05ce3e9450b937505b644a4324927720de596c8e9907108f2109c83544bfa726035408f807715f241a4289815f063e15da19fd3932d3a4a34936844d108210c419f8bb9177a2efc5908bb7126e1cac98888488863144c834433f84fe01649c9928d2d72187c8ea85fb20624c1c21884bf063e0c24124811f0b72034c19f44bfa3aa10c413f805927264a34b5c861f108217ec81893072d3a0bf490a811f1cfa066c06984750b7227f401594cf097e0ce428586dd09c2052a17ed6d10c1601dca4682fd0b5214921f9cad517ba0e345dc430995f20c7cb2a42fd945a34d45dc42f597722e5c33d8bbc84ff0bd412486b304fe250413b8a2f05fa48541cc42fd8d660bd4124827f128209dc5178275011a0cfc0668b7f073109fe35982f504fe0bf41638687023d0bf617a827f287a4e4c51396a70d66022c844925b20d20c24845427f8d664fac13f912285eb0bd4359422f845e0fcc1c68b9117ba2f1c0e18bce85eb5a9c4a082c519260bf403b9393129a1f0417a85a315990bd64a687c12726289c03b90690d02089c0cb80d505e91a06649939315aa057c34040138a62004a4a6d393144e498c35b4941a72601644cf8b53157a2d7c1c68941000e496c0af96b892834e4c02c8b53071a3f82487c333133523ee3dd82610012092481448df982a1e8a436d67d1779199e1f587bb0cce1ad2420c68115a920b65f283c1175d20ae9b18acc8f8b0f0c4a64681959a2b6c8aa8aaa832f065c0b78b9d0c032e5c2d4d4a51745065e0ca87fd10d6065c2d1cb97177a4ecc5dc4197a696065c15983f48aef26fc4ae89db147e272a292cbb917ba2e741598a3486f70fac3578663145e44ac36a837a851b3dfc794828d1b810cee5c68b912a422e02159cfbd17710a3e1248795225626ca13cce2d050105de9cd8fe480b3098c02c83eb02ee1a040038279051e08e408f92f51d7d0a3e13c921502ee001c02c8287262a15dc147860115d50a3e02c8279242a05dc3cd837884f309e49ea93db00b205dcb65878f260909e60bb8685050e0164942868107d609e408c92c3051e1ab44f4427982ee0a1c02c8b7f0b5105de02c82870a4a0acc522811f242a033406996252c36168c0bb8b010f8a49cc9148279281600ac19d83768f8b016429282b3050e291490a811f2c4a05dc2bb961b019a1f145f891d5273e4baca7c94808f8b149414382b3023e589402c8a45242a0bac0bbc2870b46586cb4483eb0ba21abc9108b65225644c463881770f8a53e43a14577850e47942ea924d16ca4cd40bb40d181960344015417782ee429a159c52510822be490c806704c20a1c95880770c160164b4388df121e1ad41c589cd0f4a302c244852d20d24bac21782b3105a20ac467886d0aee0fe45dc48df8a4a21042fe82872441210602c82872b16237c580884100824ad2420c8df1602210402c48df8a4a0164143958b2c361744895939711be01044f648df80b20a1cac5961b225621065bf83788a4b1494359811f08f6371414385251082047c3598475142921062928287148a35da292c2872d4e1494420804118163364034860890830a1c02c925b2d4e14949cb85a516fe4e6466c8607008e4754aac91cf29f211a237dcff71c4e3c147cd80a12659149614386b312f2496c02c93970a4a0a3c9518cd924e65aec02082e1294e569a147c28712f61accae58059051e144c4208333145d1496143939712f65a9c3598059256a01045bf8379254649ccb5d82e1074a4a0a1bed34315990bf61bc86fb16fd0166143894105fa149402c92190f82587490288df16e9016602c939306f9234678594371ff9149614389411fc10bf602c82fd000e496c96b837d850e2b345cb8bbd1772149430c8d3485fb0a1c4a0805927260bf2184c47b11f50bf65de86191fd1016602c82638cd60bf202cc28707de25f402c92190f8259c49cc860b04c60c24ab98b9116362e041108a9284c70df47f04059850e25f41be826311a20164914913320d24754289938d2c3617f45b292212c2e55e42ea8b012b1a143c23f87dd08d14e362898287245244cc8ea92730d665a9c522938d272e336469380d3008e2ec45bf958d2cd5016618483ef050e0162468c28706fa3f9428984f7148a3c0ca1b8fdb098a137c26e8fe31d3e3fb435f812f11a14e6e6db829f1e3d0166ab98b9100b22c6a131c97d1f7a098a9ccc2870d66513c2ee88de86fb0e241be8ac884c72b545ee8b9d1266098413192291719)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c02c8093181626bc80a4bfd812e024c605806900b226bc5e7c62915692dd602c96c318852d8e39c8526870733f41c18ba09693554c56b45258282149218ec84306392cc63d78d9a96331dbc9894b178f7e4e02589c0f31a5d2c46003927f18851d5624e875509352bbe155829d1e9d26be0038f6718851626173858885430a8478e4957827a33a23f3c49d09364ddc1038213277117961f591628863424c73281c91dbd09461979004838331444d78250812b39cc0e48eea8127024c2f29241038256240238095012e0194a84878d143d07062f2966f24820f9c04981c100ee025c66095092cb2100c11b878d079210c402287e712ae4fac7c792f292af10bc4ab47e78bca025ca84878d07ce08dc049966f248259641e48431008a0704201939705b6010c66081010fce1364244494d8c9a1af43c6834507fd1df69288c010ef917961c585e4917316942ce894c8bcb179404981c1012e2c4431495cf117210bca538b7f1a4655f4577804709ba02544d28c75280e287c26b84c50f2a1e6c57685271ece2d8c557906a95df18a48454ac385ca285a2f2d5cf2b16025c0498b7f0bca562402389a5280e4cd414045e5812e2dfc5888629012607047f08923073212242418ab500d24ce43e9809504f6379c022921b09b21792049d01515de011cac4809303822c4404b958b2b9e26ac6a99069158655ec60c4b07962218a2577caef202a2cc4660809695df2c44577862916612bbe1c58fe0936700e458949b186c62d241af49af806e00ec6fe49ad9dba398c0e490909357269469749a78e9e467a4b5c79b0f2e1b743e747238e46354c5ae4957a5d61222490c92109111f9e78987e71c523e740508bfc8fcf50dc7068f171dfa3a0c01c87e728b522e64f688b8851f167c33741c19622070404b938f2cee572c20195df254654243c6924100ee2dfc1bc828e92732c345ad8b610f8a2d4237dc4d90de61bbeb1d84808d931f3c250433f93460c12147d44f25e50706ae581c08503248c7f041c1812e040458881c1051e501c95e806301da03c4b3b95df067e4aa41408c4312463e64a278e2512923c0a19fc1012cee577ca03806301da03c436492a90502310c37d8ef9289e0cfa147c1c1012e040458886ef124624e414796c518864fb403392110b4e29141ad8363027a48bc0218998851f19940bd81011c4a3c0c14796a10c525594a2789aa851f38947818037199a1994336817b0e4a040403385e9179e48441478fe90b4e33445ba8aef148a010c04d835b160e349a49cc9231622577c90896c5134e3892377c6ef12ae430c0e0956b07d6019c522893892af1bbc8618b112bbe070404b806725465aec33785d91273482c1b141c1812e2c4403b83bd12ae501c95e8b7f00c603c4b3b95df0502513c0e08b4f127205bc55e41c1a57a0dcc1bc8b490f1a07024abc0970dde2c444ab96c51886001c9f6927f12d648443028b192bbd25ae9cb90cb0a25255e04b81011622255c4918ccd1c4a3c0c4d3817b07a21d843b4896b1366513cb5289ab92923e624d3cf03006e59dcaef8fe92422170ca27894904ae3e6440d8d1f10f6176c8c58fda92af025c58883eb182a1da43368665163225ac147912b0e26513c4ab89a7135a26c44d58b17135d305604b86ef16221f1c60a83dd280a4bea60acb110b6240da5fece291d463c1c01a8aee96eb07cc2d08a4194822caa377cb110c521bbc49190688ddf2dd48f28b75012e2dfc2ed81011622308ca27837306f2093489586432d8a1bba5e7d3ed00ce4fac07883029713336488f4b75966240525b5cfe31c4a3f7c7f382151d3d2da6895864c96833f044a48e62966310bcaac4b1982f6433a588c059012d2c3e02c800723392be610281ea955f15c45a0406fa87601ba549c9ed1d3529163368b308a3f14c428f4a2d871a28b24c6c0ed131900764f6801c940b27b450246a7844e1a9a044c29f01110a3e3c6828e942b01648634a03942a393a202c7b30809274e3d996d2932f4f94501461b871a186a39dc71313a512fe4f68996852712fc149433b8e760cea51fc7af1851024e0498010837306e47734a358f7e375a517ca2f142b016400d49eda692006a4f4c26117110a6e1f2829a93b71ebc9b846a78cee1a9a094c3e3025102260188088937f102c8cc4315862a12324bed389177925ee9a88bb486830d041db438b87164e924aecca1197d08be02c801b045d25362d68eac9283120c234886d8a861222424ccf921690e9e1af83a706c5210660595cf037a30fa418c3772b56264a405d23704920dca343c29d1b551a066da829f1e390a86150906c84cb0994289452b8a56133c7b1464dab5627b2300d05720be11046dc45b58da6142a2d4c80b17f9168e2fc85fb0a26264428784b3141d14960a28218897f002414b829118690a4e0048ccd052630e2218d3972b9e02542898c3f0d221f740de437baaee368219fc33f16d20f141df8b6a867f2c645878b1086770cdc1da430985ce20c217ecd9913350bd68df836084ff1b4c5bc42639322142a117c99b0c99065e046898f1322050c287405984c64e4c02c822f243248a4b43819704de44f20cbc22f2d0e48a413092192726016451396b9032e182c91388410a4a21b4a508600832f08bc91486850d66448c1179687272648645138841139a01dc0cb422fa9aa) (ReplayFast.packedGroup 6 0x289c1998c1a8c030054175924100b24a64335860118ea29fc5398a4b1502296c2ae951b20d118063a1861d05d628bc335801525320af492086ad0c161f0402c963f08fa221c49880ab0b0a08141048c8f0d961b54369920f09e60f740a690490c0236fc1be897b243a1d4430d8bbe8e87256c00a82eb24821744356836d92460fac3e08059003619ac3318d990bca44ac36a832f0e860de429f836c92b701649ae8db48fb71f6c8d048e18df24682175c015135e153423f80af25320164b1f82bd002a1f042a68585040a1b6447082eb1245238600a87c10a9a161410386d900b201ec7f04897a86e35ea36cd24100291af6470907f0ea241da343c3b1181515d67fd8ff90e9a3fd2200c6d918790bf60418ab2802b100402c8693002a0b143438513063e248c98492f72cf20f245be88970706256a00ac40105fa0054289831f144d005617e8db70c3a525c20080591b2a289c2ba86ad273e0054a37457596da289a17ec2fd0d5a36dc9c88207040a086c15e967906a24bdc81a87c307ce1874200805926120f241a283530d7a225c4af85130d5a182c3498a03191e4524238914f0aea020c4ad495fa73e221ca37489794fe292c1c38a6e910f58fc074963108710bf66dc85131b6e0af4a4b96790f860d1417e86b48aeb107c280844909e6221c29688cd0aea2f0c44b8b8c92b72b544af8ad912b62aac56d8acb25c651726ebcad515b22aac6458ad29b7336dc15e967906a21f0c200834506a60bb480042fd80b2006c17e4db788021a1c289831f12464c24b3c87c323720f241028db70bae364c5be4db78a26586c02c801b1e6d100620082c506f62df245dc22911752df602c8687218636da200c40118ea182c02c90690a260c7c53f8a4b14f629bc11487052add10068348db908fa198c3358def0d5e174435680590036144c18f89fd1b6e0af430e8a0316fa12c437984f3029a0d440b2967920920acc1be84010f624c040418dd69bdf0a1c8fe8f749b7336e43594de79496375e53f8a7b0cf629ba6dccdb90c16016463a8a7f149629ec244852d1a1e1c0c3828a77063e29ba282d4150a0a502a6dcd0690a26533c6eb82bd00b21a4c6f390531b6a41bc6dc8fa49bcf24c42ad949108fe285c9a684f89baf01640bb91c90a263dd418f8db69b7300cc0364c3594e6123453d406d8c66325a00ac31f003630d421d9631002a01b45b44db7a6ba4bca6d0d12b2b29366602c801b1246198c60d40b9842602e26caca7314fe0e345254d878daa1b2c1ae4d4786ba14944e74d3f8992131c1b14d3596a62adc5ad4a49845a088c5244c218a66308267ec4db09b20d8a674c7c123e516d628685b913fa16d2626c5c9189a4602673c5d516c933661b38832987b0d6ca31836296db0c7c580939f06f217ecafa4b37853a0aa46c14afb8d0a265a09ac5c9026a0952036c43b2cba01b4b5a4af1abba597255dd42104a928c65188abb15f60efc5784401966e10020bbc17724821a1c3148b6d23ca2cec5af8b5d0c2630f2660c04f28d130f61c5907296db05dc920838b16d930a630b8be0981719243a14bfda6ca30d25e7c68300b258c49984b57887657aca5d4a6b9f9e2d42156d253254105de0bb8a6b071636dc1568bce94d71a1c0bb8a6b16b62af45ae8b5f0ac21ed4309955b20e637bc4638cfd26ba19e49c7840316a22d845a68ce70cee30f45ab4a6b8d0e05dc6058c2923ca2db45fe86171bde4d742018a6a97fb2b5c1c78be0933b26745ad89a1161a2d845a88bf1a5c6461a535cbf11a7d1a1e02c8cc082ef18a40bb85d700b24d746d58db70d26182c5b291690d0d05de02c935d0d26182c0bb868796b62af4535868716be107c3d8952e8a333f9428c8ea68d0f26745ad89a1157a29a45358b5f28ba1ec4465890d0bea2d3c9ab8b571a1a0e2cb3793090cf22c345b092e316a105de0bb868702ee0aa45fe4cc1a6ba3772650cf0b1b520a8c7f04c75ab863f82628c38315b20e145644c3998e216e261ac31f086a51e4301837898533c9461a8c291b2930d614c82971bdd30a615782971f2d302e9998f5b054a302a613c5fd2d2d308e91780e6983744ac1ba4c198792100c9fe4809841a0c1a376c1a110111b9e376858d0dcd305e2a1933e982b089c9784c0d82ce351a605c2a31bdd2ff66d582a31e1d2a762998a9c8d0f1a1c6c34bcfa6ba2d7c02c95150c5241ca57bc67715ed2e26078842296931f3c24d4b3f876a0edc16a8ed295f34bc41fc9387184d10062008c0d0786306a529d039206610fc81f428f8b5a0a3a4d7c54d0911261e30995349237156424448418396261a391d3411fb1100659b8b3e83bf082c57c4093812e016439181df07ce1004049472399aa077a200c9af1815077e0498a5303be100423c93c4880310048f2809308f6025c02c86290082336439190148803024c04b8119181611e40328069272e131450f878d0f2a10048fc83c908de148c42041df94a62d2404991db272e025c9e28119181630fc0ef891a96932e2404b80590c52024c605806900823364ae7939700ee001c4fa8b492ab2144c845831f07064bca48dc91b079221025c4c093181601a404b8059179d294e04b8059012604646058041135e30545fe847908de294c2c2878d17120a02529c4dd012611e423d8c0b00ca01a40208cd9266a13144918a52982b)) (q (ReplayFast.packedGroup 6 0x1e3c0cb92fb2a5145f68b4805919de44a28b4c0930496458c8b4823923b2009c9545169aa8600449155163811a26944c79153815a501a504c09702ed1b1e003895d28a5160e29e84af1412160c3ca86c6a26b0adc15d801480df0bdc03751338abe07ca035d43d00d60a12898c0072329448e67f94b522464ecc901512397022e5c20a8a6ea23f24d49b08fb68e1f14043875111841a40d286ecaab16522c74596808327654366b3a8b0ca1974d745a58daca18f07545d14ec19d822f6a84ec55f0ef53b068238bba9c8f1e34b6049cb8f62272a663c9c525965b9c5d34095998e4eb404a4cc79d82391c0e5909c93971ed45f0484f9e0233e47e9884f200d195e5dc865717b5208e4e5831113c10c7666382e7063a208a861c47b08f21dea6c8c47b1b21429e05693169dcf577c68f8ee6a12b42fc24150018ed21d848004f37abbe176c2d88d1f07753c966f291130886436257cc4431ca922ee01383351a4d17c602c8f25212a4e1c79b88bb0be2089c5dc45f1a12a4e1c45d85f1177221ac57c5095a6f22ef2844cb93177e0c445f15087a4be2eea83fcbd30a662f7a794cf29164128963a88a25205d40b6815874f20591a1e36a86870f4541d6a138bbe8fff01643ff507386222c6c1df8b828e471dcc576872284db17b4136506d80b22b5c5ed8be12a1e2eea82fd5031fe1281e503843a933f09244cf4ff9a58a3fe24cfc247289e267a588c05916213cee8ef82c69e534c7c5954dbf9b7e3ca2479c8f306c51cfe39f8f3a98d331a48b7505788ea1dd48a74ee78e4a3b9a5d3cbb316460efc5d3503f97b6184c5ee50398a96143a153d095054e3ca27fcc52506b13ade77f8ef705ce3c2a71fcf5b1a3d30a68df835c8c0b0dcc1bb860524752d2e9859515185101d603a92c495eb41d475b81cb1c7d1cf69e68c0105c21cf4291453b839614ea432d3ab16951a5634a886492cb25947fc4a9192ca2bd41128a90a06f2d8429a8b5aa06b084c0a580f681f703ec5524af592ca3fe457a4a8f951e2a442978a9497172edc1878b8a828f2f6c5f08ad7028e2e7a818c0270966098a814c0072d263162802c26f26993fee7fd8a7ea003199446f4ffba9f62f827fcc22d22a5356e18280f91ab53bae5378a7f14963cf453d4d5b967e43a2650ca7914f614bc5404b3797262c6c5c187c517192bbe1998a2e956350fc55843fb8bb2356c1fd8eea8d03328459b868085433fe457782a09ff3406478582a51fc13fde6f28e6b020e40727fac9e905090436112810c9bdb408c6f681071ce53f8e8698ddf0886442a344c24b0d110a5614a96b29fbf1ef4add433f93da0cfa0fbc9ed03ed0f2e1e591fe962f0f9c58b4c6b879a31aa17dc64505f53f66018802d1c2529561268a549f93092c86e49e1803601644f045a38b56168a7dec7a72b4517c61c385f08a571ce42954f9b811a421a471c5bf11c515a63e18568928b1e3c4a246898d124442454c7b1115123c629988f09ee33dc47e4474980b21d221b8c24d06e1356e4f68d5a98170cdc59f4b4b97be2f4c2998b28968f23bc3734b4398162d1c5a5852f16853e5e1ff96b707f93e3e1ff83fd0f1e4f4a524ca492ba13dfe5ee87c5175d3dd65c98a8106262f8a05cd12b01713ac621494f29bf738d40e781cd1bf53096aef828f00391d2e3a592789817302c29a8531184915ce58d8313165510c62b984309c6b3ac482581cb1c6902e605c83769ebb001c8748c589eb7190c9bf92da9e6f2b342468ad49e4b2e5c2468b9c9e27001c1808c589e0b29ec5ed831b177129261148a4885f70bec2114efd84de0c7a775c955134645423a5c74b1fe1152e3c6854a9a8300e46a04ee7a2ae0ee2769d1eb21712a3689589d694bb571452e8a8d077e299a13fd14f0871083e2d3820f04fd3b168a7849d0d1610ea75dc6db02923aea75fd30f20253aee07b87cf229d3ab680e8751202d21a625288689d4f170c0e5950a9d373a6c01a803b1c253a6e74580371c0115ce62885729d1f43947a68fc3221e473476f4e83a6ca127c59c4e4f897e0bfc106920e892300642484e2980320d0a713c0f7094138367fe8dfd99f23c2a424c8491e9537be01580f722f936fe67c90808bff17fca184a0181ee280424e4db9957250f24a9c7a712a52ae69288ab89b6f57ac07c80fd086d366625f92ab18412ae655c93650b36563a6bdc2070b0934767cf8ff08fcf51543f34c51839a073c7004c338eba1d946444c2b8396073c7624c2192aa0bfa605cc2118552df680b8e65020e377a38ec7b10e392db6019803d1ad12ce6993917328792ae69289365097e578417f49db80ba34824afc20d040e07aa4aec95522a1256e58585351571237633b88dc81f714d455440f781ee03ea035c06b094110a63c78428867b1e3419e490f83923a3a206c407081a42ca443c1c91ced2026afc8c14854f0a9c6e043618f1a0d8219dc72506760ecc4d188088f3f18544ed43618f2a1e6c46f42f586c213cc4ae82f48db300e4709454b8f2a1e6c3ce88de837706ec97c44bb8a9612ec2dc461b8f623d743d8871a8c0302c468e436d8032539a00ac601058a0052175c7190b7e1e7a00ac2eb0c36005402c801b0cd21b644918d99121e0db20decc33167210e400f81bc8e873144a8b461b9ed2180630082eb0e86187400a92410ba2016400d8663145e) (q (ReplayFast.packedGroup 6 0x14bcabf8a2b094e12bc7ab407f861e2ca41718b2f0f560c54aad88d310e20e2414380dd061e2ca41718b2f0f560c54595955b119a23d4463885d119624343fe8229130a2604a848403165a59643c68b1b0c2619ec4b88495077a0f2433b87210d422c7459286e10dc62c7c3c287010ca206048c188112afe0c941a387f9103a0e7c51581fb03463a1403f815887470c3c59482e3165e1eac18a955b11a621c41c4c8091659037606e8a5b062a2cac1c4831b0fe22c821c4c0dd061e2ca41148a5b062a0b8c59787ab2ab623343f680830ae61f5c591900521b9037652d8083061e2ca41718b2f0f560c54595955b119a23d43f688cb110a2c342db861713861a9495c844b23de03746a04315965a0c3c02c8a5b16520b8c59787ab045215842158315164a05c4381857b1196231c45784ff083e0e2458683a3071a0e1c5908b1d272223dc33c820716362c7c9f4867d09422c8a1d1c7ab045215ec38488ca871302041c79538862b016452d82e3165e0c3c59483150e262c740b7838714650c561878b2900b2296c18a8b21010619c486e841521b20604a758b1a862b10ac1f387c30f460c3c594805914b60b8c59787ab045215ec463885d062a2c3433d967927222c741de8205278e460c18f83a9064a1b5413b8b1f145e46acb33937d164e481ca7c936a862b0c3c59482e3165e1eac114857b118e22dc040838f257e54e458e81fb05c62cbc1878b29010a107c62e9357094a1f7459393ab24910b8e1878b29045210ac3a282e3161a021c246805914b60c545908b2d21ba1ec41c780850c320e24ab7955d25824c0420f8b250dfa1e1438086ff1196231c46681ff03f6317458b8c53110a243442e88b70fda044c2528b27163e544438f830b0a4223142e589bf074512365958b2d061e2ca411482e3161a1ed472988d310e20fe459088cb0ffa521458e8617010e221422588c710ba2434428841f0e8a0e3c1c4956f0f3e1254afe9301164a1e1432786df03f623142a78c6b0ef62c7c1de839e87130b8c586838f061e2ca43d882291a1a535c30a808112350b8e171930916410b8e1878b290856260c1f788ab165a0b8c305896d091a232c441890d0c3a03143338b1c85c72cb4455830f16521ee43a2896d091a232c42a890d05c62c941c48b1d02de24bc9d984051f6e027401785bf0d631b040968cf687130fbc21581f7063e3ca447d86b085c71ee411492d52b8e34344c582e3146d0c561c483148ae72c6c2b992088fe30c3c59690dd0fe223dc58d480996422cac1878b290c26220c8d743f9862e0e241fc47098ffa05c49b344fd812605da187cb2d1012296c3848b1b09fa0c3c65b47f181c219dc18987f090131c2458d8809164a05c4215805916562cb430987af12562c8cb23841f0b5e0e3499b8b2092573cbc490d4671f651c269208b210e1222ae1c68b2c8e132024592870914b605c49b387fb115636dc9bb8b2d16de2c8a384d2411642089c4048b2500b22cac3848b0d07120c5c60a886b0ffa05c49444709a4822c841138809164a05c421596a104de098458e89470e124efc42b88b3100253c40ca8b2300ee4a9a404c8091659220e59587af0856220a404c4fd0856202459587af0c264904441cb211e520c6c18b8a5b161a5a84130826f12562c72404c05914b6020c3e084fd08561adc3058809164243641878a2d1636488c58e4809847646e227ec4fd1012220c52d480980b22cac30986771636202459091bd028e4062404c38d101113f64418a5b00b22cac309933709f9220e65b8671844a020c3d9838d2c164a02215c671000e2cb42158b2b00b21a0c3428a5b16462c6c5558083044a463c3f587e90ffa22bc41d893516de24946918b1c88572aac2158a5b000e2cb4338888311f21fbc04182250fe2463c070892088572cb430980070ce22aac21584fd9642089c1c684fc9a47098418f8b24996f4904590492196361a3c591491b9656016452d486d8f621eac5f2479d8116024a286c093023d0e9e0498122840308a41008190863b0c74188947c863b016465b41478126465415d828710920c740668093011a0164a0980271356465449082b9057601dc289831f028d0c768ca8059282633bc490809301160234015917d0a262644286831d01e6045c4a0431d92420164a098093011a022c015919522fa144c4c8850d2b9233bc15d831d29d2250428a90b102321e343ca879d2a1249ec10c8b351ff10c7604982bb124201648ca9413011a022c015917d0572144c18f89910a1a591418e81190ba65a64143849704322cd41d344978f4233e464c431dab92144c02c94a71a4621b42448483123634bc26d84970f8e289c18e91f70a061e8c19a91e0a32b016400885d501e659128bec0930576415614388489b3f136c244450d80b258346cf95c90a19367ea098cef0ba258344fe8d9e96832d047a54f1fa50e2b520a3c28700b2289c0a39169000e5a8432b87ff0f6a4164a7b45f180b217c432b92c10ffd17ce82a8cf91e3d0c7693184a080c317cc030831ca2d33f6c67c8f02924345a402c954319de0044a0380ed2a86016495e8a1b124145a6066809300b245a4a09898ea2d3153495e82390126045c8b49241057616143c58793235204e4292835901aa0f728b4c23901260ae4125916322d2045c013808b22fa0fb4b5094750f36) (ReplayFast.packedGroup 6 0xa4c67c87a0872f1ee4a0a80bb19a6163c3cf80090f320fa43c983ed06a21ddc3eb8ccd1a0633b46598ce30ea20b9c1cb8bee8faf505400483e907d61f5c6708ccb195e333c1b383970ea22fe23ebd41500120fac1f387d706ce31541738cc9196a1d4460147d799ca318465847b9a82a330c66d835119f631846854293850e024c149479f89c234c23c2c14705791af635e905120961d3482746ed97be1bb45e9405f807a017a3b6ca570e43019c1ef42e38bb20b8c619471f81e20e9a0f5d40b1eca07aa17dc49b05f61272384c2c302ed15ce2b9910a8e0f41cc4e246a58ab20a3a351c21d04422b32350d06f1c6e41248388eb318de419a344c4af0a7a4f322dad55929a64d621b0cce906c113ae23b913486c31a843448361226a523423d805928de379a1b0c6a30d1234c435786ad0ba2016400d8a030cc61b4c27583610b6a141a275c689050e13ac23b884889d71a8c344861d0d5a2bc4b6a86af1a62280c36586d3050e1a94275847b002251bc5a046a58d12280c35686a30ba21abc02c801b0c3a2bc469886d50da6198c35291572d4a0b84a0582b901361c1a352c68914061ab435186af0c3a2bc4b6a8d310daa1b4c352809b015a120400887079cc643448718ddd21f240ec881802d13b51a9635186890d5a1abc6988a030d961b5402c801b25521a941af806f234601246ad46a58d1218743568af12daa1abc6988a030d961b4c02c848100220af4138801b181a13ba351c5d10d1234c435686af00b2006c30e86410b721b4c365846d08e213aa350c6891a621abc35685d100b2006c50186630da61b548b992831836081499382b923724954834946f1b291a2602c8a088b6b17ec57892430b6916862d08df88cfb18741634671a2f22d1c43c4389acb249049c7966f07920e22330c2b7243d197615190c88b6f17ec2d7c5d30c41168635f812f0fea23bc86f81570dd21e9c0c585ae8b3318a45b280148a43173401882a304a90bde008965125de006c02184911c4d09e615c8092842f237c5034001800e085ca618f6104f245440008207042659dc04982f707fa2cec8dc878d2afd0bde10b8f610c9e14845a8966f2482168403f42798126190c50d8f89042e3d84a61800704f243a46bb852084f30a3caef8fc90bb6190c50d8f89042e3d84a61800705ee2cec29090ac842f001c049811f08ea11ec10b864326ea286c078908d2d41085e049811f23fa085c73e95df162209e46c9859884f3001c588927f046e09e22d0cb610f8a2d6a290d6f30a421684a61867900011686049811f0b332af4049800716ba193c06a847508f611f403f88db278a40dc10e8b5516b636f42b9d0b7088a377a290c521046e024c8de864326ea5532290cb5d0c9e29a4a618521269a2d5433a83c923b62d6c1168dcb16bd14861e4826123b62d6c0498abd16be05dc79e8513280a2d3a25fd59f2ab904460888a291521125602c8b65012e0052246c5c9157510ae281865c87f3502c83e81ec87bf0afc04943b197fa31721d4c037286a52b21d1c5a100fd0e7e61e835b066a0ec44cc4389861e01fa19dc677170d0c3e7bf8be485ff0b1c0bb409583e6025403f42e38f76174c3ae86610d5a3a4c61c41b3863619c20d5c1ab21d2177417189ed13461bc43cb878f2ac217740d590e905c627b44d186f1000e27940d18345061e0bfc07a833b0366014c4a541b386a217744f683450ee20f5c4d186f1071217744f6863d183606cc49143899fce3a7c7128fdb1fa224547f6433b8de20d14022894a861f06ac874863d05c2005ca34917b0367293416241ab8bba06ac022805303660d141e880151f12393a0d9c1ab04b6014c0228015210a3d840d1804f0bba06cc2d081f31df2248c3148a411fd106ce0d98337097e156468f41b386760d743b68d1e835717744f681ab0f1e1e5c4d182e30de21a8a0d5c5dd1b3251a44cb8305036622ec1098c911f120c3c1a8814b035612e451741ab932e17746cc88bb036651a46488f890c3a06aa187c5dd1b32190c4cb81b319223e245bd81ab89220b120d1c5dd13da47f402581ab034654dc32180ad0e6e0f4418a80292c7e11f4344830e862b09c41398c0b0b7106ae02591fd0bba27b4171949503560164b1f847d061e09c413989f1005628bc0ae83390e0e54dc8a882130972052a187d0e9132e0c141e78eca835717741719495009647f44f6866f2b6e577c612828f1a3e11ec32096bb093e11f406d820d040e255407c84bf2c7e3d8c0d591b5056a0adc137966f077a0c3c7f983df062a2f8c53e8ad7178a2eb45cf8bd50f5a08ac0b7856706fe06a4689431587be0c6c5258a7514de29e45278a7102de089c2b381a918ad0c3e7f98acd177e2e945d98bbb14e62edc5cb82250e5a19d40d49501144e33d44a942e38d0a53ca0d1d05b08f611f48fe85dd13da068c00389a30de210a41ed963f2a3a0ad415b8ff28347012ca4a915112ba58fc10383db03550376130934c80ff2aac18a8b2b061e2ca41718b2f0f5608a4aad88d310e2037403f8b0d12de0fe458d8403164101fe06e830f16520b8c59787ab062a2cacaad88cd11ea232448188c70ac226144c0828700fe0e8ca8484032cb22cb43c68b1b077a0f24309867b0cee2c7c3508b1d27d21cb432886530e061c0437f8715164a20442cc91f10302597c40e88a52756)))) (q (q (ReplayFast.packedGroup 6 0x5a8c7af408f83e60e8a004c00908fa06e2004c3610372136c0dc84eb06c211dc0048055057206f418f808f07ce289c67941bd8a9a144a047c1b909d61abc8f18a028013280c0dc84710d5a1abc02c801b0012453caa8820d042644fc07b400983721534501866b037213ac1b084770c3a0a1c02c808f00ae06f4004940d04d2326466a8589197506f602c83610d5e1ab430e81b909d619ac501808f003e198c23b85d100361b4c289870b0f321a440398014811f0a1c00d808f218a00aa047c4770ba2193c2a1855b1d36130c20684d90a5a182c706807f011e0ef467e408f8136023c5f28bdf15022f64a2e8c8b1196041c442844b19f245ec6c1408f8d76006c0478bd30f8a2ea476a833719520eea047c1a10e5654ec5ee89d914f62f0c3d3821f0eb2247c37684bd123a04bc083888524ae112404784250fa106e61b085d10d5a1abc02c801b06e207d400b801f004e19ac5018def240e06e426f847b08da083c104807f076606f2104c01f002e2864a3b8209191e144a108c1f3086201fa0dcc05900360d8435786ad0c3a0dc40fa801f002e009c6f78a03050e44d424b86d303720a9c4ae821105090a9e27c80ad09010a168bd801484231744159828483eb280c0fa83710c3a0a9c89a866b0cc6174435686af06c2016400d82f500e210ec24085132be627f410842f58de61ab43578569229213cc1f583e9281a12c41ee82f48877016400d85e918190a9e153836083eb280c35786ad02ca07d421d45e992d2144a2b9c20d040e07b221dd135143a45221b8c6af0b0a08241b883610d5a280c36a8d8709be44d4ad843718c3a0dc41b085110d5e1614104820704064f1498e85d10d5a016400d86410b7246cc36a866b07ba483c50b84f916ae4dda1b8c3610d5e161410486ad00b2280c1b8847b00e245221b8c36109020a9e26f81f484231ce410891b283eb187435685d10d5e0d8402c801b08ee11ec0de828d054e07d46f384c506e2124402392ef1c4e00421b8c059003631d468e8f1f144e46e497b83d704062d8c9d541f583ea4c74513807f055b38dc0e58eb2854f0d8423b861d0d5a1744357805900360ab42898585040a198c546428d877a31440f9807e837b016414682a7037a34dc35686af06c2016400d861d0cce15cc1b8843b0daa280a21dc31f24590dc62e88371057209d415b91831bbe10ec8698441216e137c26e89b08ae7187435685d10d5e0d8492082b38a260ab618f837123050a9e0de906b202e34dc1b085d10d5a1abc3278059054e187451383ff248246e41eb8de70a26081410396f305664b6c15695b9166d0ace8749347003a4d9464742ad8bd20a140748b7c854f0164146c09326ba377a0dec1bd20d6099697b8a26837b174402c801b037a198c89541bda0d61abc0de85fd0c3a56641c541bd9a6e1abc66e931d0ba21ab41b08059003616e436a91830a2501c626f84db05060a4c024816501324cc407480a9015e11fc0de8bcf0cc619a403882650a221f0421b917b0b0a081400a8e97068e202c181426582ca137c26d9331015e11fc0de8bcf00920a4c05480e901320a0c8bd84df002a0a341638a0304ca0c0a146c01526ca0ab46e2407182ca137c26d9331015e11fc0de86690cc619ac5e7804906da0a4c26481b9015203a404c8fc705060a3426f84db22f60ef4b3c823d056601c49d58dd1286e42da146c3bd003614449e287c1086e45ec2c28dc5040a494c57586c719fe0df44bd8b7b151a2e9c52e946d29c506f60b284df09b64cc402480a901323f1c27082830ae6288c14683bd0eea06f49e289c522a2413446841bd82ca4cc414984e109be136c057847f051a0ef48bd85730036132415380491f8e02641b68a2303720a0c28981bd06b5103e4e6921d174e4b2c20789c4837b0ef41d88c3d1846169cb4c823d037a3712146c01b099213840b293310526137c26d80af08fe15cc15380491f8e02a407482830f7245ec14642a78cda02a482b83470f250a363d083d71b7e0a1c15391a705191e8611e80710f411ee623f85111d8a45ec21b87a19b8a485c74b457382ca137c26d9331015e11fc05480e92bbe15cc2888ec5087245ec3d0457382ca137c26d9331015e11fcb258165266245ec26f84db099206e414185730cfa2d0c5f9861321722cec67c47a1ac9637123ccc99120711d2e9e285128cfb2abc5a24303a4a60c0c33e82848b1f41e45ed45758a6a2a721d9d3ab20fd0a0e0b29331015e03a42ba84df01520d4414482830a22476c76284370766472c89a82b72a3a316457543b381d2144405480af1d8a10dc6e242838512059499880490aea132426d84df06960d441ab8283015e03a47e3893107660db428984f72306163c498847f23fa0b143a5964b26263d722c7c47f0bba3ac44ae874b050a316498495de85070a240b2857509be0d2c00a8bcf0a264d948c180e9002a0a0c6e2428982ca0124144457582ca03a4024809102ca1e642c78575226a4d622bac57502ca0d441ab879904ba03a41b6801b00921ee47588def0f411ee62c7857502ca4cc4057847e8f4305942c780e926b21e7e903939e8aeb05941a8834b2662133c2ba4799a36e05da2bac0af0ae91e4e4b596308b1f0d441a58165266202bc269857592623e1a1cbc575144a40b20bec17d06e50a4e14984db1a610a4e66983971932) (q (ReplayFast.packedGroup 6 0x10f23bac247009605844d24767856e47223b0c7191dc91d7e40c88ef1a991d66204919282d305a49f18ab087d70fac679471f8e0a1c72387cb8f0c262e421f5c3eb2d151c2e0a380ed0126324c4c746fb828e0242378c47b03e51b5636a8df28ddb152c13146ad8d5a3b1c70581cf1ddd1b5681581071cf11b4e0e58df28d8f041c73446af89ee37e2356c6ad039a072473c46ad9c96072c850468f8d1e07340e58e488d1f221c84f4687825e31a22e3c5c50b8d199e0e681c91cf519867048eed185601fa304cc01142e595c8a34425884a3a2c0178d828bef24845b742f38cee0bca2f4c2bb2561179635f8c368b8f04b43608d008b131c7c91d45838b8e46322becc93133d147600c90308a171c34ac9429385261e42284c7c122b90f361e691dc89d714442c14437952215c44b2400180b20002211cd4706c5104626e86fa881f051c5844401808228021f6c23113e50eb61268eba874f0a4c93a43838bf62bc21a0c287070504ee02c8001027635cc33742f98a3a22b49dd42e98a222fea16ac19f0f520f9489b82e91821092e35b80090d6900a637c802882f7144465f4169843a087c1108a5080531ef42a9802902f60b549e2866d0c86092c0b4912b082254dc600868b09be0bd626285e882d3154c9e287bd005205ec16a940d0f461ddc1e8866d0c860b74a9b8c010d16127c26f84c502d10b56336864304961e543cb87370ec2265416e8c011a4e127c00b801f0a2210dc304827304f651a4200416984961e6c00389a302d2564c4918b6a82f7503490b85530f7a50344a2960d0bfa31c439b90e902f500a6b02802882f7503496d873718e258320b4cf7b0589032639b83d12cb61dda014c6431436347c2ed9358800300040b4864317125afa000c0291a3e4e3c0148d1f000205a40bd87690ec2190c12585e5003b289c83440018002024c0148d1f02d20004045801d0ebe1d9c23b80c902f625d2064c147281a44ecaac401d8052347c2848eb1000200749ba82f52a6d007600085090052347c046808b1d620cf400e86431712032498181690c9e0b54207909085ab00a45bf824b0c8614240b48001028e347c7588a8d294e4c0c080920d05ea0b7c04d82d485eb1cdc046864304960c54b50401d8c862e24125905711b637bca538a17003a3002014c1690002176c2ee905501250006000802885ab0254513834b1c7500a62c4864302d205dc5c4812304060b5468f802904e63f24972912c85ab00048978d1e800305a432185dd0cda000480a416985ea0b5411c816901e20fb4284824b1a3e176c8a091bb074e458c2be8143027213ca17ad2bd05ab0b5408f816901e20bd4003830505f2469c78842f982d20b5408f81a30bed000650d82c700010b562858f89028e05a416a82f907bd0b560b480f1060a142c7c484230a12347c14785db05aa4ddc27583ac85ab0fb40788341012609bc16a4341849602b41a042d58116023491f82d5073e19841ee42d584961a2c24082d51d9e57ca1d6c50b02d203c47c483ed0a122f2c24f928b016e11d491f87c70f461a1c1d6835a8a1705a407886430496199c2ed846d08f6142c24f8b7f1796287a333c2f502d21424321824b0cce024c0788007060a4e3c1378273011602340a383ed049633448678a2721162f2ca19849f268e13cc05b873714aa2cfa333c66d0a1513ae2818db685eb199c33681690cce142417a81a304960fb407880ad08f60d042fb921508ea127c34784eb2d42188c761468f8496190c285816907da0be49b290cf0a2634fc81c45f7858e0af42e895e48683024c08c898f166a11f40a184f285eb05a433383ed0846190c125864f247e047c28689cd050e0bd416a9347198e3fc43b087690bee1e8c874850b056a176c70642f582d2199c336850d0496047c4c78d2716fe529c07886430a1600745e590b0803b1cdc1f6868f05ea433c1a0801c8ccf05a43218a1b1a3e176c33380f1202e11f4238811f093e2f2c55a46679a3e176c29686670d1754dca8946679a3e176caef864314363e240b4850904960b541ca8ff3156a024c4c78db728660a1c27b8335109d05a69ba81691a3e285c2ed848102d24b6c7c485090cc3136c6544603828e047a2f8d5e7058d05a696d83d10b1219b432182df272e14242ac92db142e4dd41258f5b0e6e1ddc3d28429257a144c51a80770e760cdc2dc8603056a181c69f903902d2289c2f846038a26051c387848109be17a651391e88b134dd408f45699bf638d471e81c91d69142e2a5851288475a1c9ba82310c86108c09045098bb2347c2ec86430496142437885b88a1317642d387650eba27a42758509028e15b471f834d07bd14268d885090496503417145098bb2347c95e8a150eca1d74a0685d90c86092c74988df148a144c162817689d703c419f44bd8f7e5bd224bd2e923b511269e284d70b0d10ee8e28b7e8867142c284860308711096018803b1add044611692b70221105620a8f4f0b823cca20ac5c30b9e42e2206c68b093617ec30383de87d31ef4668858486e3127c34588db093617ec1b884330c0e0eca0f7c1ef08fa257a1f3c55b03dd0ece40182c486e32c3ca6142f5a69a181c9bb42b386be32a4a1142a78bae1982142c287012509a62e38c2c841f0ad47c481ab04134c2462c41f59aba2be473341bd977e2e4c20a8a808373) (ReplayFast.packedGroup 6 0x21d443c889f118258dc29c8d2d0396132464045378e8a0f1c22cc4711a710f1e2b1856129ea59221b5c453111652a2168c3f1078d08266a4836b0ac6158423a847d08f632f46948d191a721164447887f118221d429b917915ba1d446408c9b06a2341a053c475197a34a422c80a70c76224c41c82d105ca08221b5d3750ace158c23a849f178254dc23e878085eb11448a28582853f0a7c12a42e38142028c7df427d960e16620eec36b0f4e0772121c083044a232c46687fd0fda06540ff8790838b001c125417b87da5322064c76f0e4a0b8a04cc6f9013102ce003915118b1026e13986cc81331ef42a98585040615fc04d88bb118a106c95e801b0aae31940bd80c909be0264a438e8d16e2131407489e518b21c8c23688de81334af43de8c650aa6155c20d809b117605ec8f280530b0a081c462801b0e8a02cc1b68d9108f60264917827d132902ce0bd85530f7a161410180c923ca081c04d88bb118a106c95e801b18ca1d14121877b0ee607141a28733016609f62f3868d18b20b1430388d084871ef463285530afe137c462846d05e905ee12187bd0aa61614103809b1176319495e817b000e31647b09151060a09c4a43802882f74af46328553118a026c3de857f048611b423d854104fa0d7c0bd8b6b12461e24163427d8f7a154c26f857e84871ef42a98585040e026c45d88c508364af400d855718ca1dec3b981c507a21ccc059868d18b2090c07494870c6a0b1c13e4243a57a319404d88bb0aa61ef420d801b038a1614103877b0ee60f4439980b30d1a316439893410a9223143a28485144e090c32386c91d1a50f431a42438bce007c0139487100218d430382428c6b0b0486540b385c2258405b848481371d642a992bd0836006c3de86212d3217ec04d8d7b0d91026e20d86210bf617f43de87f10e6a1cdca0c9699118a154c95e855718ca0044059836d08f611bc8b380a9100218d42bf809b00f6130426f8ea51b52403480b90131faa00bc72b8d208167106c31085fb0bfa179c3de87f10e6a1cdca0c88c5257a31943a288dd08da300432380270166200403d88d091bb00443de841b0c4223142a98c65257a2374014857f0b0a137c103868d098a316446fca2716d523762a9848491a3289c12148c5883623142a992bd18ca1ef42c2820511a2237c3b98aed0e66275c46e48df91a21ef42a98585040a106c46292bd003631943328a8d11bb3d8404b90ca91a31ef42a98585040a106c46292bd003623443328a8d0c51234657681c50bfa0de2462d2bd0036154c3de866b11762bb40e285850bfa565245dcbff2d551b4e6ba86d31ac91d663de8bff2d35090e7f68feb1f323f747e885c50d82090c31987588d1b1a348a848ad977a2b345dd81d5172d22ae7b3809083a3006c1b680e91bde10e20c2c18503160742443c683267d0fae70c890f1e550c0e1f5830287d30fac1f442e387d60b8a300c3eb0c01085e1f5821688570fac215488387d6400242bc3eb140d21461f58f3a88470fac211452587d61492427c3eb238d0fb61f583ec832f0fac0cb476387d61d8a408c3eb22e120261f59216900b0fac716480187d632523f8c3eb19111f5e1f58c828d970fac36547d187d631e22b7c3eb0add15ae1f5856a82870fac0a147b987d630fa09cc3eb02711e8e1f587a284330fac10c44afa6d612bca7f47a1864a1b7c4e8479f8a6a088c8c391c32d211e5e56c861315ad121ea0584868f27084cad44791844a4b22366c6cd067d1dd61f58a448ed70ad40d54729a77e215c4598801255a110c94e46b580fe2fdc83a469f843a3942302cfb7080a0c9436f835c896f0e34a8344b38f86092a1c1c78d21610dee9b282a71b890aae60886e105331c045b340efa30e232c4868677119e231c29a85610f5e0e1c42c870502de3cf42fa93e9109603bc10085ed0c1e1ca44bf41a7844a069a14bc4e30012121420e84dd1602016400d861d0baa1bcc4cd85b90d6a117423287c313760044a378a4f20d10a46143809305320a5c1558d9705220dea155c29705560dea14cc29705520dea14bc29906f60abc14b8f6e8533363c6d6829906f50bee9bb8a1705f50a568a6881f05290a0634183832da903be1f288dc80c3035407881170eea091c02589a5041a084c1a2814b00c211e4077828106a60ef40768059017601fc23784b30e8a324457692bd05b620c48368a271fc241bc8388fa520c6195c2e2869f276a2882259c20707ba1e0443284c50b010a0680b906b1bbe3b7c0c587fe81df0834109814b077a045c076820701764e3ca84966f24820f243d2878d0f1611bc418852910ca12cc8354061848e012c4d28775041a084c1a2814b077a03bc08b820701760a048e482b706e618141f7938f2a1259bc9208c1907921e9403084b31fc1018614382b7020212cc7b98fa500c241a49fb905c896701fc02c8f1f044612dc0cf84b315ae2b6c29a9266896701fc9da84b2896f2b2c5ca8387175d12ce03f84b3096e4e7443288051751181614080ef022e03cc3cf8213068a0a048e482b706e6091c02589a50eea08340a580ef022e4fdc21eca2723a10a061a28775048e012c4d281170426083421e8605058a05dc3b58b7505011dae0a592412b91181621e811701e21daa21ec345048e012c4d280ef022e03cc0788213040e05e430282772306))) (q (ReplayFast.packedGroup 6 0x187426a81e10b5a1b6c36b880b099e0814470835b272207920f0c52b198901260ed82b70c3e0ae40f08205040e145402480ad06064d5c5e78bfc8093012402c801b005604fc21982630a72593a28ac0490012016400d801f00e62c043bf41e183b6012415b82b90c3a01647e3804900b2006c40281e1015202b43eb818106050786402899114aa00ac10c9183027e1f4407e843283b707840ed880500b2006c067934e892b01642e984d9098e138424a80090a9615248bd936d25325b5c52b851300d214522afd31d0a2a144a2abc69114ad152e02c854903c7006c020917b2aaa078c3dc8ae50055152624a800909b21374244449589ba174c24a45478b96462a2a0c3190f6202041c7939503fe4dba156c2ad20d514e62a5845d0865061615f82c700ce3fd2007c00f0309069e00781a68a6f003c34a44eb801e3ef2094c00f025112be00793e88953003c9974459801e1f62222c00f10190f6e00788d882bb1be40ae43d387be1c220aec55f02ca05741ed836282bb58840b2815d07b61bc20aec3db02ca11140ae8c2924020f4c9ba81f2888b58842ee8165088a0f6c19e96d70cca275a21fca55106110a603482c482c700243ed415d8abe0f6cb10815d034656fa0aec4450abe0f6c214833d265610fc00d836306b627bc0ae8163245e0c148a8877704e609c41cf87bb269e167c8bd862a88ab1a1412544538162349a222c165088a0f6c89944519e163a9475f901c888b05941ed836323fa427221fc0d507b6244a20cc8230c490f663b595ca84030ad47854191949608a40c8820111965744296841915020f6403f853114f21cd40734419aba214b48c3852f00fe29e40d88a3884031c141c3816f0f621ff442a890d27420dbc2fa967b00ee098430582c514d106461c3816f045229cc20c8a81040211143fe843f032201fc0e6950e888b29cc465896c887f0e1c0b787fd10aa24340c8814d07b61812100c38702de54347548201077a232c0a6843e88330e1c8aa807f02ca106453c852f2a1a3aa41de88cb087f2154486860488330e1c8aa807f0362151c21f8527292210642528a7722be3aa221fc74114e20f04a874419a2aa01fc2a381b10a4e52442528a7713a64eec3a8887311690f1e2b88de685eb2d6c5ed831717710a5600392d706c20bb213cc5d30d9616e201cca8101062b6a007c03904f20a54007843f0bf600e4b85926a852b105c007843f0072174c2fd862124d644d464d400f99ea34cc69e800f0072326c14a8c8112ce204c44f962b08310a56270803884f334cc26e8d18801f003c69982791a31082603f91fb1599003e00784451a79029e8cb8db8801f34f46998c47001e4644655400f8412098414a91fd058a335c104847523fa003c00380a70b4a0bd408b808b04fe349217ac209007211d40d1847d06a6159c2b082f518b24f147c78bc285eb198c053c209000e068c9ba91fd007217841a9856105ea029cb3c925b2969029e10480a70cdd0bd6007803900b2022c33783c71a490a56130803904120d4c66b8295015a0d346a182f51a52300450b864b2cae4d3423442f58d3a0bd214accbd1a86170414a869d2ca510fe692800f9a6600e40078419898e34b2007cd33001e09e626e8038801f346420c88750f96227c220800f087e58ac13c44198ac6159420c84a9094e00142c6918a84f309e421f800f0072114469e947109c231b2228c441188d10662208c47087e2284440800f007232aca388d3c84f3312c65682791aa10dae275878d0831082622882090072139c640420988a2320401c82091a720dac2288c8118c600e42b18561039e14e4460887915ba0d5c64d44518072114469684c71a651146631836b2c56228c452888d117e21e48f78d430ac615842298d2908e258b469c436b807234641b584e918c611ac6408d390396158c2b08539007222f444f962b09a234b21b5cd1918c634a401c84e9190200e4271836b1a7110663c584ae878f1d943ae88570a061e8a0f6c23503d908261aa8d0680730f1c01c8c63041211e468c4209878e35241048d430b8a00e46318419193600fc2284419878e00e463182091a86352420c8c4700661714228c4512315106601c8c63078e35241048d43083232048bc845190ea21fc22884731a51106601c8c63078e35241418147099e34f4696963919e90f1e6a482091a86171401c8c631a720f1c68c942d2c6a34b445e88c110fe21e4228918b15ba45e46948033193632040578c47048e0a0c09f898f01250f1e01c8c631a7208246a18d4908de589c69440399a9208246a180391a5a106469c874d078e346422a84d3190111561b58d290e9a158429d88c111d224b465e80b70c96230c48281cb006a17144ac86b10b2a33ac7d68c7f1a0d10666a482091a8600e469684c31a6500e601c8d19083234a4a16846b1a7110662b38455111e2294b1b403980721062007c5670aca003a1b5c0a30ace158cb148540841314dc22c820906d635222a0c5630ac258b21b5cc631a5234642e5836a8a6f11641048d4918c634a429b84771a7114de2b1856108a6223c45288c10a6e58b4640453789a658dc696445984123524631845908da346222cc5371a7a11642b185612c920f1c43e88790ea220744608d070a72072c64083511936352c66b45378c82158c2b08537143611c41b08d392c92) (q (ReplayFast.packedGroup 6 0x405c0ed8e651e9a17245308c130dea204c40d8fc3113e1f9427c80b7166604c43ee90fa8113000c03d80090112042426280a88213135c36a40a98006002405487c3038a0422054c003001202a4084c4d7205502a6001800900b2076c28984d720ee0ec452740898006002423c910c800700241ba80030f82071480d4003850e002400180890212079405484c507760dd421382b7160211bc02c801b0a5a1b7c3ed861d05fa06fc97b85130f264564041815529721fcc8109011113e3c2217ec52d08de0024a67852305f9109e87f80fb1ea10eee05484c50a5a11bc00494cf0a46016400d81090dbe1f6c04480030a120bf402c801b0152131402684df08de593c106903500122c041468399868a0f9a1bac10903ca1d3402c80090006022404185c50c3e02a426294cf08de1874143869306ea18b42d68655045e23ac47688e90fee2074477844f21be05547a481bf12610dd630e861f015204240f280590036000c0448083098a11bc01786930b721aec2e2874d12b2241448087f711ce055c32a812f0c624382054c4c502120024001808906ea1a4c21380a886eb1b1c80d40a98d260a1c004808903ca00bc0848003077614b4242806b299e2c0402c801b0dbe1f6c03d861f0c3a10cc05487c1038a404a054cc75031614b402c801b0a2602a41d883752916149c9e68461040616e49c886dd155a28c41a281cb1c890dd655992f715ce2bf42d441e5898a002408484df0d263b6c2138ee28213137c08484dd1dc9042603d800301121374262852d0212187430f805900362de488090eb0a2e41c40c58ad2821311bc7fb40fb80760e62044c4dd011201ec6f240ab914e2f9a044c00900f613146f18693084e376a001c4dd001201ec26f84c500060224296861f0c3a016400d80ab021215d407d846f16f1042602c861d0c3e1314004801b0a5a1f6c03d84df000604246d78de91aea07940978fa91ac9042600480ab00f61314001852d09be016400d87db0c3e18743a68db11dca37ac0f2812f1f52359a07dc52d0da61d346b381cb1dc902ae0048059003614b43ed807b0006022455384170c1602ac0e287c3152a4b4c4b640ab80f6000c6d4408980b21f042848099038a092c6d784dd0a2236c498c874d1532369a001c4c50a5a187c004861d00b2006c3058003056e13743ed845101121f049e28585253246940e2824b0a36533c1018397136e526c79640898a5a016407d8b01299e02246ca86bc811303ec296805900360ef41a286dd06ea16e4055805901122a3c21b8a8914dd03ee02c801b0f860ffc1a28b14811314b400d80fb154a29942978a9f0e72522a001c4c50a5a137c30f80090c3a016400d800309ba1f6c0448449038a137426f828708a21d347728e3102123c5a228c00900b2006c29684dd0fb60164540444989ba14b402c801b08de07945bc8451203a1d345548a67005a11242888a9514b2329454d4451837e1142044c00900b2006c296800309ba1f6c26284df0c3e18743e0808908de07945bc802d08a311443a6901c851b033c03d80590036593c24f820d040e26ec42840898006107426e84c509be01ac3e087c30f16002402c801b0a5a1f6c30f848d011227fc0168a4328ee157a044c0570a5a2a041468a7f14f629cc3a6950f156e39ac0448f52891b01ec9b282bc8007131426f807b00061374296861f00121874143805900361f6c24681e5097512367559021005e123225dce1b1c163a0489083991cdd07962968059003611bc0e28b790f823282016c575154214c4553400389be0024143802d000613740f2812f03963ea20f2c287091a02ec3498ee51d22173437a94ad1d3a205c421832105ca0792246ceab205e0e6478a400389be3d5477481cb1812000a219cf0d020e38521ddc44f102e239c1cc83bb020e262481043bb889e20644778e6f0e9a25642ca848c8733113c40d87f71026227c2c8916f0a6645da184c44f103223bc40d87f71026227c2e6812f0d7e164425591770aba3532181c12f0d7e17ac255406b898a002426f807b0c3e187426e830324a201aa0f9cf771c7a41dc7d383091fcd01ae8ae87bb0f86142434194cf1602016400d84d7090a221c22e85b90dba142c03582bd068a07cc03f88650ad22df452743038012533c580861f0c3a0c0c24f921b0dba0cdc9a34333847a0862181c00903cb285c84a407b80122c0415c805900f60c7c9e3851314ae521c4d741e189be367a03dc05900122c0415c82bb050e078426f935f0992018c3488513248201ec513916883c3125415c82bb00ee002430e81e11fc20aec0048287144e1f0c8ae80111c1907865808059000e07143e187c10a26448c180934d22b20acc3c941c38092016403881c283b71f040e241c38092137c0048d9e815711845bc40a9960a2c2c4ad852f09762bfa024c049056e0ae4054946f00b20a1c80a85f3000e12cc6ca40a980120ae402480590036182c27484d309ca33a43ed92b300a2098402c8b0128de292c53f8a7b294221b41148a6f04de09d48b9843f14da29dc22f81c314e901260ed804900b203a2024c0590036303415b82b9015202b41818049015a187c00480af03b6187405594cf045d02ae05680ab056e187c30e805900361bcc1cc83330a160d6c10283bb0e624e441ee4049815a187c0048059003602bc0558049056e) (ReplayFast.packedGroup 6 0x33a43ed805900360d2c1a889b702c205944cb807f00f636ac1cb803880f752d403d85350d7a37b46ca4109832229ba036c06d00064152036c02d000633a4036800700b2006c27284e902c601442698009012a02a4024860b0d260a1c0b08165132e01fc67f94b500f614d48c391191ce63d646a7911b222e232c4638c8518261d1c370890d116e18c4317881309d6242444f8703094d02a63e181c50f8600b4036835107fd025601680590506000c0248289057901ee01c81bc805b000c004805900f6071458087c3012a00b42f480a920d24d4c51392cd297102a66ca9068805b01ec04a841d038a1eec0ed80070c3e1874001800900b2006c14380a902620514016946b09223a34713402d81520024001807b050e187430f800703b607143dd809502622c0420e8145021211ac88180a90386172430f861d00b201ec14380090006001c0ed81c50f7602540988145299e305c349802d16b2381401d8135052e39d20e1c0090006441a0a2c0112242441c008946b00b2006c34985c904aa205c473918d0cb218b42dc90e30d26172412a881710860c8417288e72312206c3f2805908d6440c09a814513522d6474c802d13aa51520a2ce751c4213448124131883a2c04349846f0212004488385c921c6463431888ed2e0e2074a558d708213016400d914f0502147407b40a980063d2a04ac003050e44d4424408986a6025203dc003202901b6036800300920af2036c06d0006012430f80090c3a0a1c02c801b008650c48138f6d1fca402c03d85950c5a18c431985b9201e3e848bd808900422beca2a8395066e3f5c1b395c110420ca2044c04314aa04547eb84ed203d01ee349902718be3c3a036c0030092187c004828700b2006c34990271e1e317c31686310c66403c7d080b7057a010c36286ed00d2045202fd35f0579015653f8a6f032229ea001c003226a00240548f510112017c03d8003226a02a45b680550c3e187402c801b0d2601b464b40558012000c89a80a91ea21a4c0048003226a017c05480550e7e0424019918b10ee239c4c48f5282130424349800900f6000c89a805f0152015439f8d8d13122394475889f10f6462c8bc80051ad213242898d8509ee5112084c693001201ec001913500be02a402a81db1af23c5478b8033131246142a340558152000c89a80551e9902a6b85805f8006002402f90ba8113000c03d808880bf000c03d805f0113070c00a405f8152187c30e80030012015423f921b0112017c0ed8ca309e502a60048003226a022439f805500f60a1c34980a911da20740848f328153462432d8fb90e9a3ed2044c0550006002424484c709c2000c89a8693050e01ec02a80a901123ccc2e481091026205c44f88e72312196c32c8fb51f623a542ca812f142214cc8b640a980aa000c89a807b0c3e1874143805900361a4c26384e101521724084881711ce1964036c62d00d9042612a94ab006235aa054cf391afa3a1c7938f35005e1d4c0e6812f0cb6514447540898152016493480ad00aa000c89a807b050e131c044873d0c9628ac79c8d7d1d0e3c6c79a8f310316145c56940a980b249a402a8003226a1a4c4098817113e239c26380890c5a192c32c858d0b923ce47438f3517ce3cc2044c61f00b2187400d806d8de616e202fc055000644d403d861f0c3a0a1c34990031e0e36942e4803100da0224b8382550c66205c7ce88e70cb61d4c7f7805924d23a8c78385c92006006c3498813102e049444f88e70152195426383491ffe3f4c7508c450a66017a054cea30b2a18b42dc940b0da21b3c1ca8fd31d420cb2044cf070d2604d4803406d80060154004848880ab000c89a806d1e6601b426d800300f60154035c031167901560368055038a1f040048003226a136439f84c309b60a1c34982551026205c44f88e700d6433477290c1025e144c27b95db095501ae03d800309b6130c26c8055038a1f040368287001244d439f82551026227c044806b083e3b2414382551026227c40c860b0b4242ca044cd6b1b920c0c6e6406d850e33e402a8009000644d426c873f09b601ec1438693084a3d4464e8f4300da02245618efe8113462c239887d2abe2114190406b80aa0024001913509b21cfc26184db00f60a1c3498dd119f242f42128dc71d9242cc12a8917102e020c0444055800601ec57585590c3a0024001806b226a01ec30f80a90a26156c02a405fa2da017c783405580b2130ca67956d00d61a0c8ae87c312d213dc26c84db050e006c11e805509320d8c1ee839502123c0467c929e82130e9419b822e80ab453c10c847308ba01542dc8def028a391a054c00300f64d9400a406b8a123c8a001c0030d06137c02c801b00d601342379631098a593c106903501520e64b1f40a980d60134001805908de5b540048b010d06187414681d080d701ac00140898612210c191400389ae022400184df00f602a426e84c51bbe11bc3498edf21f6443c83590e5005e04bc2e2818b0c62196451d81568153135c001807b021202a46ef410980f6000c26b8b7d0012121430f828700b2006c34984c5056e137431b81f302121f0492085850a363684527410996022df4143869303e60424289805918ba143c52782052721042602c801b17fa293c3e19679068a26dc12540a980f6000c26b800901122df424282870d26))))) (q (q (q (ReplayFast.packedGroup 6 0x1f940828ee50396031c0068152820b093c88a8e6b116200dc889825727f61224077c4df2b6903a62ea92b10022000c07b9644818b0f9c1824087ab3a021c2b4807e810f138c26586a0810b17ec03c4081847e235a03cc5af000649aa024c081010a29a40ef8b5b045a012434993550f5e530c04380072bf6231c42e8079261219e4b378b6116a224e403f83e10e5a0f0c9638697033e12a437e83da80f30124040808514d2077c5ad95fb1196243442a88d3118e08b434993550f5e530c1728b4f07c61c143a18abd018a212c9d993b11f6e05bc34c860d00f20414135809d07b604a4222882507364b42042c0490d260204a6182e526aa077c043831914f60c6408489430f5e4c2433c966f150229c4a59807f033e461c68487c512ee231c37086e30d2e0214257408183be0124043823707fa4e3c0db955301020c345c88615071e2e4c4dc8b8d077a0f541e4807f17062cdc0cf89770a6a34242e282ab1a1d021614c8c10810301240db9553010e08dc8dc878d07fa0ef49c781df13422d7c5ad8b4d16c208a41ea83c900fe2d44077819f206e24dc3968b4f05aa231c0ff84a88093021c92080250092021c5ae92f72de62672024d309010d009604380490792021c02480851afe278401291db17b601fc5f08081173e1c141c28b4b284902164f08049004a02145f18be101022e7c1c283250c522d2c148826103b902164f08049004a02045cf808723b62f6c5f096e326060c9456b911f0321020604386790091009604396fd010e01640408ad914962b5433c80251591020604387c300b2001c0428a7f17ba0c2c040867907922e441a08ba12d6205bc35b85fd184e0b5c9108279258231ac4364085810e01640428a7b0cf20422042c081071e024c6da4049809201fcb3780868093070c0428049037e001ca6194952c7e4db43404049810e1f0c024823b25ba11f41764049817606fc0d7821d010e024c3e180e9000e4d740868a7f14f606441c787b114de18648b28a77063e1c4c8dc8dbb0a0a0122086c7c3037e02ec003830b03e608ac5ee8bc3171a0e3c0719495021a58fc3f58885112e5442115c22b03fe038c5e3838f272908ae10e810d0fda23342bd930910d906be0438ad914964e2c10f924115aa1ec41158acf01c64f04466935d113102160e181df035e2b645258acb15aa4e2c3d8822b159e4f0446588c7110a22dc56a8a4b15b24d7404280250c32495c20f8ac915a24d5c62e94f9094a2b4c2989590845708ac3be41f3a2ba4d1c327866b166d06be0e181f303be021c0498007045e0e3c1328a7114f6067c3d881af2cf24c241de8a81126e14d43e2872d12ee231caa4864f006a2174b3383a119ce09a49ae8db284cb077c117838f0102024c0d7957519ce2d946d985d7112d08be04387c314fe2ebc5ee830b172246e41039253059230449848be483e707cc56b422b883e02120f9c1c314fa4d541c7809318e9070e02c81c317b6077e9208086838701645d6819f010e143405d938f17c60f0c4bb41b78806021e0db8059038607cc6218b7503be09ec043906d0b12089602c82030462421c7e789c4810f07cc0ef81c30716021c8f38b53036e01640e180931886537c73e807f227a0efc5354087836e01640f9838b03860bd4a8282290c2a394c4658829110a07cc0db8b7504c2021ca889437056107ce0db8059159a2af418b8ad683bf06dc02c81c305ea2dd413081df2a0a3cf4a9141df96ba2e7c4938be0838706dc04980592376310a0deca790a5e1d6a0dbc09726ba0e2c6da41af850e00548f28d9282fb1ad40db92e50b720b649764111978e2b3c1c68bb2821705f40de82650d66042c18f918304ee2bba085c10b02fa07143e0851325ee042c0be81bd04ca077c0fb80592b6633fa085d2f700b23654088817d037a09940fb822f18620384085411184560894566410b84ca05f40de96a7278e08bc0e1864f00b24bdc6ca815d035e006c0f980bb02224d2c1c68acb15b620ac361872d0216219c96c8077095214b416282c7035209dc12d825d15a611d4893411183e602ec117815d25ee01646ca8bbf25321e9c08883f283e74bdc144929907e607cc1de95bc83e7057497b8bbf035e2e9439681c30c9e09940be80590036491c29686630cd205940f94289837a25e4b5381df04ca057497b81af038608bc93e864f00b236541c68acb15b620ac361872d10ce4b64254852d03524c7456987dd291508be0e1864f00b24bdc6ca817d037a09940ae81af03ee006c56c8be5177a2e445d7882d044a1eb41fb80e10e5a219c96c852d2d4e25e425481a917ae4a540b286630cd211d40f9d477151907963f78790835f09940de81af2ae256b20d7c1af04ca077c0be83cf2b5a3be4b70863f04ee2b120efc26502fa06f402c81df06ae0d3c163816326bd077e0de86b302fa06f40ef82bf04ee1bcc51741df83be06f49e787110e1a28ba0efc17d069a096c1a983771062033c0ef41d1857e310416341c38d6606f6001817da5ee0e2a0b1c27502f905169c283cf0b6504d6a4681768263000493f40a9a0320abc6d44095853a4f7203dcfe11b523a947fe865d202501b621082cf088d01261039151254100e60018b06805b018c25140098006016421483b2800702a404a8003005a012430f800900b2006c03691350bd2014c26984e509d2) (q (ReplayFast.packedGroup 6 0x9ac80c403d9ffa080475280e9203200f414280ca84030a240a390190516407426484df20263ff47f0827b0e3246447b58cd904010a2e26e8ffd06ae09ea144c043012201a404984df1ffa0a2415d8ab48513024c1438dfc84f7105c1508e0c84f338341508adf0d0106ee2eb80e915d609e42eb85fb037601ec8a141bb8a0232fc8cd9423086a119c0dd4279a02a2bac38b826d8bf655b2100c34b1fa902a67fe8da90c1600cc7f080a901973ff430582791d4a3fcc55a827b203a3f847068719048e093c022809304023dac077826d1fe201a404988032cb2032c4be87450ce1032e4f8823129b2032c115427b8c1609e47528ff31fc23834127834d012608040778f6a84f3182c7f9901504f2138480e42798126182c7fe8fe10e322ad413c8f0b04020d2c7b58fd506ce20cc264901284f33f84305824f04ae0f7c40c85bb11de1794809426d95c60d147ea426581d22baa03dc0e9029a01ec7858aeb039b175c0b9c5fb010103a6a4682851c1901b67ea812d050e36a40c580e91e1601b47fe85cf22d501b60778f6b01d20b1c2fe85d500d903a60778f6b056e3fcc80c8da9029a110c804901509ba16ec07440ef9faa04b4143836702e636a4017818b01dd05ce7ea836704c204b414381cd057e3c2c01d8c5b203a05cc26e901482e70d9c7fe81731026207c09295c1065640248098adf202907367ea82bb203207345718353203907360a6835d202a182c13082c5057e13647f082bb20320ad47b58fd504da405c0a683531fe20734132815d00fd09961a98ff1056a09e477c837304ca5b5c35a42799fc201fcb378a2684db2b8c80e426b898a135c26e9013202e407435f8c3711fa241444f87f717ce37c4806846f1c5509a6365877484cb0ffc1fe878d157d090656c8bbd17c22e843538b90847b0d849ac423b8ba20202117cbdb177645545f1422b931e045c2924209808a5aba0ffc82f290d05de0bb960c83e71bfc39386e10f4e0f6ca6041df8bfa02020eec03f16d9071e01e803b2a55070e29e836a836f16942ce8080835f08a43d8857b119622bc27f87fd0e064a74221956e83232b5c5258ac70fc22b520bbd0610c51054e6188b90828338f471c8e4101f6383a094c78b0b0904362cb80ff0dee224434e911501f643fa07fd013203a3c2c07d8ea481d33a947f090191b5240741759012818f1d34460828b0a75023e1188a188103189c036c0030c4100860368021001a000c1b0804908ee137c047406d818e0034010869300064ac48f2804926ba36c46d78d791b4635644d3923c804318a406380030baa18842fe80e90042014c15e402180064c842ea86210bfa00340638cef2d3217ec2fc80e90042265c00d8e27082e182c04084df09a6141ca378a7514da29f453b867501d601b2040c00d2b7a01fc21884d713590086ade801b004e00840b0835d02920cd40a087990102043407f852502c256f403f812923b642c44d6412998b208f42a683a28103126c040846b074613bc3a58f1281d3006c023849101d1043604d899702c20cd41ae40c7801a180a040d3770fcd0036237800d0102031600180c6813f50f415e408188de1754926809e801b004406285d5001a000caf3400d8022031400685d508f611bc23c862716ca179c0248177098a0202081c5c50dce1ba43a686bf21f502067799017201a406c0409012818f175499092970c41031602685e9048e031c006847b0baa11bc23c860b23ca0adc00180c506a20d1408680072d32188467785e706e2306c0c8815302520f5c1e880990136316408180cd00c2168a0c8cee320de378c7c89041005e0d9c0c5812d01dd054e2e2874d21ca3b7c7c68ddf207a41ac2058631005e090409686c10316493a094cbe517922f8c5d18adb070e2cc433d906917a214445ef410da02e36a4752901b1fc23f543a6818b005e171a082c6b510ca424a081d3530ffd03168f28003056e01342f4824708f6175423c93212d32188467785fb0bf203140b08283134a033490a8a0e818b1dec123835d018a033406a92152cb22da4a70802b066a1ad45139048818b040c89480c51261040e1ae830102063164b3783ff07fa0db47e3878b040a0ee4a0f41038ef636a475283971fc2062c56d40c7850e479414392b10d01027e25a849a801b11ec2378479013e43ac88a910f1ea600342699101018e379401885c9230250e44098753113e426468b83472085031e0268011105e1bea006c09f1ea611ec88a85c908de43ac3188479221e175402680bb1dca031c01d83bd23023134a1c907106be204c40d87a910fe1fdc0068de50022122c1d68c67220100362e482a3031645ac0aa800d038e23c422b40c788f6445404f8f531dca00ec84c847908de443ca3f90ea813f11ec2f48de5203a41c4154809f1dca00bc0c580c7068a1d9c8218f93025a0d9c077d3d1103e04942c99368818f027c2f4847920e2407484c83f11bca3b940c5910f039a082204fd115203a41c4141835108f2596484c910f0ef60fc43a98bbe8017093c458800b19f242f2005c24f116239ac01b911304ae445440b88e70b7a43ac9fd881b0fca204c40f8d4508d6443c082810d008e03bc77281cb1352031c08081030016027c04881a700ce09b47c9410da22a444c34e86b31fee047c53e41059cd6443c1278037222622c412b881b0fee) (ReplayFast.packedGroup 6 0x190400385dd0e4a042c5138d951836202c47d82b504ee264c0be8f9e83af0a0c2ee834b009e1c940fd866303ad07ee003804f03e731640b0895c83af02e451341d381c21f84afd860b118e20ec20982c2837719dc3f487ef107623e417986a904c219ca0dac003058d06565408adb17c6431c5f2417b82f600fc01b8e4c82f71b6479941438e42521a09cc1f311a9030608082e30181046e02c8be081ff15c4a768c3500b22eea07bc2432781021e5f09501177a021ca9940f1973a411c5cb4085810a29ba077c0e91e0a3bac79e808481d3502456b40a9810e4af400396a10092074c0749227010e02a4139927f0262016403c95ed036e17542ac954107a2121a074c087271e02a402480072d4209cc138927f01e2074c0988a2720d23da426b84dd02465504576820507a2287c6008cf08153021c0ae80a9000e5a84130804903a6016403b938f139a289c074816f032a1fec42993b117c20e745ee40e995b21e5c56a95211599021e201808701de001c02481d3281e02a4b50827104c203c44f691bb00b241a4289817b00fe08bc0ba8be51dea2ef2043c0072d4201248c880ef03a6503c054927f01e204c417280f701d2454c04340e980ee503c02c903f13964162043c9ed0092263c1728007026203c4b508261015203bc0e9940f232203dc0a3827124fe01640808287047203a429281432afa2eec5f18be10642089c4998087107e0f043a787291d5d03de0a3810100920a1c83d8f210b92094c40b88432afa0c82077c0070092074c098805915ae03bc0a38403144e55f2077c403023e02ec0548ad90e0a016456b800724fe0b2402496a104e2098407881d313da289c07783ed15a24efc429890b12e103be5668adb00fe0df43518f8310d621bc4338855100e21749df836f25be2b440fd8acb03ae4ef42998ad50d122b4a074c1390526263c08d40a98092001c0e98ba10806001c02481d300b22e7c564813128da02a40a3957c8153001c02481d315922e5c113946d13da02a4a83886f119e25b4a9640a98092001c0e98ba1000e01240e996a104e649fc0788131015203a4a6e807e81d305341de81bf078a0efc5d18b950df24a442a2835d19520ebc7b840a9800e01240e98059173e184c56483f10f6e089cb50827101e227745cc817b00fe46ec003804903a601645cf8131173a45545d18613208e12fc1de86df0ef63acc26d906881131ecc3d78bba810f4ec4429890b02ea10145dd4085972e0c6c5cf4023849a03ba00ac0892122131400a91db07fe521c289878d0d21005684884df01d2137426b84c5010e0214008909109ba022407486b3002a45ec26f936d07ce0d8c8c880228113424426e84df0112045c3ce8119012603342114089a122131426b84df09ba03a4043cebd2132390c2189097211e424c3a685c51a2102163928087010a022407f841b008e11bc23c87cf105e02a427784b9096203dc76240a988de20bc3cd804709a625ac054813d0bfe100207fc089010a021c0238725098a106c237896b105e024c04880ef823203341154089810e011c237882f2c81021604380470e4a137427484d10bbe11bc417808501121034a1880a91a0a0242054c263019a155a044c4d10e4a021c2ef846f008e138c41781b509ba03fc27480e90bd21acc82f90930e4a4a44379867d0f9e0f9c8a7408781de021c27184dd09d20222043c04701d203bc2f485e30d664644392909109be42fcace808708be117422d8b690152490482f84928153131426b80e92a8217a43599191012617a4074828720be19f484f90a31f02426c38c80a881ff15345fd85810afe3a34103961e81df424426f84dd06c50316062809281d311dc23d909109be0842065cbfb290d031e024805081531afc2f688e2810b2d2424e86cf0da2444203dc75f089d01b624a8628805b01a40164051802a405201ec5d500a2051c17b4015802a13140364015810a01ec7528015007a02a480c8003056e3dac7f081bb01dd021603684c501fd01ee264806c802b01ec75284df002a03fa03dc03d1b5201ec0c58fe080f700f4036807b098a3fca03dc07b00da00f46d4802f010a1fd40ab812d1faa1b6c1268127018e01b401e84c515d5031e2fd850127de16e4260965d08ce0a0203dc07b00da031c2628278818f00f46d49009088640642ea8aea810b01ec0368085098e4072042cf0b103200f4340844e80f701b4262801580da00f4054901915d6175c2dd801527dd01b601e807b203a137404285e1015240642cc803d00f640742708ea51fc2137404280a920320adc00181bb00d9021601e8da900f640742708ea5005e137404290191676032a042c07b203a1374042826480f700f46d480c700f60804785407ba02600f46d4826b1ffa02a4019901900f63a9426d86bf0dbe0d440748ff084d7404c35f803d1b52137c26b8ea5202e00bc0978fe103161a1c0ab85170fee4034482846d12b2406a063d0130d7e204c40c889f04d6137c26b8ea5202e04bc5f384ab201a13dc237846d1c56031c80d426b903621ec01e8da91ffa00cc2a342018a423f8207fc03d0d023832074d01d1ffa172c75684fb0a8d00f6100803d09ba03a413592b1050e135c26280ff202d09ae01e84dd203a03a478585cd04023a947f0901912ce1c6440c88ef1a9a131480940e9807a3f841008ea50bd2))) (q (ReplayFast.packedGroup 6 0x231c42e88cb121a21543fe87ab004a2e7c9d885f50e0a5b1c130860b00ee59ec1628b5c804b07c48c1401380262f6c288960480272f8403f89cb043a13dc00c8025173e016c3fe955d119a234c3f68871235e2eec33c813b271e2eb45ea8a7d00264ae404181130392497202dc01910d6232c8d782f1177604ec5ea40258df200641c380f700b60e1c3fe88550d3e3edc0a6832506ba0f5c07f401981ba00945ed804924820064076902901ea3162076c02517b603749208be117762b5c1c6801901da2f3438181710112046c09581250f2a421c6ce89c481db49040248efd0302316411c80ed0fae048200cc02517b6012492081b104b607ac62c801905d22f3200cc0490362096c4f08019004a2f6c92081eb18b2263c163860b254e2f145f08bbb15ae0e340448d9a83d72f840128bdb01ba01249208bbb15ae0e34113808903ee3bf4137860b179a272415e41b197c200945ed80dd009249045dd8ad7071a27844dd90450dfa1e545e6811b14fa40a462c94e301fa2f1208dc02517b649045f08bbb15ae0e345e681710112049409583bd210e1be47ef40dd95ae046c5cf802517b649045dd837f00fe03745e6851120d103760128bdb24822eec1108be10aba2f8c95e8bbb0f660dfc53e8c5922c2538c39480dd1789046e5cf811b17c21c140128bdb15ae05bc9208bbb06fe41a4288812b82ba2f8c0128bdb15ae1eb411a8bcd024a15440b2812b05190496113802517b60fd492c886b00ee22bc95394f11789046e0128bdb248231645dd8b9f15ae0dfc113815d17c61eb411a800717c215440b2812b175a0a341fa893310ce098442e8f130d560b240f58c01254a19242948bd4804b2f84012807f2cde07f45dd4025836229f40548b8f15ae088c012822507de046cb2c938f06462f8c41f91870a6a049446588c71192215442e91c107922eb496f81831a124dec173814f27624c32112c1b114fa02a45dd822517c107c6192832f26f62eb20d8cad704a214d42988be317aa09ac5dd81f1036109ae128853526122f8a128c25104d62eec5f083bd13c6277c1fe83ff2626080c3c6878b17c62fc45d68d2b076e2e7c192885884d70fc40d84251820206fc02489e313be2f8452488d310e209ac5dd930917c62fc45d686790cf62e7a112c3ef036231641c6826283fb3df40d841f18a862f8439a83ef00920e341c08263173e316437c902904a24cec99484530ee506c61f78145036201fc2988bd503e207f45d889c5208d07c60a283ef036201fc2988bd50a5a31641318ef1077a217c14641b18a5a15c40ae8be30a5e2f540d8822518b207c41de8ec0844b05745f18049015229f40fe8efd173e2b5c041954483fb2f346db928b20ba10845e2414587de278444e8ea92a1a012446583bd051a1ff41488b9f280a0cbc77c8bcd02c609bc62c8263044a07f40a6835904b63b547e78145210d0a4656b889d009219ec5f0428d87de27145d6815d07822f8a145d5310125041670b8e7b1c0e39b4152807a819f0a34145804b00b21acc96b89790d6e068c3e087bb26ea033c06c8fc71e5a11f41dc93450209033e028828b0d6647f402c801b2d4e012c14681a3019e26ec23e84750d6e1f0496b8059296a33fc4bc92950f76042c13d83c7171641ac33d852f17450676145819c851b0a2c0ce91310517000c8e442899ff6596404342818e323d4a074c26301d109a63b2826884f7098c90141fb8f860a52077c79503f5005e00b80ee84f300c414f406b807e01aa135c227096d099602386fa84c702a43ff4025850e00920e1c5110385093637983fa8497092418a4243809234d2120c3ef0e0d07ae1fc81ea845f02a418e42018d3614da0fdc78d085502e633688828087010c1a8809326be019c1ef80031011010e021822b03f5010e9af804306ae024c12e80710172137c03484db1d62329c1ab809305760974620801b21061ef41004043988202e4264804307be4d7c24885d1081e592c26d84e1067a0d6c348922f1fbe144a05ccc41012659e400184df057e0a0c05c8009156908ae003805083f707ec9af42018f1a1324aea935e83f745ec7b392a883e70cbc1b941d79d160a9477041bd89b2058614795df0ddd04ee39a854501cd03063f180c081e302b48b340ef804e02b4717404f81de03c47c4804e81e303bcaef828f18b2059c0788a0502c22552078c0ef051e3164024800702ce0d6c09e895d12aa265c8148271073d03be0778c59000e48cc33685f1009103be0248c59035609bc13083d9009e00a4077950081730d2c2ee804f027602a43ff805919820d5c32780b90c8219bc0ae8559067a4af45bf837701e102e6392804f01723302078c657144e090433d8b9f172e41cc078417d823e529c7cd40b9823e26340458c0c809f001c02781f31982001c12585dd0e4a330400186630696013c0de82830172001c92d817d029a1e940eb920319fe07eca5a41d7800e080466041bd82fa001c66085dd0696013c39281d7000619ac92d824b2d4e25e43d283b5037a0806180915104e203d460641bd850605349018cff296a0804231822b150229c40de8a72845731d403b93008403480c1a5804f029a20c40fdd3cb0211075e320800718b202cc789866f24a2257410680f504e615644ca8469027e149a0bec28319820d2c02781d702fa31649948a2682fb) (q (ReplayFast.packedGroup 6 0x51c2e980790bfa180c06695ed06ae0d3490a8e7d29c2273c263814a82e7371c0c58ec882e3175c13e41618e0a0e1c38e41459e9e444c87e80fb221504ee6aa8d5f1ace03ec6ab413388da49443218dc2826310e4012412b81f63982092c1071ba6376c10a8d6e82373cdc1ee40f78baa05ca076ced11dc2110c6b740c9a612049407b84fd005a1a0c259402d89fa03b409280f7023653cc3378641005a236c0648a570122011c24041258b56169c2cd95df06c21f0c4fb40f789fa08ec07b846d0b6903de11d8c9301da0324327812501ee11ec02384e909a204ac028821103f615b41a4824d01fd04aeb2c823706923b6207bc23b01da0324092864f0256004c07b965906a6261c1c4412b8e92120207bc0ed019203dc0f18480819311dc0644125824a161c076811b29a6324c327812b1ec6080c10683fd2722309407f8050825745ec095806701224d7c02384f482570a1c15f81ab2cde4aa44328fcb21e2408c86d842d1f290496649811b01da161c32780592cb24e3c046808b2bbe19bc1de8641024a11dcada912717ca2f745eb93a315b1049602c95df29e619bc32088db0b69046e076859b0bb617642e886690cda032408d95090f1e16d4589847511b5046e2c390150b6a0064ada8ffb17ca2f7424f928b268e1ea4226847517ae0f2c395851f00fd03b6076811b0f861efcaef823b26b103b623d8477102a03b409283fd2626081c028866f2bbe0a3c5498211036e0a2427495b4824b03b409288152dc904960db82ff06a60d44ada935315b1046e8dc820702360ffc40a823d101219bc17f87710ede0d4427a411b8b4a190431e81b7229e16d2064c559019211c423e80ed2bbe08ec08d81250b6a127c80a95b51ff5049611d94a716fe08dc2b785b48237577c07b823b0b6217641a484cd0ada53cc08d94a716fe14340a58f9a823716d43aa802d014e200a07bc23b1f1e16d2064c4e70ab2133c238847d01920d84b2540c9819203b60fd80508193577c2d880c900025424b2c811f294e2dfc91f82370a1a05f43c683510f720f4c4ab9580819328242da8f8f0eaa0d4474183df058d029600180c92c95009607680a50226009422a878d21164b345134025956a044c845810b0226001c35b87bb1b8a556401280410d6631f40218b730c9e03b414380a50256046c03f8169296a07240e58fbb1f8a02841ee839501ee04cc0e08813229a049416694bd150104ae0ed80ec8227044c0904125a48e1f1431c82d2824302940128c591569044e08980ed211609bc0528a2682370104892411382260afc07641139b8a2ad48c88045000e037206cc6750f6a4d6a052c0ed1b8a5564012804124820464052878d050e422c248917b0a26036426c958d0a9e42940bf89cf026623cc08986bb14250366aac80251b8a12440208119014a1efc06c8211156a0104244864f16e6009400d80f701fe058414790d511e504660218d9e814b0ffc052835101ee2dca052cdc52372081c012917b07fe2ad406c82870266001c1e4811301ce029407f8d2722a1044e67c90b881b31f0c0e28ab48083044c0128dc522f6010406c8ab5000e12440f189f523f63162089cdc5004a033c3b640f7956a37148459191008a009404b809100ca001c1a98f67214a0d141b98a5301ee193c07f84b3144d03fe0098c59261259bc1e492411eea01fc59b90790f8a0da207bc6b30026123cab34025956a00940039647015203346e28119022e024c04695592116324c07f80f7144d03fe04992412a12144c3c68196804b00946e28093050e0404089800101fd044e08d82fb0225046e6e28093050e040407f4113890622e405b894081ff04cc20a8fbb0dea449207bc05904c6054c00c8311208a2ef45d99261176903b60498dc4804b00946e2919101da3714a0381790e1503b6012908b2482289a012d5590a26422c6e28ab501262dfc0128c93011a022c00380f701da42c4ac6850f1356131c2648a27011e084405c89b081ef024c0468b7f0a26464418f8a272a120e0c4d540ed8f1a1e543cd871302620612012d55916fe422c24492eb2b1a1e34012400b9ea6002c02840e78d3a006202dcbbd02a60fc402d40ddad4222aa06bc5fb0475016e33b8918804b5424513401381ce2f8c0128bdb17c21ec40098bcd0e062b5c11489df00b62eec06b852d0ab6150cae8807f17aa232c463872b03420be43fe88af121a22dc27f928f11522e7c33c8bad1a121f1425785ef1e81035e06e805b1776039c5f1802517b62f843d88013179a1c0c56b817113c20e1c1c78b9f16ba19e447b8bad171e0f8406b807f126e14d40cf88c7226e217425782ef25bd035e51c91f907aa035c0d6917481cf2f8456b89e10ab2016c5dd80dd070e0e3c5cf8b5d07ae039c94891ad23ae1ccc336820513ad03765f08ad7004a2f6c00981af1799016e5f08ad700262f3400c8ca4804b2b5c0098bcd003249045dd8ca517c1004e56b8013004a59bc5dd4025804a2f6c5f080191d71009600985510a225222009c07f043a004c5f180251776421c06e8b9f06fe03dc5ed80ed00b503de29a814481db0064973886f111225cc2998c9f251e02ec0a2864f089a297c5ed40dd97c2004c5f1807f003200945dd92e710de233c49b838d17b614440e1917310d22f5202dc1c317a90096920801317c62f6c03f8be1126e) (ReplayFast.packedGroup 6 0x10b4a0b8928816b001c96b8152815b014402480c121760afc12d82c5000e0004b5286430356083cb798979016a596c7698cfe8157000c15d85d7016e02b405588b90c0642ec3378559035600da05bd0531f0a01440038faf06020b9c563817306ae0d448408027189d02ae06082bb1b8e0adc3278051015a393405b908101560d4476440ad85760adc001804b015a032c16d80dd2cde3c64b3940dda0a6014462c921503e6289a065d05300a2001cb508931050659bc062c17301d10306327805121721acc07340b78906285c60080b7000e0ef49a6830509f203e4b2b8335139d02ae0a68051020e02ec03b811f20a605cc525408781524222032c0590025015e02891e50bd2014c123806500b2022c009815f00ae131426f84d7010e4904a849659261208dc3c5834513fe3b64432847b0cfd021e2f1820900ca015c26b84df048e057c03f8059002617a402980ab01320764043878d0c26030423d80cd2afa193451340c196fe2bd41458a268157144c18f8a27055a11ecabe4057848e178c032815f00b2004c8f28209000e5a8404585e9019641a46a9864f08da032446d8263139a195c02b805a80cb02ac00385e3041247942f48053076645ec06e806501824904259894d015d030613d8c5919fe5a9c834828b28d902ae74680070bc608248f285e900ee014ca4380dd09be135c03280ab18b2076c99a91228157001c92084b3261259bc0098f7500fe312483c85350422442c07380fe814759bc03f40578452184c6e5893b0675011e9c780a900b204045f28b9115b22f74aad88cb118e0e24b379673110a2174073807f175e4b7c225879f05964c9201bd375246100d623680e309be131401a80c10156031401b8105008e3acc77085cd04aa20644778c370d7e3b6a023c0e3018a041426f84c5006a11b406080ab0146102c0238477089e206c3fb87e500ae43ec4a881010285015e227881911de204c01b823f0d7e03ec09787c900ae0244080800112923e9c61b8fcc820b137c262803508da030405584771dca443c10a9100818b00d426f84c508da030405584df1d1611dc7a684c5042a3d22055c47708f6031470c8e0f1bee2ddc70b8e1d1c2a16fc6a686bf0155031623b847b018a39ec7728e411ce239fc28b812f0b86259c8b688130cce21fc44f8015285e345c71190430002190c1d2917b05c1031623b847b0b9a03147048eb31c0e380c38c86bf0a2e353447e8907113e2074256800504ad03162e6847708f605040628e770e320412062c47b025503060628010806b131426f847708da11ec01a8e5f1cba384472d80fb1bfd00d626284df08ee11b401a80c103fe0042060cf4301823b5c2e6844f103223bc08490ed20ca45fc879410981f64382060cee521ea43dc75390ee806b0004080803512923efa01ace891e8e3d1401a81cb025e0302071c47708da11ec07184df2242042409485cd04aa206c09d91210b9a095440d87e5075231cc5be81cb1add04ee6ea88411ad904a623b846d1bea3b945068dd88213137c071847708da36046b48d89042a13146c240e389be11ec23b8d61098a04ea06dc1451dc101d609e8a550c02308202fc2a519f1007e01383630c52009c8ed9659003e421447b82712d32059c1cf401f86c6007c02f96e100e9017e90280af00a1007e0db82df003e017c3144027a3b6523415385d707fe4c4c1fe9659210a1e341028379004e472c0db80810042286c2fd8195015e0e5cac6939e815f004c83c8ffb078e0c4c563867b170101d60db82dc804f0ff410183ff0f160a9c842965923f64c4c2eb802707723b9c4988a170042120a013c2a707fe1e341fe820506f20d7401396990685009e0db835d0672009c15383ff0f1a0ff4102837900ea096ca11820723b652342eb87250b7200842d184f080eb175c3118e2904bd01b6105820d00e9005e26384dd00da000c2db80a50ba601e40db941909b217f405780db26ee122423f801708d2038c505830681c7083410381290a4d036e02880db029601b40018c5881b74904057c06d0006052c02880db015e3fea06dc079098e01b400185b70bfa052c00d85d3283206dc07140af8a2602bc3d8860b029601b400185b7274e042400981910fc245845c040af815e174c0368003283206dc26385b70296006c06d8a970a26580c81c40db80f217f403680030296006c2e99419036e131c2db80db01c705fc18240db8c1601b400185b701b62fd40708513160606149d39161180d036e036800300a2182c2db87af0626144c57093a722c22fa2057c06d000616dc03c80a50296006c26c84c709ba122c23f81b7091202bc23494f9279a113402885fd2d32174c36f860b032e068406d81a72072084c95d858e81b7036c07180eb067e2a0a0d3c60b0dbe052c0368003014a136426e848b08fe11342db81b7091202bc23494f900a2065c0d081a9034e061438d89111166226c9579293183906a66038a87180a1ebc937955727ad069e3828b9c83431ec40d08ac10f0e4d6a0d0c1a7034200620d3c70514dd06863d8871b0c3624440fc8ecc832f2f7453f80d917c1061603c85f900da000c2db814b09b2174ca0c80a50f0628fc9c387af0f620f3458b8aa3181e307c0d4851316064e9c0d38c0682ff084c81c851282fb071c743406d80da174c26e85988297016431480590b6e)))) (q (q (ReplayFast.packedGroup 6 0x28633b8311190d02561f981530cee2bdc6e5805a811308bc5cb40879a9a229c2c5406f868a47da01ec7b701122ef200ac03d001e00dc26f84e9002a021cada806f16be015c162408789d2008203cc0510d3a31da00ac4e9010e139403c8b5f00ea0b1c0b28067002a521cb2c8ad912fa4874834940f067a3672043c4e900f21394848910920d2440c3a886e7120e218c0438e63039e0b440284087a1860a0c0ce80512cb2021a01ec00f006e00f427484df22121394269910321f21afc03c809508f6441c3728907103a0d4488491070b8a094c7a54095a21243e435f8e6306a2291c7a54079ab6a01d62ea81de80df56d415f8b5e807b003c01b803d06a2014415f804880cb09e4028403d89be0d441aa8347001a00f47c590691bba442481d8f4b1fb20d9c62d813709a643e202ec1d71d6500de14380c6803f028499194a2801f00dc028804900ea007c15a8dc7001e414c003805925ae033c72681071b2900de01b8051009201d400f82b51b8e003c85c80130f2e184c0418a7e806f01440248075003e0ad400780c12176001c08f847511b60dea00fc01f001e014402482c700ea0094018c16700ce09240038607264e534c6f7813d1b9e02a49af401f80a2007c03f800f018242e403a80310d4642ec82982490092289c137827704f642d401b805b00ca33fa01bd05323d60e3437c85d9098e13643798bbf0b7242dcb1e8533176d00c6018801f001e030485d90b900ea09249c8924107fa46e43b4828f2bbe032401b91eb0bb21364263963b216e2de44324037801e030485d803100a201249c883fd23721da406495df051e0fbc85c90531e663b244b3881910b601d4163806704920a1c1c9838906ca295c248841111e500c600790b9018242ec8298f331d92259c40c885b1026227c03a805100920b1c033801f00fe0a1c003803107de4b5c11b803707260d9452b8491216a39340e590b70d4a1364479403780a2001c0078049018242ec16390b920a63ccc76489671026227c01892d7002608dc920801f00fe47ac01b8b19216a23dc26c8f7520f214d485b4037801e014402480c121760b1c85c90531e663b244b38813113e00c411b9241000e4b5c103801f00fe01d4057930904e645441478a051da632a41874031840e3b24028801f00fe003c06090bb20a601d41248007006209ec012814f0c0e534c99390b5229e13dc2dd90b309561aec35f963b217900c6024826f144d007e829810b2cde057400780c1217601d40288007051e577c0188c59003e013c0f79151140a3e241b1401f80a201d400780c1217659bc018815d2bbe0f3c00f403181524a349b28120803f003c03a80510092316413893470261003e03a805100920adc799805d2176172401b8faf003e414c15c8dc7012a205c473800300262fac0078c59248241e401890b70a6a028a018c051003e0124001800f18b200dc7d78075056e3ccc82982b91b8e025440d87e5006201bc0df91fb280207a4726406f8a5a014402480030026003c00f807518b2490483c82b71e66017485d85c920a60ae46e38095102e239c01b8faf17d6204c8a6807f0446461c46491c100fe552c6e381730316060c85a91f500e23932007c07500a2012415b8f3300ba42ec2e490530572371c04a881711ce00dc7d78beb0e8a206c3f2881310fe45340188d150202180c06a945b00fe01bc23990af1ef2211c65c91ed01d642041ca819f0f3e0f749208ad5031a003a037d0b70e9a02dc85e405d80a201d42fe80490006583201bc01f00a20124001805d0ba2347c2ac803680bb007c50b8483036e44a200fc051009201d415b8f3320a60ae46e3809500060984054826f003e4ddc02e90b5002e42f40528079015601bc7648173122e0acc85940ab9c9a120c08392251dd501e602880750092000c829826f056e3ccc15c8dc7012a017400f8031216a005c05290bb217a4ddc05490b709121d34a1c806f02e601e2052c5d11a3e15645138a350d15025613c85210b9242f405290ba80bb0144003915101ea084c1038faf00ea012415c8dc7003e42a402e840926ee02a417282b71e6600c48298003102620648a688ef108e42d400b90bd00f205cc0b3895d024e04fcb3490b31c9a079c1d390812c9a42da03cc01301d2292c567924101b22b5200fc051000e0254103915100ea0124137827101520ae46e39053000601e40b9806f216a393400b9207020e4d1c52783c9003d01e60288007040e454416480a900ea012415c8dc7056e17f400180e914964904119810715aa01fc726806f26122b6c6088acb00f232a204ac09504da42d204ac051000e02548a88075009209c415c90530006092410c80ab268e3b541d5816707fa0312055d36500e9025603a8051009209c407e920680eb01440248007015a02ac05a8301060a081c10980f901624d34172878500363ccc7c2828700a2414c15e94e921523234412881f109a204c04a8ec902ce01d408a9033151642ca05bc017216902d60288049015a000c00980ab0f0a31649209079057a59bc984807f1eea461c465888500ee182c22540ad9f0a014400390b9015a3ebc18082e7016a016438740b580a23e140568faf05ce001c1808049018242ec15f825d20a60a1c53680b50026316492093092cde41e47ba866f00fe08b429a92e10c821f1446390af112a) (q (ReplayFast.packedGroup 6 0x398c0378017006600bc20b805b1cc601bc71b8e13005e005c02f8e6680df00cc017806f160e0a1c15d8cf91c2501be733802f0066398c20b8e37007e384c02dd191004a01a40288001100500fe0178e6b0b9600fc68d881b103221ec477805b099245e470040339aba00cc71b818b1c0201847098e37005e173c73180171cd6148440c88ef0992016e7358d4d1cc100ce731805b1aba38dc0c58e01005e39ac019802f099239842e58547246a3532030c02f082e491202dcd5d1c6e062c1ab8e00805f398c00a8e4d1c0213747268e6b00b6384c02b8d5d005e38dc26b84c50316399473086870d7e04bc28b81571cb21fdc236890512b239a202dce6b002a380401b8e4d09ae13140958e64808f0004028402f829a3a6c01780571ab900d64e7834502c500263598003806a002402380930006009402cc0570015011e01a800900b20d84aac8057028500d606380030012371423b8009018e000c9c180311b8a11ec0fa846d22723f8c26e8f25006a062c6e98215098a484a01ac03103964e0c6e28155098a1fdc90989050d7e085461b90e68063512c00a80ec805b000c063400980124d9401680c700060b12016c009012601a402c94e926ca0eca004c683001200b404984b3000600c4aff86072ada4c9c8c8805900d24d7c3348663145e1ceca1e8db901fa4d1c9ef83cf21ae0cca005c093050e01dc0054031805a024c001805900d20eca016c0c700060b14063802d0bba4c9c039860700061a0c02c801b006a25e412d8663145e37bc39d8339287a00c49a34035805a031c2ee8009264e140c2dd86070006198c5178979263650f46dc8345268e435cb2d86dc805b06d4063400989fa00b40348059003600240238607006a3a0c236935f2d51011e0238009805a17741048008805b0d8440a82c526b24d9402c801b0266198c016404786c20afa01ac03500e601649af81b4806b181c3348663150a28ba018c24b296d00b63038b39267a4c9a015c35f0056016426e836102860d8417f402b86b215b4aeb84d109ba00ac00d95df083a0324028824d18b100ae23b84dd15e600acaeb85b10192057c2d883bd08f6046c1ee811d138e00dc121402b86b613a41ac40238b9a01ea000c0a90001002e26e80348003000408f8077294e2dfc30180590026002cb2c82372a1249046978b130f4a1e3438580470c264414858936507be0d44037400b8002106413d80590026001c286811f0116023403b86030056195c3da82290016048420f952f01ce008c0168031011e01fc04a82ac806301642ac95df12ea534a016c059002600ac32b87b50002047c03b827b0452180c00581210af6232c3fe8b7f029a063c0c9816f00621f4c044402380b2004c01586570f6a000408f807704f608a4301800b0242107ca9780e72d9e016cabe400b8002008c02c80130056195c3da827b045215ec4658885023e01dc30180ab082e015c26e8015089600d430980e70c221bdc448800b00f6131487f402b8002008c02c8013000e143408f808b294e180c11c9543005610e40778bfd144e55f41f495de8057000408f94070e16008c02c801300ee180c0558121082e015c26e8015006a55f41af8331144d008e13d805900260004301802320d2441476e861301ce062402d402384f6016400980070002047c03b86030202053400a8407082e048483480232a8603cc8a78657142e1ed40c78fc11cc605ac0b689b280472ff45134001804609ec000802d00564e7c9a9804b882e0052015c02b002e012c3b380590026008c003802d2c8e2e6c33a80010092106413d80ab001a474400795af1ba2101c01f85cd047e094c40d80610b3a2054894803d281e054ca5f8fab04ea0f9418880eb177a1c542fb8bb518ba460ca028149174a0344165807f0d46067c040829b101e1cb43978a20810305ac0b687d480c30004015804b0ece0164af6404b80b2008c0168001009200ac90a827b292e029438b804b002e003421e404ba73e4d4c1ab800c805b0004024802b0bf600b4a4b8080805b008c000804904f6001c9b2943d04ea4c9cb188713009600b49a9404b82ce10fa016c02b002e4c9c280943d0e261d9c305802300b200042fd8fa30472195c20f80130f6a086c2bd88cb110a111c20b8231000e26c41b1876309e500ae0008007009200ac162936501e6453c23a800100560124162936501e6001cb1890a7287a09d4011827b00b2004c6f0957d058e029c0c5804b14aa1bda015c001004609ec02c80130082512c23d8de1002a1bdc0c5957c8003008c02c8a63022e051c024808b000e0164000802b08f6577c23a827f024100ae0118419019a0124046827b028e0164009957d1aa6503c4dd90450f1a4bea000c0cd004609ec0a38049011a106402c8013257a00046a9957d0a264114a07400180464af402c80130cae1ed403f86a30af6234c43888cb121a193c00080a1012a028a011c02d01aa051c2be81170092022c0468077248254243c687a52cb20ef411b938f00b2004c05d8023019a20c401580610876144c0648d5280c301fc02c82190ad606644328dd724ca08745ce8f1f17ba40fc32f402d809208dc90a87d70336048c73e95090f1a49049c7965900b2034c4d289bb10a20d141a8806123ee00b2055c287009102963c282c0814700f45c28b9107ea24f412089631701) (ReplayFast.packedGroup 6 0x15e446489032382231c42e88d30f560f849f0937b033e5a443968c11017a1d5c360824501c6116406f801e8007000c0144073800602ea01ec6930079019e001964a80cb125c015406380063e2202ec60b0219016e04d805a80b322b40324029805200aa027c003009d010605580488077088c10f806e80630264015402f855a01fa015c02f0006592c015802f0006577c018820d040e447424c881101fa031c01c87d10e2600ec42787c71f1e0144001864f01a900ee0158031000600bcaef911d01fa031c14385d90bb6177402880cf00c633e47694031805600bc00180c700724d9401d80c90062176403b8050807700ac063803926ca00bc01d8815006100ee02880070056031c01c85bb26ca0a1c01780430062453c2ec8471000900c6001866f29e6492a015c02b005e000c0288025082e11ec2ed8477002a347c2b99477016630940649335006100ae015847b008100ae001801300fe00bc327802b00a2012401c826f019e029406980910c261f1411182670cf219dc5c1402b80a2000c01795df0226105c23685db08ee005468f8211005600c41728c25041a025c4328fe3007e3a3a018c049000602ba017c051005e08ec2fe800310124c4c2ac815d009e032c108800b012a05da017c5590cca19b4063815d000600e40288007002601fc01d82c7005e01749938073288e02c405687bf009e0234048861303461a3c330402f80064d94089944b00623f8c23d81cb005d00ee0018051018e00e401d86650cda0574033811300b2032403bd5b50119019e03380770026001c20f944701621efc04680d101825b3a02ec00700064ddc25084bd012100ee115826880730afc01f82c480475574465890d10aa1ec41c3816f1f6e1c7c3d0809c8017024c00582bb050e004400b8848801700440078b07050e33e40118b0705720a1c0058011001e00fca4c8f531d163bdc2e5917910ea21f443c881f0ff223bc01d8f3f2b8232341b28eb705663d2401c83871a9900ee008800f22f221d444f8adf2caa1abc7a440238022003ca1b803f1e95002e01f80110aed001601f800501b6018c07580b4800b00fc002800b1e9a3d4c7a48f4f0b7e3534097890511fe240404387f70f9a239c28b8df11e86000423a8f510e9a0a1403c400b807e001400582a10289002e14285c3007e001405b803b04ae2064477881b10f6170c01f8023020643fc02e80012952003c00590f880bb11ec51e800e800b3acc7728edf1dc23b6c745805d0b7e353447e8907113e207412b914b000a3a6c007858b08de145c76b406380c63d3a075c03f01b6170c05b871920ce03ec83540b7807e4404887950b039602dc00040b58ec23aca031c2811e39004600880b504ca018c11584a081c70f94070844480d701c4244405583ba01ac0be4047808e015206ec0470285006e00d817e80db006c03640af808e02ba06cc0471891035602380fe8087011c021404f808e013a069c04720f103460238f04819f011c7fd4085808e0212066c04701e1032e0238f12818b011c0e840c1808e05a2059c047016502ee023820e80e3011c03840b9808e0a0a05bc0470ed902d60238e8c8163006c10b40ad803602e2055c047205102a602394b2814f006c60d40a5808e3dd2051c04709210286023836c813f011c6ca409780363d8a04ac047126102460238c58811f011c9ae408d808e5402045c0472099022602389428103011c49f407b808e2a02037c04714f501a60238a4a80cb011c5394061808e29fa02fc04714e1016e00d85b880af011c536401b808e006a022d40b0c8a1412015c34906a600aa01fc047012e0aec022809100d2015c012400980122d7201ccc7b1e9100ce3288138805b00b400440018072357400080330002182c0044039805e016c7098c2f005e016c70985cf00c900ce01c8e66800338dc0198603000100ce030803f1cc5000602f800100661de4028405f805e016c70985cf082e05ec02f828700c239ac12a881b10f6398c037917902323802037c033005e016c70985cf082e05ec02f828707de095440c885b07220d940008d5d0882027c72a405f805e105c049805e807f38dc02d8e131cce42ac01f406180c2004c000802f082e01bc028801b209a032458c81bc80c300cc000806100ee004c01784170912120c226806f0a5a2b1c525831326e6043c56a87e90aaa14fc2a988b700fe2b4c9478ada80df004c030802f00b6384c0a38e670c2e33e2030c0611cc500060008e6280c300bc20b80172489000602882e5005e016c70985cf082e05ec0008e5500c20a1c12a8813103e323470f8e55005e105c22092cf0049018601784170c520092000c001085e00bc20b805f8c524912000c02f00b6384c2e7841702f600cc14382551026227c0008db709ee1404730805f057e4914033935f02b6380202fce6100b6005c06b8e6b00be37e49f98e01068e38ca02dc05b00de018202dc06f005e105c02d406f805e52340448d5c8067398c019807b00de00bc20b808106ae05c4855408180de00bc20b80811aba0184044c1cd2dd1020615d805a80f7380403d8081002e01bc01784171c6e062c02d8d5c810301bc0198e372156062c15d8d5c80f7024c6ae818b1c6d01be01780331c2638dc1c78cf880bf39a4721874f005e105c0bd8e1304b2173c40c88ef21be398426184888067))) (q (ReplayFast.packedGroup 6 0x59bc03f803f07920d441a9800f000e019c008966f00fe003c83480031e3d001e009831324fa14643058006800b004c0089309000a00365ef8adb17ca1ed4006400f80520f0c5d740058022004c01380012cde01fc01f800b00ce003c1fe807500e6080c1648095056e01340388005010637046b183c30c262eba007c011002659bc03f83bd079200a40018ad503aa2e72001c0130a6a000c56480351595000e009853500062e544e089bd003500160028ad48017004c3d4801915aa004c3d48313004a03840f24001800200b4008966f00fe00ac013801506c6031c16380d909b2022c00580b50d590006009801107ae00045ef87b515b62f94022800d8cf600640338ba2800300b40088013077a0f241ea807f0052009c0008017018e0b1c06c84d90c26021a000c00100f2024c00740018022004c3d4800d0792009c1af832507aa01fc03283bd005200ec00e82c7057a182c00080ad04c21ae402a88f3013a2e544e089bd024e007a00ec0110026009c01580a311e602b402d8050801b004c289871303020074049800d00f900a600989e713d62ebc5ee803115b100760148049003900a60098077003202440708013005200ba011cbab1596008c5ca402f802601a40e98ad4803b023c0214011818e00e4008801d20d2289c0db802e803b004401c804b000200fc0e6939e802300e4008803701660234009803d004e3acc00b860b036e00bc042801d00b21c1435c8187012e30ea017c06b008200bc02b821300a607cc1704037800200dc01f804e8023004c04f8a2700a20234059806b0636004403e8bb52a7a044201cc06300da00e4130805d00a1025e1de81a480c7004c0318050800f0b94003409185ca034a005c00b1df5022e00583ea810f002c0dc4011a00a004203ecefd002101dea75801080eb3e5c0084073a10a0042038cf71002101b60fb801080d70b94048406791ee0042031c2e50115016e005889080af4ca4008405381ea0042026c2730021012e0058f0e8087002c6bc403780163c0a017c26f002100b60058f4a801f002c055808f1b15002e063800f0002002a010c0e101ca030a00ac027002e0d8a005c00b2989003e01b800e8017002c1428cf90029007600980b3011a021402c86131459002e005824f01ba0a14007ccf9001d0066afd88cf0049004600c80111709006600c83ef04f6014200ccb91002606cc02b401180224c245c94011a4822e3402b8b9100222e1400c8eb9158d0046b37801080330044b378090802301fc008801324e22e12008c01100322b1c4dc89b51706006e1e180308033021c04b8bf1013500461e486791722010c5634009845a08a4034400180020132003c06900262b54563801900fd0006003800100ea175403b8353069a06dc053906900a2289c8428062800f000403a85d5026a02b40db80a500420d14053805100c6016c1e4801c800b30445654001809a014c8f284d7000a005c03a804b0022001c000924100ce03dc0109095001201b451381ed005d001e02691e509ae001403a804b0056425410880510012001c02684c523ca01d42ea80f7036e00b400d8304809b01d400882bd018d010e0118b80804f010c0288049018a01340289241004e09840248091056e07dc02e4027807e014402480270589013626f80b909b60132021c4db0086137c0354043808601c2032c03b15aa2b2c430857a80bb004c042808d02ea02ca022cadb008a01ea026c02b091100c60cf87a90a6a00c2022c01317ca2d842a08bde806300c40a7894e804b0c4c33b883d11f2249401286a8806b15e446489032382231c42e822d0f6a1cb4b4893e1030630449bd83c322b647c405f812d29460c9c41b88350fee23bc0ab86e90007000c79e40318af223248e0822d003e05440c140038e0a0f8c2bc88c91206232c48688550ffa231c3da83871f6e5b1c91c81610bea1b04096807d0c1e34ec41388250fee23bc42681590dd60cb410093e0800300d403280310aa6581494d86f9040e0144063800101621a2c0018073195100d604c855308fe122401a87bd18020f44022403598ca4a6c10380b100a1006633b83130a6a337a006c31300a100261a2825d02f200d423280a6800b0144006801908f211ec26e8417002a00dc262800501b601740044019809a11ec01f8019001b005c0064045a5fe4bf4022404f839a2ba2000c043009e0002031c091248200b2012c60b04c200e200cc0191bc2001c024957d058e02e437b818b016601a4b378313019a02844ae8ac6800302bc02880b700c6009423b847b08da137c2628001024a2df2031c5dd0056018c3de8049058a4c9ca238503000e1e8a05bc0b70056490404f4063805649040318ab9012102de7b4847708da137c262800120d6418c759821520cd02be16380c6805b00b405740b5805a039a00cc02d0031004e0168012816700b40744085805a021202cc02d00b102c601680b2815b00b4b4c4041805a0102055c02d169502460168090811b00b404640a5805a506204ec02d275d026e0168bec812f00b44fd4087805a27e203cc02d0c5101c6038804f03c1009e02784df01720d441a5802d002e009c15381cd15d600b424186090195013e016817706a200ac92084df009e035c5754077802e13f2000c47b0001001601b800480130b1c59d8008805306ec3c8401f8a6a) (q (ReplayFast.packedGroup 2 0x18400487b501020224b3793090cf201fc03d805f015224dc29a872d033e1f1468488c711920f6c932865323821bf43808715030612a401981510fbe0082000c0c700260044984800d00220014000800307fa080c005806700ea01cc164804d00e20044b37807f001e41a478f8c110045000e00880050002) (ReplayFast.packedGroup 0 0x124820042000c0c70022004c000804700ce19dc1f2806900de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39260 : (runProg 6 (evenMask 217) (s39260,get4 s39260 0) p39260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h44 h76 h86 h88 h90 h92 h100 h102 h104 h106 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R (R Z7526 u44 44) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4428,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1656 u88 88),(R Z5606 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2633 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z158,Z3644,(R (R Z7690 u40 40) u104 104),Z158⟩,⟨Z966,(R (R Z4798 u22 22) u86 86),Z966,Z966⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z6143 u40 40) u104 104),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2837 127),Z7036,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z3845,(R (R Z7822 u40 40) u104 104),Z353⟩,⟨(R Z1177 u88 88),(R Z5050 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2217,(R Z6486 u92 92),Z2217,Z2217⟩,⟨(R u63 Z3023 63),(R Z7202 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4125 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,(R (R Z5314 u22 22) u86 86),Z1401,Z1401⟩,⟨(R Z2502 u104 104),Z6756,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3234 63),Z7349,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7555 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4542,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1770 36),(R Z5864 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6941 u44 44),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3699,Z7728,(R u1 Z200 1)⟩,⟨Z983,Z4897,Z983,Z983⟩,⟨(R Z2028 u104 104),Z6218,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2880 u40 40),(R Z7084 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3879,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1205 u22 22),(R (R Z5077 u22 22) u86 86),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2321,Z6566,Z2321,Z2321⟩,⟨(R Z3096 u44 44),(R Z7235 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4191 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R (R Z6794 u88 88) u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3546,(R (R Z7616 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4720,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1822 36),Z5998,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2732 113),(R Z6981 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3746,Z7758,(R Z269 u38 38)⟩,⟨(R Z1019 u88 88),(R Z4926 u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2135,(R Z6330 u44 44),Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R Z7123 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3986 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1280,Z5184,Z1280,Z1280⟩,⟨Z2377,(R (R Z6646 u40 40) u104 104),Z2377,Z2377⟩,⟨(R u127 Z3166 127),(R Z7260 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,(R (R Z4263 u22 22) u86 86),Z676,Z676⟩,⟨Z1504,(R (R Z5392 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R (R Z6832 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3298 127),(R (R (R Z7469 u40 40) u44 44) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R Z7659 u92 92),(R u1 Z104 1)⟩,⟨Z917,Z4763,Z917,Z917⟩,⟨(R u102 Z1905 102),(R (R Z6074 u40 40) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2781,(R (R Z7016 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z3794,(R (R Z7797 u40 40) u104 104),(R u15 Z308 15)⟩,⟨(R Z1074 u86 86),(R Z4962 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2178 106),(R Z6398 u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2966,(R (R Z7155 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R (R (R Z4060 u22 22) u76 76) u86 86),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u90 Z1339 90),(R (R Z5207 u22 22) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6727,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3212,Z7288,Z3212,Z3212⟩⟩,⟨⟨Z708,(R (R Z4302 u22 22) u86 86),Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3375,(R (R (R (R Z7505 u40 40) u88 88) u92 92) u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3458,(R (R (R Z7532 u40 40) u88 88) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z745 79),Z4456,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5648 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6898,Z2645,Z2645⟩⟩,⟨⟨Z162,Z3658,(R Z7700 u44 44),Z162⟩,⟨Z971,(R Z4836 u124 124),Z971,Z971⟩,⟨(R (R u102 Z1976 102) u104 104),Z6174,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2847 127),Z7045,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z367,Z3854,(R (R (R Z7826 u40 40) u44 44) u104 104),Z367⟩,⟨Z1187,(R (R Z5054 u76 76) u124 124),Z1187,Z1187⟩,⟨Z2237,Z6510,Z2237,Z2237⟩,⟨(R u63 Z3037 63),(R Z7207 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z577,Z4132,Z577,Z577⟩,⟨Z1411,(R (R Z5321 u22 22) u86 86),Z1411,Z1411⟩,⟨(R u49 Z2509 49),Z6760,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),(R (R Z7377 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3510,(R (R Z7560 u44 44) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4636,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1774 36),Z5870,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6949 u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3706,(R (R Z7734 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z987,(R Z4903 u124 124),Z987,Z987⟩,⟨(R Z2105 u42 42),(R (R Z6266 u40 40) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2884 u40 40),(R Z7091 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1257 u26 26),(R (R Z5084 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2345,(R (R Z6603 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u63 Z3126 63),(R (R Z7241 u40 40) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4212,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R (R Z5358 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u113 Z2532 113),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),(R Z7431 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3555,(R (R (R Z7636 u40 40) u92 92) u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6010 u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2744 113),Z6989,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3759,Z7763,(R (R Z273 u22 22) u38 38)⟩,⟨Z1023,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1023,Z1023⟩,⟨(R u106 Z2166 106),Z6346,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2932 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4000,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),Z5191,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u102 Z2382 102),(R (R Z6651 u40 40) u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3183,(R (R Z7272 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z688,(R (R Z4269 u22 22) u86 86),Z688,Z688⟩,⟨(R u90 Z1527 90),(R (R Z5396 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2548 49),Z6842,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,(R (R Z7473 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R (R (R (R Z7668 u40 40) u44 44) u92 92) u104 104),(R u65 Z118 65)⟩,⟨Z939,(R (R Z4768 u22 22) u86 86),Z939,Z939⟩,⟨Z1923,Z6098,Z1923,Z1923⟩,⟨(R u102 Z2791 102),(R (R Z7020 u40 40) u104 104),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3814,(R (R Z7801 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1132,(R Z4987 u76 76),Z1132,Z1132⟩,⟨(R u106 Z2182 106),(R (R Z6422 u40 40) u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z7161,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z512,(R Z4076 u76 76),Z512,Z512⟩,⟨Z1362,Z5247,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6731,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3218,(R Z7311 u88 88),Z3218,Z3218⟩⟩,⟨⟨Z717,(R (R (R Z4306 u22 22) u86 86) u124 124),Z717,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5439,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),Z6872,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,(R (R Z7509 u88 88) u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R Z7544 u88 88),(R u1 Z15 1)⟩,⟨(R u79 Z750 79),Z4468,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5707 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2659 36),Z6909,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3668,(R (R (R Z7713 u40 40) u44 44) u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z975,Z4855,Z975,Z975⟩,⟨(R Z1998 u40 40),Z6190,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2855,Z7051,Z2855,Z2855⟩⟩,⟨⟨(R Z377 u40 40),Z3863,(R (R Z7830 u40 40) u104 104),(R Z377 u40 40)⟩,⟨Z1191,Z5062,Z1191,Z1191⟩,⟨(R u106 Z2269 106),Z6530,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3062 127),(R Z7211 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4168,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1415 u26 26),(R (R (R Z5325 u22 22) u86 86) u124 124),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2514 49),(R Z6767 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3251 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z7575 u92 92),(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4684,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5962,Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R Z6958 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R Z7743 u44 44),(R u65 Z232 65)⟩,⟨Z994,(R Z4910 u76 76),Z994,Z994⟩,⟨(R u106 Z2112 106),Z6298,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2907 u88 88),(R Z7107 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z3910 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u90 Z1264 90),Z5091,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2352,(R (R (R Z6634 u40 40) u44 44) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z7249,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4246 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,(R (R Z5362 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R Z6805 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),Z7447,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3561,(R Z7642 u92 92),(R u65 Z70 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4740 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1892 u38 38),Z6030,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2755,Z6998,Z2755,Z2755⟩⟩,⟨⟨Z284,Z3763,(R (R (R Z7777 u40 40) u44 44) u104 104),Z284⟩,⟨(R Z1046 u22 22),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2170 106),(R Z6362 u88 88),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2947 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z470,Z4040,Z470,Z470⟩,⟨(R u90 Z1331 90),(R (R Z5196 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u106 Z2387 106),(R Z6679 u44 44),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3196,(R (R Z7276 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z692,(R (R Z4282 u22 22) u86 86),Z692,Z692⟩,⟨(R u90 Z1533 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2568 113),(R Z6851 u44 44),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3323,(R (R Z7489 u88 88) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z129 65)⟩,⟨Z949,(R (R Z4787 u22 22) u86 86),Z949,Z949⟩,⟨(R u102 Z1958 102),(R Z6114 u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2806,Z7026,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3826,(R Z7808 u44 44),(R u79 Z334 79)⟩,⟨Z1148,(R Z5001 u76 76),Z1148,Z1148⟩,⟨(R u106 Z2186 106),(R Z6458 u92 92),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u90 Z2998 90),Z7170,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4098 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,(R Z5266 u124 124),Z1382,Z1382⟩,⟨Z2454,(R Z6743 u44 44),Z2454,Z2454⟩,⟨Z3223,(R Z7332 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z721,(R (R Z4312 u22 22) u86 86),Z721,Z721⟩,⟨Z1617,Z5460,Z1617,Z1617⟩,⟨(R u49 Z2608 49),Z6878,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3399,(R (R (R Z7515 u40 40) u88 88) u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R (R (R Z7549 u40 40) u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z4500,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5750 u124 124),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u36 Z2667 36),Z6914,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3684,(R (R Z7717 u40 40) u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨Z979,Z4882,Z979,Z979⟩,⟨Z2016,(R (R Z6206 u40 40) u104 104),Z2016,Z2016⟩,⟨Z2866,(R Z7077 u44 44),Z2866,Z2866⟩⟩,⟨⟨Z390,Z3874,(R Z7844 u44 44),Z390⟩,⟨Z1201,Z5072,Z1201,Z1201⟩,⟨Z2312,(R (R Z6543 u40 40) u104 104),Z2312,Z2312⟩,⟨Z3086,(R Z7227 u92 92),Z3086,Z3086⟩⟩,⟨⟨Z618,(R Z4184 u124 124),Z618,Z618⟩,⟨Z1464,(R (R Z5346 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z6777,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R (R Z7399 u88 88) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R (R Z7598 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R Z4704 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),(R Z5982 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2718 49),(R Z6976 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z244,Z3735,(R (R Z7751 u40 40) u104 104),Z244⟩,⟨Z1006,(R (R Z4919 u76 76) u124 124),Z1006,Z1006⟩,⟨(R u106 Z2119 106),Z6314,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7119,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3974 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1271 90),Z5140,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6639 u40 40) u104 104),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),Z7253,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4255 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R (R Z5369 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R Z6825 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z7452,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,(R Z7649 u92 92),(R u1 Z89 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4750 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1897,(R Z6054 u92 92),Z1897,Z1897⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7009 u40 40) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z294 u86 86),Z3771,(R (R Z7781 u40 40) u104 104),(R Z294 u86 86)⟩,⟨Z1069,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),Z1069,Z1069⟩,⟨(R u106 Z2174 106),(R Z6378 u88 88),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2956 113),Z7148,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4056 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z5203 u22 22) u86 86),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6717 u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3201,(R Z7283 u44 44),Z3201,Z3201⟩⟩,⟨⟨Z697,(R (R Z4297 u22 22) u86 86),Z697,Z697⟩,⟨Z1542,(R (R Z5411 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2572 113),Z6862,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,(R (R Z7501 u88 88) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z146,Z3637,(R Z7684 u92 92),Z146⟩,⟨Z960,(R (R Z4794 u22 22) u86 86),Z960,Z960⟩,⟨(R u102 Z1968 102),Z6130,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2821 63),Z7032,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R (R (R Z7818 u40 40) u44 44) u104 104),(R u79 Z343 79)⟩,⟨Z1168,(R (R Z5010 u76 76) u124 124),Z1168,Z1168⟩,⟨Z2203,(R (R Z6474 u44 44) u92 92),Z2203,Z2203⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7183 u44 44),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4112 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1392 u92 92),Z5299,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2478 u40 40),(R Z6750 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3227,(R Z7340 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z728 15),Z4357,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1631,Z5597,Z1631,Z1631⟩,⟨(R u113 Z2622 113),(R Z6887 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,(R Z7520 u88 88),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R Z7527 u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4440,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5607,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2634 113),Z6895,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u36 Z159 36),Z3652,(R Z7692 u44 44),(R u36 Z159 36)⟩,⟨Z967,Z4809,Z967,Z967⟩,⟨(R (R u102 Z1973 102) u104 104),Z6153,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z7039 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z356,Z3847,(R (R (R Z7823 u40 40) u44 44) u104 104),Z356⟩,⟨(R Z1179 u88 88),(R Z5051 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2223,(R Z6490 u92 92),Z2223,Z2223⟩,⟨(R u63 Z3024 63),(R (R Z7203 u88 88) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z568,(R (R Z4126 u22 22) u86 86),Z568,Z568⟩,⟨Z1402,(R (R Z5315 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2503,(R (R Z6757 u40 40) u104 104),Z2503,Z2503⟩,⟨(R u63 Z3236 63),Z7351,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R (R Z7557 u44 44) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4544,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1771 36),Z5867,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2695 u124 124),Z6945,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3701,Z7729,(R u1 Z201 1)⟩,⟨Z984,Z4898,Z984,Z984⟩,⟨Z2029,Z6222,Z2029,Z2029⟩,⟨Z2881,(R Z7085 u88 88),Z2881,Z2881⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3880,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1208 u22 22),(R (R Z5080 u22 22) u86 86),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2342,(R (R Z6574 u40 40) u104 104),Z2342,Z2342⟩,⟨(R Z3097 u44 44),(R Z7236 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4192 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1473,(R (R Z5351 u22 22) u86 86),Z1473,Z1473⟩,⟨(R u113 Z2529 113),(R Z6795 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),(R Z7423 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R (R Z7617 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1828 36),(R (R Z6001 u40 40) u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2733 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3747,(R Z7760 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1020 u92 92),(R Z4934 u76 76),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u106 Z2163 106),Z6334,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u49 Z2926 49),Z7124,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3987 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1287,(R Z5185 u124 124),Z1287,Z1287⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6647 u40 40) u104 104),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3175,(R (R Z7265 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z677,(R (R Z4264 u22 22) u86 86),Z677,Z677⟩,⟨Z1510,(R (R Z5393 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2545 49),Z6836,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3299 127),(R (R Z7470 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3604,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u65 Z115 65)⟩,⟨Z922,Z4764,Z922,Z922⟩,⟨(R u102 Z1906 102),(R (R Z6075 u40 40) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2782 102),(R (R (R Z7017 u40 40) u44 44) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3797,(R (R (R Z7798 u40 40) u44 44) u104 104),(R u15 Z309 15)⟩,⟨Z1075,(R Z4963 u76 76),Z1075,Z1075⟩,⟨(R u106 Z2179 106),(R Z6402 u92 92),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2976,(R (R Z7156 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u90 Z502 90),(R Z4064 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5218,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6728,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3213,Z7290,Z3213,Z3213⟩⟩,⟨⟨Z711,(R (R Z4303 u22 22) u86 86),Z711,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5416 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2577 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3376,(R (R Z7506 u88 88) u92 92),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3460,(R (R Z7534 u44 44) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),Z4460,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5650 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6899,Z2647,Z2647⟩⟩,⟨⟨Z173,Z3661,Z7703,Z173⟩,⟨Z972,Z4838,Z972,Z972⟩,⟨Z1977,(R Z6178 u88 88),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R (R Z7046 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z374,Z3858,(R (R Z7827 u40 40) u104 104),Z374⟩,⟨Z1188,(R (R Z5056 u76 76) u124 124),Z1188,Z1188⟩,⟨Z2238,Z6518,Z2238,Z2238⟩,⟨(R u127 Z3056 127),(R (R (R Z7208 u40 40) u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4140,Z579,Z579⟩,⟨Z1412,(R (R Z5322 u22 22) u86 86),Z1412,Z1412⟩,⟨(R u49 Z2510 49),Z6761,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R (R (R Z7378 u40 40) u44 44) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R Z7562 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4648,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1783,(R Z5871 u124 124),Z1783,Z1783⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R Z6952 u40 40) u88 88) u104 104),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3716,Z7735,(R u65 Z225 65)⟩,⟨Z988,(R (R (R Z4905 u22 22) u76 76) u86 86),Z988,Z988⟩,⟨(R Z2107 u42 42),(R (R Z6267 u40 40) u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2885 u40 40),(R Z7093 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1259 u26 26),(R (R Z5085 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,(R (R Z6630 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z7245,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4230,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,(R (R Z5359 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u113 Z2533 113),(R (R Z6801 u44 44) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z7442,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3557,(R Z7639 u92 92),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6011 u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2745 113),Z6990,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z275,Z3760,Z7766,Z275⟩,⟨Z1037,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1037,Z1037⟩,⟨(R u106 Z2167 106),(R Z6350 u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2940 113),Z7131,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,⟨(R u90 Z1322 90),(R Z5192 u124 124),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u102 Z2383 102),Z6666,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3186,(R (R (R Z7273 u40 40) u44 44) u104 104),Z3186,Z3186⟩⟩,⟨⟨Z689,(R (R Z4270 u22 22) u86 86),Z689,Z689⟩,⟨Z1529,(R (R Z5404 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u49 Z2549 49),(R Z6843 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R Z7479 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z126 65)⟩,⟨Z940,Z4780,Z940,Z940⟩,⟨(R u102 Z1955 102),Z6102,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2793 102),(R (R Z7021 u40 40) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3816,(R (R Z7802 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1135,(R Z4988 u76 76),Z1135,Z1135⟩,⟨(R u106 Z2183 106),(R (R Z6423 u40 40) u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7163 u44 44),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4078 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1363,Z5257,Z1363,Z1363⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6738,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3219,(R (R (R Z7313 u40 40) u88 88) u104 104),Z3219,Z3219⟩⟩,⟨⟨Z718,(R (R (R Z4307 u22 22) u86 86) u124 124),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5441 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6873,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R (R Z7510 u88 88) u92 92),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R (R Z7546 u40 40) u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z751 79),Z4484,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2664 36),(R (R Z6910 u40 40) u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z190 u100 100),Z3670,(R (R Z7714 u40 40) u104 104),(R Z190 u100 100)⟩,⟨Z976,(R Z4857 u124 124),Z976,Z976⟩,⟨(R Z2001 u40 40),Z6194,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z7061 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z378 u40 40),Z3864,(R (R Z7831 u40 40) u104 104),(R Z378 u40 40)⟩,⟨Z1192,Z5065,Z1192,Z1192⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6538,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3063 127),(R Z7212 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4172,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1416 u26 26),(R (R Z5326 u22 22) u86 86),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2515 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R (R Z7590 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),(R Z4688 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1810,Z5970,Z1810,Z1810⟩,⟨(R u49 Z2707 49),(R (R Z6964 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R (R Z7748 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z995,(R Z4916 u76 76),Z995,Z995⟩,⟨(R u106 Z2113 106),(R Z6302 u92 92),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z7111 u40 40) u92 92) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z423 1),Z3922,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1265 90),Z5116,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2358,(R (R (R Z6635 u40 40) u44 44) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R (R Z7250 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4248 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R (R Z5365 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R Z6819 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),(R Z7448 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u65 Z71 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4747 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1893 u38 38),Z6034,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2764,Z6999,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z286 102),Z3764,(R (R Z7778 u40 40) u104 104),(R u102 Z286 102)⟩,⟨(R Z1048 u22 22),(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2171 106),(R Z6370 u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2952 113),Z7139,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z480 u26 26),Z4048,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1332 90),(R (R Z5197 u22 22) u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u102 Z2388 102),Z6710,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3197,(R (R Z7277 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z693,(R (R Z4284 u22 22) u86 86),Z693,Z693⟩,⟨Z1536,(R (R Z5408 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2569 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z7491 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R (R Z7679 u44 44) u92 92),(R u65 Z130 65)⟩,⟨Z950,(R (R Z4788 u22 22) u86 86),Z950,Z950⟩,⟨(R u102 Z1959 102),(R Z6122 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2811 63),(R Z7027 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3828,Z7812,(R u79 Z335 79)⟩,⟨Z1154,(R Z5007 u76 76),Z1154,Z1154⟩,⟨(R u106 Z2187 106),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z7174 u88 88),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4100 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1388 u92 92),Z5267,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6745,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3224,(R (R (R Z7336 u40 40) u92 92) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z722,Z4320,Z722,Z722⟩,⟨Z1623,(R Z5462 u124 124),Z1623,Z1623⟩,⟨(R u49 Z2610 49),Z6879,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R Z7517 u44 44) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R (R (R Z7550 u40 40) u88 88) u104 104),(R u65 Z22 65)⟩,⟨Z758,(R Z4508 u124 124),Z758,Z758⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5752 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2669,Z6915,Z2669,Z2669⟩⟩,⟨⟨Z194,Z3686,Z7719,Z194⟩,⟨Z980,Z4893,Z980,Z980⟩,⟨(R Z2024 u104 104),(R (R Z6207 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2870,Z7078,Z2870,Z2870⟩⟩,⟨⟨(R Z400 u88 88),Z3875,(R Z7845 u44 44),(R Z400 u88 88)⟩,⟨Z1202,(R (R Z5073 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2313,(R Z6550 u44 44),Z2313,Z2313⟩,⟨(R Z3092 u44 44),(R Z7228 u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4188,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1466,(R (R Z5347 u22 22) u86 86),Z1466,Z1466⟩,⟨(R u113 Z2525 113),Z6783,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7400 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R (R (R Z7613 u40 40) u44 44) u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z4708,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),Z5986,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R (R Z6977 u44 44) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,Z3739,(R (R Z7752 u40 40) u104 104),Z247⟩,⟨Z1012,(R Z4920 u76 76),Z1012,Z1012⟩,⟨Z2121,(R (R Z6322 u40 40) u104 104),Z2121,Z2121⟩,⟨Z2912,Z7120,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3980,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,Z5142,Z1273,Z1273⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6642 u40 40) u104 104),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),Z7255,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4256 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R (R Z5370 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2541,(R Z6826 u92 92),Z2541,Z2541⟩,⟨(R u127 Z3292 127),(R (R Z7454 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R Z7651 u92 92),(R u1 Z91 1)⟩,⟨(R u90 Z904 90),(R (R Z4752 u22 22) u86 86),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1899 102),Z6058,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7010,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3773,(R Z7787 u44 44),Z300⟩,⟨(R Z1070 u86 86),(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2175 106),(R Z6386 u88 88),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2958 113),(R (R Z7152 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z4057 u22 22) u76 76) u86 86),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5204 u22 22) u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6721,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3203,(R Z7284 u44 44),Z3203,Z3203⟩⟩,⟨⟨Z702,(R (R Z4298 u22 22) u86 86),Z702,Z702⟩,⟨(R u90 Z1545 90),(R (R Z5412 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2573 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R (R Z7502 u88 88) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3639,(R Z7685 u92 92),(R u36 Z150 36)⟩,⟨Z961,(R (R Z4795 u22 22) u86 86),Z961,Z961⟩,⟨(R u102 Z1969 102),Z6134,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2824 63),Z7033,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R (R Z7819 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1171,(R Z5011 u76 76),Z1171,Z1171⟩,⟨Z2204,(R Z6478 u92 92),Z2204,Z2204⟩,⟨(R u106 (R u90 Z3011 90) 106),Z7185,(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4114 u76 76) u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1393,Z5302,Z1393,Z1393⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6752 u92 92),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3228,(R Z7341 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z731 15),Z4359,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1648,Z5603,Z1648,Z1648⟩,⟨(R u113 Z2623 113),(R Z6889 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,(R Z7521 u88 88),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,(R Z7528 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4448,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,Z5639,Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R Z6896 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u36 Z160 36),Z3654,Z7693,(R u36 Z160 36)⟩,⟨Z969,Z4827,Z969,Z969⟩,⟨(R (R u102 Z1974 102) u104 104),Z6162,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2841 127),(R Z7041 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z359,Z3848,(R (R (R Z7824 u40 40) u44 44) u104 104),Z359⟩,⟨(R Z1180 u88 88),(R (R Z5052 u76 76) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2224,Z6494,Z2224,Z2224⟩,⟨(R u63 Z3025 63),(R Z7204 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z573,(R (R Z4127 u22 22) u86 86),Z573,Z573⟩,⟨Z1403,(R (R Z5316 u22 22) u86 86),Z1403,Z1403⟩,⟨(R Z2504 u104 104),Z6758,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3237 63),(R (R Z7355 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R (R Z7558 u44 44) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),(R Z4546 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1772 36),(R Z5868 u124 124),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R Z2696 u100 100),(R (R Z6947 u88 88) u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z206 1),Z3703,Z7730,(R u1 Z206 1)⟩,⟨Z985,(R Z4899 u124 124),Z985,Z985⟩,⟨Z2083,Z6226,Z2083,Z2083⟩,⟨(R Z2882 u40 40),(R (R (R Z7088 u40 40) u88 88) u104 104),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3881,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1235,(R (R Z5082 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2343,(R (R Z6575 u40 40) u104 104),Z2343,Z2343⟩,⟨Z3124,(R Z7237 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z632 15),Z4194,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1478,(R (R Z5352 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2530 113),(R Z6796 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,Z7621,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4728,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1834 36),(R (R Z6002 u40 40) u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2739 113),Z6986,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3756,(R Z7761 u44 44),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4935 u76 76) u124 124),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2164 106),Z6338,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u49 Z2929 49),Z7125,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z3988 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1319 90),Z5187,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u106 Z2380 106),(R (R Z6649 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,Z7266,Z3177,Z3177⟩⟩,⟨⟨Z680,(R (R Z4266 u22 22) u86 86),Z680,Z680⟩,⟨Z1516,(R (R Z5394 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z6839,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3300 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R Z7663 u92 92),(R u65 Z116 65)⟩,⟨Z935,(R Z4766 u124 124),Z935,Z935⟩,⟨(R u102 Z1907 102),Z6078,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2787 102),(R (R Z7018 u40 40) u104 104),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3810,(R (R Z7799 u40 40) u104 104),(R u15 Z314 15)⟩,⟨Z1129,(R Z4980 u76 76),Z1129,Z1129⟩,⟨(R u106 Z2180 106),Z6406,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2986 u42 42),(R (R Z7157 u40 40) u104 104),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4070 u76 76),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1341,Z5236,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6729,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,Z7292,Z3214,Z3214⟩⟩,⟨⟨Z714,(R (R Z4304 u22 22) u86 86),Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2593,(R (R Z6868 u40 40) u104 104),Z2593,Z2593⟩,⟨Z3378,(R (R (R Z7507 u44 44) u88 88) u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R (R (R Z7539 u40 40) u88 88) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4462 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5661 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,(R Z6903 u88 88),Z2652,Z2652⟩⟩,⟨⟨Z179,Z3665,Z7708,Z179⟩,⟨Z973,Z4848,Z973,Z973⟩,⟨Z1989,Z6182,Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z7049,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3860,(R (R Z7828 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1189,(R (R Z5057 u22 22) u86 86),Z1189,Z1189⟩,⟨Z2240,Z6522,Z2240,Z2240⟩,⟨(R u127 Z3057 127),(R Z7209 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z582,Z4144,Z582,Z582⟩,⟨Z1413,(R (R Z5323 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u49 Z2511 49),Z6763,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3249 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3514,(R Z7563 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4676,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,Z5954,Z1791,Z1791⟩,⟨Z2700,(R (R Z6954 u44 44) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R Z7736 u44 44),(R u65 Z226 65)⟩,⟨Z989,(R Z4908 u76 76),Z989,Z989⟩,⟨(R Z2108 u42 42),(R Z6275 u44 44),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2886,Z7103,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),(R (R (R Z5086 u22 22) u86 86) u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R (R Z6631 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z7246,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4238,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,(R (R Z5360 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2534 113),(R Z6803 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z7445,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,(R Z7640 u92 92),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4736 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨Z2750,(R (R Z6994 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u102 Z277 102),Z3761,Z7768,(R u102 Z277 102)⟩,⟨(R Z1044 u22 22),(R (R (R Z4941 u22 22) u76 76) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2168 106),(R (R Z6354 u88 88) u92 92),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2943 113),(R Z7132 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z4028,Z459,Z459⟩,⟨(R u90 Z1323 90),(R (R Z5193 u22 22) u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6670,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3194,(R (R Z7274 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z690,(R (R Z4271 u22 22) u86 86),Z690,Z690⟩,⟨Z1530,(R (R Z5405 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u49 Z2550 49),Z6847,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,Z7483,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R (R (R Z7670 u40 40) u92 92) u104 104),(R u65 Z127 65)⟩,⟨Z941,(R (R Z4784 u22 22) u86 86),Z941,Z941⟩,⟨(R u102 Z1956 102),Z6107,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2796 102),Z7023,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3817,Z7804,(R u79 Z328 79)⟩,⟨Z1136,(R (R Z4989 u76 76) u124 124),Z1136,Z1136⟩,⟨(R u106 Z2184 106),(R Z6450 u92 92),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z7167,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4080 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1364,Z5264,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6740,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3220,(R (R Z7315 u44 44) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z719,(R (R (R Z4308 u22 22) u86 86) u124 124),Z719,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5451,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6874 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R (R Z7511 u88 88) u92 92),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z4492,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5748 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,Z6911,Z2665,Z2665⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3680,(R (R Z7715 u40 40) u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨Z977,Z4858,Z977,Z977⟩,⟨(R Z2002 u40 40),Z6198,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,Z7072,Z2860,Z2860⟩⟩,⟨⟨(R Z379 u40 40),Z3866,(R (R Z7832 u40 40) u104 104),(R Z379 u40 40)⟩,⟨Z1199,Z5067,Z1199,Z1199⟩,⟨Z2295,(R (R Z6541 u40 40) u104 104),Z2295,Z2295⟩,⟨Z3075,(R Z7213 u88 88),Z3075,Z3075⟩⟩,⟨⟨(R Z590 u44 44),Z4176,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,(R (R Z5340 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R Z6774 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z7388 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,Z7591,(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4692,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1812 u100 100),(R Z5974 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2712 49),(R Z6971 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3724,(R (R (R Z7749 u40 40) u44 44) u104 104),(R u65 Z237 65)⟩,⟨Z999,(R Z4917 u76 76),Z999,Z999⟩,⟨(R u106 Z2115 106),Z6306,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7114 u92 92),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3958,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1267 90),(R Z5125 u124 124),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2364,(R (R (R Z6636 u40 40) u44 44) u104 104),Z2364,Z2364⟩,⟨(R u127 Z3153 127),Z7251,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4253 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,(R (R Z5367 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),Z7449,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z87,Z3575,(R (R Z7647 u44 44) u92 92),Z87⟩,⟨(R Z887 u22 22),(R Z4748 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1894 u38 38),Z6042,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z7002 u40 40) u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3765,(R (R Z7779 u40 40) u104 104),(R u102 Z288 102)⟩,⟨Z1063,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1063,Z1063⟩,⟨(R u106 Z2172 106),(R (R (R Z6374 u40 40) u88 88) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2953 113),Z7141,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z4052 u76 76),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u90 Z1333 90),(R (R Z5200 u22 22) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u102 Z2389 102),Z6713,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3198,Z7281,Z3198,Z3198⟩⟩,⟨⟨Z694,(R (R Z4292 u22 22) u86 86),Z694,Z694⟩,⟨(R u90 Z1538 90),(R (R Z5409 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2570 113),Z6859,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R (R (R Z7494 u40 40) u88 88) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z139,Z3632,(R Z7682 u92 92),Z139⟩,⟨Z951,(R (R Z4791 u22 22) u86 86),Z951,Z951⟩,⟨(R u102 Z1960 102),Z6125,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2814 63),(R Z7030 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7814,(R u79 Z340 79)⟩,⟨Z1155,(R Z5008 u76 76),Z1155,Z1155⟩,⟨(R u106 Z2188 106),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z3008 106),(R Z7176 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4104 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1389 u92 92),Z5288,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6746,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3225,(R (R Z7338 u44 44) u92 92),Z3225,Z3225⟩⟩,⟨⟨Z723,Z4324,Z723,Z723⟩,⟨Z1629,Z5503,Z1629,Z1629⟩,⟨Z2619,Z6880,Z2619,Z2619⟩,⟨Z3417,(R Z7518 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R (R (R Z7551 u40 40) u88 88) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4512,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5857,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2680,Z6916,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z195 1),Z3688,(R Z7723 u44 44),(R u1 Z195 1)⟩,⟨Z981,Z4894,Z981,Z981⟩,⟨(R Z2025 u104 104),Z6210,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2872,Z7080,Z2872,Z2872⟩⟩,⟨⟨(R Z401 u104 104),Z3876,Z7852,(R Z401 u104 104)⟩,⟨(R Z1203 u22 22),(R (R Z5075 u22 22) u86 86),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2318,Z6554,Z2318,Z2318⟩,⟨(R Z3094 u44 44),(R (R (R Z7231 u40 40) u92 92) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4189 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1468,(R (R Z5348 u22 22) u86 86),Z1468,Z1468⟩,⟨(R u113 Z2526 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z7401 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,(R (R Z7614 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z810 u76 76),Z4712,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1817,Z5990,Z1817,Z1817⟩,⟨(R u113 Z2727 113),(R Z6978 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z249,Z3742,(R (R Z7753 u40 40) u104 104),Z249⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R (R Z4921 u22 22) u76 76) u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2122,(R (R Z6323 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u49 Z2917 49),(R (R Z7121 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3982,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,Z5144,Z1274,Z1274⟩,⟨(R u106 Z2375 106),(R (R Z6643 u40 40) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3164 127),Z7256,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R (R Z4261 u22 22) u86 86),Z669,Z669⟩,⟨Z1500,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1500,Z1500⟩,⟨(R u49 Z2542 49),(R Z6827 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),Z7459,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u1 Z92 1)⟩,⟨(R u90 Z905 90),Z4756,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1900 102),Z6062,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7012,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z302 15),Z3774,(R Z7788 u44 44),(R u15 Z302 15)⟩,⟨(R Z1071 u86 86),(R Z4953 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2176 106),(R Z6390 u88 88),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2961,(R (R (R Z7153 u40 40) u44 44) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u90 Z491 90),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5205 u22 22) u86 86),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u106 Z2393 106),(R (R Z6724 u40 40) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3208,(R Z7285 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z705,(R (R Z4300 u22 22) u86 86),Z705,Z705⟩,⟨(R Z1550 u86 86),(R (R (R Z5413 u22 22) u86 86) u124 124),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2574 113),(R (R (R Z6864 u40 40) u44 44) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3357,(R (R Z7503 u88 88) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z152,Z3641,(R Z7686 u92 92),Z152⟩,⟨Z964,(R (R Z4796 u22 22) u86 86),Z964,Z964⟩,⟨(R u102 Z1970 102),(R (R Z6141 u40 40) u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2826 63),Z7034,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R (R Z7820 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1174,(R Z5047 u76 76),Z1174,Z1174⟩,⟨(R Z2212 u44 44),(R Z6481 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,(R Z7188 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4116 u76 76) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,Z5307,Z1399,Z1399⟩,⟨Z2492,Z6754,Z2492,Z2492⟩,⟨Z3229,(R Z7342 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z732 15),Z4368,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5604,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2624 113),Z6891,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R (R (R Z7524 u40 40) u88 88) u104 104),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R Z7530 u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),Z4452,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5647,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6897,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u36 Z161 36),Z3656,(R (R Z7698 u40 40) u104 104),(R u36 Z161 36)⟩,⟨Z970,Z4834,Z970,Z970⟩,⟨(R u102 Z1975 102),Z6166,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2846 127),Z7043,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z365,Z3849,(R (R (R Z7825 u40 40) u44 44) u104 104),Z365⟩,⟨Z1181,(R Z5053 u76 76),Z1181,Z1181⟩,⟨Z2236,(R (R Z6507 u40 40) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3036 63),(R Z7205 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z576,(R (R Z4128 u22 22) u86 86),Z576,Z576⟩,⟨Z1404,(R (R Z5319 u22 22) u86 86),Z1404,Z1404⟩,⟨(R Z2505 u104 104),(R Z6759 u44 44),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3241 63),(R Z7357 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R (R Z7559 u44 44) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R Z4548 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1773 36),(R Z5869 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6948 u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3704,Z7732,(R u1 Z213 1)⟩,⟨Z986,Z4900,Z986,Z986⟩,⟨(R Z2104 u42 42),Z6230,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2883 u40 40),(R (R Z7090 u44 44) u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1248,(R (R Z5083 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2344,(R (R Z6602 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3125 63),Z7238,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4210,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1479,(R (R Z5355 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u113 Z2531 113),(R Z6797 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),(R Z7430 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,Z7630,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4732 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R Z6003 u40 40) u104 104),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u113 Z2743 113),(R Z6987 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3758,(R Z7762 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1022 u88 88) u92 92),(R (R (R Z4937 u22 22) u76 76) u86 86),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u106 Z2165 106),Z6342,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u49 Z2930 49),Z7126,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3992,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),(R Z5188 u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u106 Z2381 106),(R (R Z6650 u40 40) u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3182,Z7268,Z3182,Z3182⟩⟩,⟨⟨Z684,(R (R Z4268 u22 22) u86 86),Z684,Z684⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5395 u22 22) u86 86) u124 124),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2547 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3316 u124 124),(R (R Z7472 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u65 Z117 65)⟩,⟨Z937,Z4767,Z937,Z937⟩,⟨Z1911,Z6094,Z1911,Z1911⟩,⟨Z2790,(R (R Z7019 u40 40) u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z315 15),Z3813,(R (R Z7800 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1130,(R Z4986 u76 76),Z1130,Z1130⟩,⟨(R u106 Z2181 106),Z6410,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7159,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4072 u76 76),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1343,(R Z5245 u124 124),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6730,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3217,(R (R Z7308 u88 88) u92 92),Z3217,Z3217⟩⟩,⟨⟨Z715,(R (R (R Z4305 u22 22) u86 86) u124 124),Z715,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5432,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6871,Z2594,Z2594⟩,⟨Z3380,(R (R Z7508 u88 88) u92 92),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3465,(R (R Z7541 u44 44) u88 88),(R u1 Z14 1)⟩,⟨(R u79 Z749 79),(R Z4464 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5702,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,(R Z6905 u92 92),Z2658,Z2658⟩⟩,⟨⟨(R Z188 u76 76),Z3666,(R (R Z7712 u40 40) u104 104),(R Z188 u76 76)⟩,⟨Z974,Z4854,Z974,Z974⟩,⟨Z1990,(R Z6186 u92 92),Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z7050,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z376 u40 40),Z3861,(R (R Z7829 u40 40) u104 104),(R Z376 u40 40)⟩,⟨Z1190,Z5061,Z1190,Z1190⟩,⟨Z2241,Z6526,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R Z7210 u44 44) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4160,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1414,(R (R Z5324 u22 22) u86 86),Z1414,Z1414⟩,⟨(R u49 Z2512 49),(R Z6765 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3250 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R Z7566 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4680,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,Z5958,Z1808,Z1808⟩,⟨(R u49 Z2701 49),(R Z6955 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R (R Z7741 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z990,(R Z4909 u76 76),Z990,Z990⟩,⟨(R u106 Z2110 106),(R Z6294 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2896,Z7105,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z415 1),Z3902,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2351,(R (R (R Z6633 u40 40) u44 44) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z7247,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4242,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z6804 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R Z7641 u92 92),(R u65 Z69 65)⟩,⟨Z864,(R Z4738 u76 76),Z864,Z864⟩,⟨Z1891,Z6026,Z1891,Z1891⟩,⟨Z2753,(R Z6996 u44 44),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z282 102),Z3762,(R (R Z7776 u40 40) u104 104),(R u102 Z282 102)⟩,⟨(R Z1045 u22 22),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2169 106),(R Z6358 u88 88),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2946 113),Z7133,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,Z4036,Z460,Z460⟩,⟨(R u90 Z1324 90),(R (R Z5195 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u106 Z2386 106),(R Z6673 u44 44),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3195,(R (R Z7275 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z691,(R (R Z4272 u22 22) u86 86),Z691,Z691⟩,⟨(R u90 Z1532 90),(R (R (R Z5406 u22 22) u86 86) u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2551 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,Z7486,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z128 65)⟩,⟨Z948,(R (R Z4786 u22 22) u86 86),Z948,Z948⟩,⟨(R u102 Z1957 102),Z6110,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2801 u86 86),Z7025,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,Z7807,(R u79 Z331 79)⟩,⟨Z1145,(R Z4991 u76 76),Z1145,Z1145⟩,⟨(R u106 Z2185 106),(R Z6454 u92 92),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2997 106),Z7168,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4092 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1366,Z5265,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6741 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,(R Z7317 u88 88),Z3221,Z3221⟩⟩,⟨⟨Z720,(R (R Z4310 u22 22) u86 86),Z720,Z720⟩,⟨Z1606,Z5453,Z1606,Z1606⟩,⟨(R u49 Z2606 49),(R Z6875 u44 44),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3397,(R Z7512 u88 88),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R (R (R Z7548 u40 40) u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4496,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z5749,Z1712,Z1712⟩,⟨(R u36 Z2666 36),Z6913,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3683,(R (R Z7716 u40 40) u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨Z978,Z4879,Z978,Z978⟩,⟨Z2015,Z6202,Z2015,Z2015⟩,⟨Z2863,(R (R Z7075 u40 40) u104 104),Z2863,Z2863⟩⟩,⟨⟨Z380,Z3868,(R Z7833 u44 44),Z380⟩,⟨Z1200,(R Z5071 u124 124),Z1200,Z1200⟩,⟨Z2300,(R (R Z6542 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3084,(R Z7214 u88 88),Z3084,Z3084⟩⟩,⟨⟨(R Z591 u44 44),Z4180,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1452,(R (R Z5341 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u49 Z2519 49),Z6776,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3254 127),(R Z7389 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R Z7592 u44 44),(R u1 Z41 1)⟩,⟨(R u79 Z792 79),Z4696,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),Z5978,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2717 49),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,(R (R Z7750 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1000,(R Z4918 u76 76),Z1000,Z1000⟩,⟨(R u106 Z2116 106),Z6310,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7115 u92 92),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3966 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1268 90),(R Z5136 u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6638 u40 40) u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),(R Z7252 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4254 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R (R Z5368 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u113 Z2539 113),(R (R Z6824 u44 44) u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3273 63),Z7451,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z88,Z3578,(R Z7648 u92 92),Z88⟩,⟨(R Z888 u26 26),(R (R Z4749 u76 76) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1896 u38 38),(R Z6046 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2775 u22 22),Z7007,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 Z291 102),Z3769,(R (R Z7780 u40 40) u104 104),(R u102 Z291 102)⟩,⟨Z1064,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1064,Z1064⟩,⟨(R u106 Z2173 106),(R (R (R Z6375 u40 40) u88 88) u104 104),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2955 113),(R (R Z7145 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4054 u76 76),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 Z1334 90),(R (R Z5202 u22 22) u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2390,Z6714,Z2390,Z2390⟩,⟨Z3200,Z7282,Z3200,Z3200⟩⟩,⟨⟨Z695,(R (R Z4296 u22 22) u86 86),Z695,Z695⟩,⟨(R u90 Z1539 90),(R (R (R Z5410 u22 22) u86 86) u124 124),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2571 113),Z6860,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3326,(R (R Z7496 u44 44) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3635,(R Z7683 u92 92),Z141⟩,⟨Z952,(R (R Z4793 u22 22) u86 86),Z952,Z952⟩,⟨(R u102 Z1967 102),Z6126,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2815 63),Z7031,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,Z7816,(R u79 Z341 79)⟩,⟨Z1167,(R Z5009 u76 76),Z1167,Z1167⟩,⟨Z2189,(R Z6470 u92 92),Z2189,Z2189⟩,⟨(R u90 Z3009 90),(R (R Z7181 u40 40) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4108 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1390 u92 92),Z5291,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2477 u44 44),Z6748,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3226,(R Z7339 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z727 15),Z4356,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1630,Z5587,Z1630,Z1630⟩,⟨(R u113 Z2621 113),Z6884,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R Z7519 u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z7552 u44 44) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),Z4540,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨Z2686,(R (R Z6925 u40 40) u104 104),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z199 1),Z3697,Z7727,(R u1 Z199 1)⟩,⟨Z982,(R Z4896 u124 124),Z982,Z982⟩,⟨(R Z2027 u104 104),(R Z6214 u44 44),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2874,(R (R Z7083 u88 88) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3878,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1204 u22 22),(R (R Z5076 u22 22) u86 86),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2319,Z6562,Z2319,Z2319⟩,⟨(R Z3095 u44 44),(R (R Z7233 u44 44) u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4190 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,(R (R Z5349 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z6791,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R (R Z7615 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4716 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1821 36),Z5994,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2731 113),(R Z6979 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z258,Z3745,(R Z7754 u44 44),Z258⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z4924 u76 76),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2125,Z6326,Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z7122,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3985 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1277,(R Z5146 u124 124),Z1277,Z1277⟩,⟨(R u102 Z2376 102),(R (R Z6645 u40 40) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3165 127),(R (R Z7258 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R (R Z4262 u22 22) u86 86),Z671,Z671⟩,⟨Z1503,(R (R Z5372 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z6828 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R Z7656 u92 92),(R u1 Z100 1)⟩,⟨(R Z913 u86 86),Z4757,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u102 Z1901 102),Z6070,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7015,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3787,Z7791,(R u15 Z305 15)⟩,⟨(R Z1072 u86 86),(R Z4955 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2177 106),(R Z6394 u88 88),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2965,(R (R Z7154 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R Z4059 u22 22) u76 76) u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R u90 Z1338 90) u92 92),(R (R (R Z5206 u22 22) u86 86) u124 124),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u102 Z2394 102),Z6725,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3211,Z7287,Z3211,Z3211⟩⟩,⟨⟨Z706,(R (R Z4301 u22 22) u86 86),Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5414 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R (R Z7504 u88 88) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3642,(R Z7687 u92 92),(R u36 Z156 36)⟩,⟨Z965,(R (R (R Z4797 u22 22) u86 86) u124 124),Z965,Z965⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6142 u40 40) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2834 127),Z7035,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3843,(R (R Z7821 u40 40) u104 104),Z349⟩,⟨(R Z1176 u88 88),(R (R Z5049 u76 76) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6483 u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3019 63),(R (R Z7195 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4120 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1400,(R Z5310 u124 124),Z1400,Z1400⟩,⟨(R Z2501 u104 104),Z6755,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3233 63),(R (R Z7346 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4426,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5605,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2632 113),Z6893,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3436,(R Z7525 u88 88),Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39260 ok39260)
