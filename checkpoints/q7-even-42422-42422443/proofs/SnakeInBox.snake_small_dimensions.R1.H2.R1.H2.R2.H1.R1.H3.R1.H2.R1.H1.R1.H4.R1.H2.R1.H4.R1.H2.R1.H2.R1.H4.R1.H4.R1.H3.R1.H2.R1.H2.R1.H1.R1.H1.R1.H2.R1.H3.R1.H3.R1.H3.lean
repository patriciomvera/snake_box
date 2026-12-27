import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s26428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939482176) (lf 57349) (lf 57349)) (node (lf 102815948431499) (lf 1080958476891324460) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434513) (lf 1099000917779185732) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926621122665) (lf 828760191729549350) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 2885787659) (lf 131951059927056) (lf 2885787659) (lf 2885787659)) (node (lf 11216124835161132335144) (lf 131955220676686) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1549304248956297240) (lf 7969930263337716285448) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1958111) (lf 9002857885863061717048) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 113256140750872) (lf 5570453523) (lf 5570453523)) (node (lf 66524279021593) (lf 122605478903828) (lf 66524279021593) (lf 66524279021593)) (node (lf 16577798375) (lf 936830091722522644) (lf 16577798375) (lf 16577798375)) (lf 3211569)) (node (node (lf 1826967) (lf 95668786282536) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 134155384815654) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 828755793682972708) (lf 16040911055) (lf 16040911055)) (lf 3195245))) (node (node (node (lf 1597579) (lf 131952334995552) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 11677958190) (lf 59926403964965) (lf 59926403964965)) (node (lf 12470512453668770955282) (lf 1044957723592818776) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 141303956283625) (lf 6789203553321033809962) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 95117487743115) (lf 229400) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825623061) (lf 9150548944137946316878) (lf 3825623061) (lf 3825623061)) (node (lf 12987084341976450596896) (lf 909804095509135372) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 8707800052675719594040) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 774711497837576220) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 1004418175557320724) (lf 138001394393243) (lf 138001394393243)) (node (lf 136905372803241) (lf 7674647256766074994708) (lf 136905372803241) (lf 136905372803241)) (lf 3440961)) (node (node (lf 303139) (lf 113260972589096) (lf 303139) (lf 303139)) (node (lf 50033081278475) (lf 1004411580500721714) (lf 50033081278475) (lf 50033081278475)) (node (lf 132507057856721) (lf 891813885987192868) (lf 132507057856721) (lf 132507057856721)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 6420223621556246741008) (lf 10000375941) (lf 10000375941)) (node (lf 103365704237196) (lf 12214599734) (lf 103365704237196) (lf 103365704237196)) (node (lf 2007257) (lf 9002677715489687502856) (lf 2007257) (lf 2007257)) (node (lf 8389615723) (lf 7674755355251759988778) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745239183) (lf 94562295316504) (lf 11745239183) (lf 11745239183)) (node (lf 7852236821) (lf 1004384089891045384) (lf 7852236821) (lf 7852236821)) (node (lf 1892515) (lf 7231952416195958210572) (lf 1892515) (lf 1892515)) (node (lf 3244301) (lf 9002983988851651575868) (lf 3244301) (lf 3244301))) (node (node (lf 84626873552489231146975240) (lf 12214255644) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8389140541) (lf 105015977410596) (lf 8389140541) (lf 8389140541)) (node (lf 15906726059) (lf 7305757411287486660628) (lf 15906726059) (lf 15906726059)) (lf 3195211)) (node (node (lf 22542605918217) (lf 8855220876281263800364) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663117) (lf 1004411580903374904) (lf 1663117) (lf 1663117)) (node (lf 16846332147) (lf 909834881834975268) (lf 16846332147) (lf 16846332147)) (lf 927831143100301328))) (node (node (node (lf 22541666230281) (lf 783705504295010320) (lf 22541666230281) (lf 22541666230281)) (node (lf 3154452497) (lf 16643981376) (lf 3154452497) (lf 3154452497)) (node (lf 103367511432038939215052822) (lf 7453250292487068925960) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056891) (lf 9002857882564526833714) (lf 1056891) (lf 1056891))) (node (node (lf 114908697059469) (lf 1116992771199516696) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655833) (lf 122604942032908) (lf 3825655833) (lf 3825655833)) (node (lf 15906709733) (lf 7969876222341210996748) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 8707836088069808390212) (lf 3473695) (lf 3473695))) (node (node (lf 10478020867438799962124) (lf 131948912312348) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564859) (lf 134155384815652) (lf 1564859) (lf 1564859)) (node (lf 15906726061) (lf 7969939277134040809492) (lf 15906726061) (lf 15906726061)) (lf 3318163)) (node (node (lf 7046766601) (lf 94566322012204) (lf 7046766601) (lf 7046766601)) (node (lf 61028331806791) (lf 1062954528037240892) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 1098989367538040868) (lf 2023543) (lf 2023543)) (lf 94568939257900)))) (node (node (node (node (lf 90119) (lf 10939760704) (lf 90119) (lf 90119)) (node (lf 129205167022219) (lf 8855274920576303972398) (lf 129205167022219) (lf 129205167022219)) (node (lf 16174948559) (lf 1099000917913403462) (lf 16174948559) (lf 16174948559)) (node (lf 70926621024345) (lf 882806686598234150) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 11476770955) (lf 9150512881256066826256) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 131955757547606) (lf 3959873587) (lf 3959873587)) (node (lf 67626072694811) (lf 6789068428839538032652) (lf 67626072694811) (lf 67626072694811)) (node (lf 8658067577) (lf 7748515317645549535288) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013723795) (lf 1080981565829988376) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 1004396185324437524) (lf 16644513974) (lf 16644513974)) (node (lf 1108016365787996358) (lf 1098959680723779604) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3359031)) (node (node (lf 1318945) (lf 783718702461075496) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 882810541734133802) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 936842186350477348) (lf 1974385) (lf 1974385)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 756683904919994384) (lf 1409359877) (lf 1409359877)) (node (lf 7315234853) (lf 1116988373153349678) (lf 7315234853) (lf 7315234853)) (node (lf 133605092909203) (lf 1062977070374420584) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641107641) (lf 7969822195638356869162) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9731940485) (lf 8321728536) (lf 9731940485) (lf 9731940485)) (node (lf 7852236851) (lf 117656066457686) (lf 7852236851) (lf 7852236851)) (node (lf 876647) (lf 1062926485121433612) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 9002983986652628320312) (lf 3252619) (lf 3252619))) (node (node (lf 12282159251) (lf 92365419511836) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 1044957719029415956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117024664621465768) (lf 9002812830075578630164) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3178821)) (node (node (lf 1400995) (lf 136350717116456) (lf 1400995) (lf 1400995)) (node (lf 15772278987) (lf 972882534818578482) (lf 15772278987) (lf 15772278987)) (node (lf 1085498367919587536) (lf 1044936275599491108) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3506557))) (node (node (node (lf 1105927) (lf 7600815242275805528080) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 12482773050) (lf 1433647) (lf 1433647)) (node (lf 16443449493) (lf 882780298319003656) (lf 16443449493) (lf 16443449493)) (node (lf 8255135803) (lf 8707836073776157229098) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 1080958476085461016) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 1004403881100640264) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929278100447367282850) (lf 7969822179145682452492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 7969885260326791331908) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252200188107210760) (lf 131948912050204) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 122608700391460) (lf 4094009373) (lf 4094009373)) (node (lf 16846250155) (lf 8707709960891962720276) (lf 16846250155) (lf 16846250155)) (lf 3457359)) (node (node (lf 7046766631) (lf 100067101294636) (lf 7046766631) (lf 7046766631)) (node (lf 14027366541) (lf 972882535221231672) (lf 14027366541) (lf 14027366541)) (node (lf 16577880243) (lf 1062957271447273508) (lf 16577880243) (lf 16577880243)) (lf 100066497314840))) (node (node (node (lf 9740061028098481635332) (lf 100065222246416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7583686673) (lf 117654187327552) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571270) (lf 7231952413996934955016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007727) (lf 9002893911361545863218) (lf 1007727) (lf 1007727))) (node (node (lf 114909770817677) (lf 6442975256) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524816023607) (lf 1004400582834143244) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676933) (lf 7969930265536739541004) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 7969903275824812474438) (lf 3195173) (lf 3195173))) (node (node (lf 221199) (lf 6420241649148895789096) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 122607894986790) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676909) (lf 9003056024455457079316) (lf 15906676909) (lf 15906676909)) (lf 3473761)) (node (node (lf 15570641032) (lf 131952938975276) (lf 15570641032) (lf 15570641032)) (node (lf 114912858300615) (lf 891820491177246788) (lf 114912858300615) (lf 114912858300615)) (node (lf 7986667575) (lf 1062963868517138468) (lf 7986667575) (lf 7986667575)) (lf 107213927219244)))) (node (node (node (node (lf 1138821) (lf 1335392) (lf 1138821) (lf 1138821)) (node (lf 8633913990596238000266) (lf 1080959575597252654) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131955422773392) (lf 1099000918181838922) (lf 131955422773392) (lf 131955422773392)) (node (lf 113643749955258445950812216) (lf 1098979471933243430) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624500363) (lf 1080943082923048976) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 16107044954) (lf 133603213598867) (lf 133603213598867)) (node (lf 794719) (lf 7969660049559096819724) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 7674737348549831868472) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 136347495645208) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 1004403881905946644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13282160193960349040680) (lf 1098959680723795988) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359035)) (node (node (lf 6509830173) (lf 9150404808059149271080) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 1044957720505810986) (lf 118211393151111) (lf 118211393151111)) (node (lf 8657969261) (lf 846774590507466788) (lf 8657969261) (lf 8657969261)) (lf 3309941))) (node (node (node (lf 2483134469) (lf 79171279847440) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 102266795671606) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449555) (lf 630578717038575624) (lf 16443449555) (lf 16443449555)) (node (lf 136904835801273) (lf 7453331375972059414570) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140973575) (lf 11274616856) (lf 1140973575) (lf 1140973575)) (node (lf 4094107685) (lf 1117024657037197408) (lf 4094107685) (lf 4094107685)) (node (lf 106994141370981130044981282) (lf 1062926485121449996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 9002893916859104002108) (lf 3326211) (lf 3326211))) (node (node (lf 14429905047) (lf 11543085084) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 12818104356) (lf 4362575931) (lf 4362575931)) (node (lf 8255283307) (lf 7453313349478921994260) (lf 8255283307) (lf 8255283307)) (lf 3293509)) (node (node (lf 30239724216359) (lf 1116985074618466344) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027415749) (lf 1062954527366152242) (lf 14027415749) (lf 14027415749)) (node (lf 1990771) (lf 891816085010481188) (lf 1990771) (lf 1990771)) (lf 3408255))) (node (node (node (lf 4765048839) (lf 6420241635954756255760) (lf 4765048839) (lf 4765048839)) (node (lf 130854635823274) (lf 131953878499386) (lf 130854635823274) (lf 130854635823274)) (node (lf 16443285653) (lf 1044909887320260616) (lf 16443285653) (lf 16443285653)) (node (lf 68727732084845) (lf 7674674294856513683506) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1187857) (lf 11677319192) (lf 1187857) (lf 1187857)) (node (lf 855785096552530070) (lf 1004411577682149384) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 7047258181) (lf 7231970430594467725324) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 8707773037675025088580) (lf 3375389) (lf 3375389))) (node (node (lf 6107144219) (lf 14362001436) (lf 6107144219) (lf 6107144219)) (node (lf 12685099180) (lf 122609640030244) (lf 12685099180) (lf 12685099180)) (node (lf 68727060930605) (lf 7969876226739257507860) (lf 68727060930605) (lf 68727060930605)) (lf 3277139)) (node (node (lf 3825541157) (lf 837764092986343468) (lf 3825541157) (lf 3825541157)) (node (lf 1941701) (lf 1099000916973879352) (lf 1941701) (lf 1941701)) (node (lf 9224480056519836713138) (lf 972886377069330468) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 136352529055768))) (node (node (node (lf 79174032212100) (lf 79171280175120) (lf 79174032212100) (lf 79174032212100)) (node (lf 4362444817) (lf 136347495694400) (lf 4362444817) (lf 4362444817)) (node (lf 9076798001593970114710) (lf 7674692286165279014920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 9002947954557074407474) (lf 2105583) (lf 2105583))) (node (node (lf 936828446616682632) (lf 13825064984) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362543129) (lf 1004410478438940684) (lf 4362543129) (lf 4362543129)) (node (lf 7047274567) (lf 8707908114877520871436) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 8707800062571324244042) (lf 3162407) (lf 3162407))) (node (node (lf 1319055) (lf 7600833269868454576168) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 122608834625574) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 107756703236132) (lf 7584210991) (lf 7584210991)) (lf 3162467)) (node (node (lf 58827026571307) (lf 9150548925446248644652) (lf 58827026571307) (lf 58827026571307)) (node (lf 8781650092566125297862) (lf 1004417079266902084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130743) (lf 1044953867785797668) (lf 16712130743) (lf 16712130743)) (lf 100066497396790)))) (node (node (node (node (lf 1204359) (lf 16644595832) (lf 1204359) (lf 1204359)) (node (lf 4094009387) (lf 11677679662) (lf 4094009387) (lf 4094009387)) (node (lf 63228026183699) (lf 1099000918584492112) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905775554793) (lf 936856480001851430) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9887652990688889487364) (lf 1116971880747565072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376418857106) (lf 1015904) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1827031) (lf 828739301008506892) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 9002920936257845018680) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946361877) (lf 8322285592) (lf 1946361877) (lf 1946361877)) (node (lf 103916399648923) (lf 1004410478975811604) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904835915945) (lf 9002776801278559600660) (lf 136904835915945) (lf 136904835915945)) (lf 3522875)) (node (node (lf 4362346513) (lf 92365419708456) (lf 4362346513) (lf 4362346513)) (node (lf 1035945575395639430) (lf 860290894866645042) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 111225898279995991999184976) (lf 1062947375842476068) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3506553))) (node (node (node (lf 4630814725) (lf 9663905808) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 1080963973643763766) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728661) (lf 666607514057605128) (lf 1728661) (lf 1728661)) (node (lf 9187586568371679461560) (lf 9002857878166480322602) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5301723143) (lf 92365419511832) (lf 5301723143) (lf 5301723143)) (node (lf 7852204069) (lf 14965792804) (lf 7852204069) (lf 7852204069)) (node (lf 1876163) (lf 7969759128750899150860) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 8560226102284798001212) (lf 3293449) (lf 3293449))) (node (node (lf 48929945329673) (lf 95663954444316) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107771) (lf 122607492284452) (lf 8389107771) (lf 8389107771)) (node (lf 7181262891) (lf 8560117993903508357140) (lf 7181262891) (lf 7181262891)) (lf 3260743)) (node (node (lf 88859811120682653817520134) (lf 6862972516317008347180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663173) (lf 860290895269298232) (lf 1663173) (lf 1663173)) (node (lf 7986896979) (lf 1044938474622779428) (lf 7986896979) (lf 7986896979)) (lf 819744752043212816))) (node (node (node (lf 13355835527) (lf 94567664025616) (lf 13355835527) (lf 13355835527)) (node (lf 4362461229) (lf 14362001472) (lf 4362461229) (lf 4362461229)) (node (lf 65426915254355) (lf 936823494652772360) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025499227619388) (lf 7231970451485188653106) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 44531361882121) (lf 95665833492504) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161174) (lf 1062972116733624328) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693605) (lf 7969840193544191967244) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 8560226106682844512324) (lf 3522845) (lf 3522845))) (node (node (lf 102264984453258) (lf 1015836) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548460) (lf 127558314950692) (lf 1548460) (lf 1548460)) (node (lf 13429788191944845590572) (lf 9002902902068126203924) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277145)) (node (node (lf 57728185999397) (lf 94564040310828) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062963874826322060) (lf 1004417078730031164) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13724936103172250681444) (lf 945866977925742628) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 10939269148))) (node (node (node (lf 92368641532036) (lf 113259361976336) (lf 92368641532036) (lf 92368641532036)) (node (lf 7583834153) (lf 136347764326464) (lf 7583834153) (lf 7583834153)) (node (lf 66526426882073) (lf 7748515291257270468616) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056431) (lf 7231970454783723536440) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 16643981336) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 1044957718492545036) (lf 8120639513) (lf 8120639513)) (node (lf 7986798663) (lf 846758097832935444) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 9002983999846767853648) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 774711503206318120) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 122610042732582) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 118753161691172) (lf 16175194319) (lf 16175194319)) (lf 3228009)) (node (node (lf 90068884532266470469812234) (lf 1080958476085887020) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 1044957722250641476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 1099005860212703268) (lf 16577781943) (lf 16577781943)) (lf 524323))))) (node (node (node (node (node (lf 90117) (lf 10939531328) (lf 90117) (lf 90117)) (node (lf 129205167038635) (lf 1116987273910353964) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192721) (lf 1004418178912763974) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926621122649) (lf 846774590507466790) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 5033271307) (lf 136349106503696) (lf 5033271307) (lf 5033271307)) (node (lf 11216124825265393434640) (lf 136353267253326) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 16711885015) (lf 8560226073697495678984) (lf 16711885015) (lf 16711885015)) (node (lf 1958079) (lf 7305793459875714990136) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 1117005965339246616) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297257) (lf 105013292875796) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638257863) (lf 945837291111481364) (lf 15638257863) (lf 15638257863)) (lf 3244337)) (node (node (lf 1564815) (lf 7600842277067709333544) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 860285396771553322) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 846770192460890148) (lf 16040911023) (lf 16040911023)) (lf 3244397))) (node (node (node (lf 1335443) (lf 1117024657037197347) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 9150512897748741242926) (lf 59926403964941) (lf 59926403964941)) (node (lf 16309215443) (lf 1062972122102333528) (lf 16309215443) (lf 16309215443)) (node (lf 141303956283577) (lf 6936777505910978658346) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9731940491) (lf 117653515763736) (lf 9731940491) (lf 9731940491)) (node (lf 7852204083) (lf 1117005965339394126) (lf 7852204083) (lf 7852204083)) (node (lf 106390194929471083827036192) (lf 936825693676011532) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3187075) (lf 9002947957855609290808) (lf 3187075) (lf 3187075))) (node (node (lf 3691192343) (lf 783718697226534940) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 972882532805312532) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117024664621465828) (lf 7969795161945964691476) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3506497)) (node (node (lf 319523) (lf 117659019165736) (lf 319523) (lf 319523)) (node (lf 12175256455500754599946) (lf 936853737799548978) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303419314385) (lf 909828284765110308) (lf 141303419314385) (lf 141303419314385)) (lf 3391869))) (node (node (node (lf 13221601413) (lf 6715371526736136437776) (lf 13221601413) (lf 13221601413)) (node (lf 129754989961386) (lf 131953610063926) (lf 129754989961386) (lf 129754989961386)) (node (lf 1777813) (lf 74769341120520) (lf 1777813) (lf 1777813)) (node (lf 8389615707) (lf 8560199070791429079082) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892722831) (lf 11543085080) (lf 13892722831) (lf 13892722831)) (node (lf 7852040213) (lf 122604673597448) (lf 7852040213) (lf 7852040213)) (node (lf 1990891) (lf 7305739392490930634764) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 8707908141265799938108) (lf 3293453) (lf 3293453))) (node (node (lf 84628054144109948558278664) (lf 102262903357468) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738221912093) (lf 103360468844580) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040943819) (lf 7453331363877431509012) (lf 16040943819) (lf 16040943819)) (lf 3293515)) (node (node (lf 57727112241189) (lf 9150368781461153497132) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906463885) (lf 1004413779926663224) (lf 15906463885) (lf 15906463885)) (node (lf 16443662547) (lf 936856480001851428) (lf 16443662547) (lf 16443662547)) (lf 89619862126608))) (node (node (node (lf 79790579942186610048679940) (lf 95667175669776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7583686697) (lf 1015872) (lf 7583686697) (lf 7583686697)) (node (lf 119311441748167) (lf 6789203534629336137736) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056887) (lf 7674728338052042227762) (lf 1056887) (lf 1056887))) (node (node (lf 114908697059465) (lf 12482723864) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 122604942049292) (lf 8120639543) (lf 8120639543)) (node (lf 16443580645) (lf 8707745985290935238668) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 9002983993249698086980) (lf 3490079) (lf 3490079))) (node (node (lf 10478020867438799912972) (lf 136347495694364) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1564855) (lf 122606955348006) (lf 1564855) (lf 1564855)) (node (lf 16175177957) (lf 9002956945263654748180) (lf 16175177957) (lf 16175177957)) (lf 3375457)) (node (node (lf 128105521160329) (lf 113261241024556) (lf 128105521160329) (lf 128105521160329)) (node (lf 61028197556239) (lf 1062972120223285308) (lf 61028197556239) (lf 61028197556239)) (node (lf 8121147507) (lf 945870276460675108) (lf 8121147507) (lf 8121147507)) (lf 11544059948)))) (node (node (node (node (lf 155655) (lf 13825761358) (lf 155655) (lf 155655)) (node (lf 6862972516324592599178) (lf 11677466670) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448465) (lf 1004418179181199434) (lf 14027448465) (lf 14027448465)) (node (lf 66527500640313) (lf 936849882931986470) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13624254603) (lf 963849491537641488) (lf 13624254603) (lf 13624254603)) (node (lf 63225878470707) (lf 136353804124246) (lf 63225878470707) (lf 63225878470707)) (node (lf 12765696389844703002650) (lf 6936642381429482881036) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8658067569) (lf 7969876246530466807864) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161207443) (lf 117656066375704) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475176) (lf 860285395295158292) (lf 136351858475176) (lf 136351858475176)) (node (lf 1908841) (lf 828743699055034388) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 2214830105) (lf 819747495453573160) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 1004410480452206634) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129856913489) (lf 972870983906312228) (lf 62129856913489) (lf 62129856913489)) (lf 3457393))) (node (node (node (lf 2483101701) (lf 79169132363792) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 95665833902126) (lf 4094009357) (lf 4094009357)) (node (lf 1089988771729391762) (lf 1099005867393450088) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956185305) (lf 9002839863767970807850) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11611021453) (lf 774711497837576216) (lf 11611021453) (lf 11611021453)) (node (lf 3422855189) (lf 9150666042126304673878) (lf 3422855189) (lf 3422855189)) (node (lf 942187) (lf 1098955282677268492) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 9003074058645175894072) (lf 3285391) (lf 3285391))) (node (node (lf 14429642899) (lf 1080956277062172700) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 1062972117538930708) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117024664621449384) (lf 6936804515414115024916) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195205)) (node (node (lf 1466531) (lf 11275305000) (lf 1466531) (lf 1466531)) (node (lf 13893197963) (lf 1004421476105519154) (lf 13893197963) (lf 13893197963)) (node (lf 1153054011731837136) (lf 1062950674377408548) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 756683908678221840) (lf 2617319431) (lf 2617319431)) (node (lf 3154468903) (lf 1080966172667019322) (lf 3154468903) (lf 3154468903)) (node (lf 2007237) (lf 909801896485879816) (lf 2007237) (lf 2007237)) (node (lf 16846315707) (lf 9003074050948594499626) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 1116987273641295896) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 1004406080123928584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876069) (lf 8560117989505461846028) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 8707755023276515573828) (lf 3375385) (lf 3375385))) (node (node (lf 84628054252200188107194376) (lf 136347495432220) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 122608834625572) (lf 8389107757) (lf 8389107757)) (node (lf 15772246187) (lf 9002857866071852417044) (lf 15772246187) (lf 15772246187)) (lf 3490127)) (node (node (lf 31338833174537) (lf 819749696624312364) (lf 31338833174537) (lf 31338833174537)) (node (lf 1941713) (lf 1004421476508172344) (lf 1941713) (lf 1941713)) (node (lf 16846315731) (lf 1098986069003108388) (lf 16846315731) (lf 16846315731)) (lf 10939269144))) (node (node (node (lf 9740061028098951421956) (lf 8855256889685120040976) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4362444841) (lf 1117010363385823296) (lf 4362444841) (lf 4362444841)) (node (lf 8191327264458147414166) (lf 7674674271766769500168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138689183988937637950) (lf 9002902918560800620594) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 114909770817673) (lf 131948912050200) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772715033) (lf 1004403881369075724) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443547845) (lf 8560226075896518934540) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 8707836089169320017990) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572614215221262) (lf 6715389554328785485864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 105015977410598) (lf 565315) (lf 565315)) (node (lf 1080994218402152620) (lf 9003074038853966594068) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3490145)) (node (node (lf 127555698237576) (lf 136350985551916) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405666967751) (lf 1004411581708681284) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130803) (lf 1098992666072973348) (lf 16712130803) (lf 16712130803)) (lf 1080958479508570156)))) (node (node (node (node (lf 1204357) (lf 1597536) (lf 1204357) (lf 1204357)) (node (lf 8633913991695749628042) (lf 1116988373153087534) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 1004418179583852624) (lf 1728595) (lf 1728595)) (node (lf 113643491687329514818043960) (lf 936852081955274790) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7453250302387237781643) (lf 1116971880478933008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 16643981402) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 778331) (lf 9002677717688710758412) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 7969885253729721565240) (lf 8658034785) (lf 8658034785))) (node (node (lf 7748434236364146507923) (lf 8322236440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 860290892853379092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196222757368004648) (lf 6789167512429386874900) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391803)) (node (node (lf 2214797329) (lf 102265856147496) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 1062972119015325738) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584194641) (lf 882803388063301668) (lf 7584194641) (lf 7584194641)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 1116971880478343184) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723173) (lf 12214337590) (lf 59927477723173) (lf 59927477723173)) (node (lf 14564352149) (lf 6789032397843495747592) (lf 14564352149) (lf 14564352149)) (node (lf 9445854497302812360920) (lf 7674692304856976687146) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3154255887) (lf 927833887449874456) (lf 3154255887) (lf 3154255887)) (node (lf 4094107669) (lf 131949717749856) (lf 4094107669) (lf 4094107669)) (node (lf 1892581) (lf 6789167508031340363788) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 8707755018878469062716) (lf 3350935) (lf 3350935))) (node (node (lf 963870385950048390) (lf 1080958476085461020) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 14965588004) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315742795) (lf 7674674278363839266836) (lf 7315742795) (lf 7315742795)) (lf 3342661)) (node (node (lf 88858040197222780681601030) (lf 92367299018792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1712331) (lf 1062972119552196658) (lf 1712331) (lf 1712331)) (node (lf 7986913395) (lf 909830483788398628) (lf 7986913395) (lf 7986913395)) (lf 3506559))) (node (node (node (lf 9597689991) (lf 6715389541134645952528) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260750) (lf 136351925076026) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070428668052) (lf 1062924286098178056) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 70926889558125) (lf 7969822200036403380274) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1140973581) (lf 927837185984806936) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974287311026) (lf 1004418174752014344) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 7047258149) (lf 7305757406889440149516) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 9002920942854914785348) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 786460) (lf 6107389979) (lf 6107389979)) (node (lf 12685099180) (lf 118760074313764) (lf 12685099180) (lf 12685099180)) (node (lf 110016824881924623630630956) (lf 8707745989688981749780) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293523)) (node (node (lf 2751766537) (lf 8855274919476792344620) (lf 2751766537) (lf 2751766537)) (node (lf 1613965) (lf 882810542942093372) (lf 1613965) (lf 1613965)) (node (lf 2007157) (lf 1044943972181000228) (lf 2007157) (lf 2007157)) (lf 8321785880))) (node (node (node (lf 756683911430455428) (lf 1080943082922835984) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583834157) (lf 8322285632) (lf 7583834157) (lf 7583834157)) (node (lf 1777753) (lf 8707709954294892953608) (lf 1777753) (lf 1777753)) (node (lf 2105567) (lf 9002983983354093436978) (lf 2105567) (lf 2105567))) (node (node (lf 936836693155233932) (lf 14362001432) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8120705081) (lf 1004411577950584844) (lf 8120705081) (lf 8120705081)) (node (lf 7047274535) (lf 9003074034455920082956) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 8707836091368343273546) (lf 3211559) (lf 3211559))) (node (node (lf 1564833) (lf 774711501327269928) (lf 1564833) (lf 1564833)) (node (lf 1614019) (lf 122609103093798) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 111055640772644) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 58827026554891) (lf 94564443177004) (lf 58827026554891) (lf 58827026554891)) (node (lf 8191291231262545068174) (lf 1004418178778546244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880279) (lf 1062968266563715108) (lf 16577880279) (lf 16577880279)) (lf 1080963977066709046)))) (node (node (node (node (lf 1335431) (lf 1597564) (lf 1335431) (lf 1335431)) (node (lf 3020251149) (lf 11677728814) (lf 3020251149) (lf 3020251149)) (node (lf 12470512453668972421186) (lf 1044957723190165586) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 136905775554745) (lf 972891874627551270) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9887652997286160605194) (lf 94560953008152) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8929061901273685835922) (lf 136355548954736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827023) (lf 846753699786424332) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 7748569360841078079544) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946329093) (lf 1117024657037197336) (lf 1946329093) (lf 1946329093)) (node (lf 138001394393267) (lf 1004411578487455764) (lf 138001394393267) (lf 138001394393267)) (node (lf 136905372803301) (lf 6789203541226405904404) (lf 136905372803301) (lf 136905372803301)) (lf 3350935)) (node (node (lf 6509830161) (lf 1080956277062369320) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 1004406082942500914) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507192107241) (lf 1098976173398310948) (lf 132507192107241) (lf 132507192107241)) (lf 3539321))) (node (node (node (lf 9463472261) (lf 79171279880208) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884139) (lf 1116992771199598646) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443400389) (lf 6789068426640514777096) (lf 16443400389) (lf 16443400389)) (node (lf 9445854497302006923448) (lf 7453367404769078444074) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5301985295) (lf 1080956277062172696) (lf 5301985295) (lf 5301985295)) (node (lf 7852204053) (lf 14965792806) (lf 7852204053) (lf 7852204053)) (node (lf 1876131) (lf 8707628891700623392780) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 8707800054874742849596) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846101) (lf 1080959575597105180) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860061) (lf 105015708942372) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040960235) (lf 8707691946493453205524) (lf 16040960235) (lf 16040960235)) (lf 3293511)) (node (node (lf 1384489) (lf 783720897457799212) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 1004406083345154104) (lf 15906463941) (lf 15906463941)) (node (lf 8255332435) (lf 1062952873400696868) (lf 8255332435) (lf 8255332435)) (lf 837759150552727568))) (node (node (node (lf 13355901063) (lf 8855211853688846254096) (lf 13355901063) (lf 13355901063)) (node (lf 3154485265) (lf 737344) (lf 3154485265) (lf 3154485265)) (node (lf 48934106587159) (lf 972852292208607240) (lf 48934106587159) (lf 48934106587159)) (node (lf 14020102025499227553852) (lf 7674692309255023198258) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5435957261) (lf 100059853537304) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 1099000913752653832) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 8560136003903971360780) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 8707800059272789360708) (lf 3359007) (lf 3359007))) (node (node (lf 33537050976269) (lf 963883575726948380) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 129755190755364) (lf 532543) (lf 532543)) (node (lf 13429788193594314358828) (lf 7969903248337021779988) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359067)) (node (node (lf 57727112224777) (lf 94564442964012) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 1004418178241675324) (lf 1695823) (lf 1695823)) (node (lf 16712114419) (lf 972888576092618788) (lf 16712114419) (lf 16712114419)) (lf 774711505823563816))) (node (node (node (lf 1138699) (lf 117657408552976) (lf 1138699) (lf 1138699)) (node (lf 7583637521) (lf 117661569302606) (lf 7583637521) (lf 7583637521)) (node (lf 66526963769369) (lf 7969876220142187741192) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023663) (lf 7674692312553558081592) (lf 2023663) (lf 2023663))) (node (node (lf 3422724115) (lf 1015832) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 1098983321835044876) (lf 35737953443865) (lf 35737953443865)) (node (lf 7986798631) (lf 882786895388770324) (lf 7986798631) (lf 7986798631)) (node (lf 3162411) (lf 8707908152260916215888) (lf 3162411) (lf 3162411))) (node (node (lf 1826971) (lf 6715398561528040243240) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 127558314950694) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 127550328455204) (lf 16175194287) (lf 16175194287)) (lf 3309929)) (node (node (lf 102816082665643) (lf 1116987273641721900) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 1062957277017636932) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 1099008059235991588) (lf 16577650871) (lf 16577650871)) (lf 1335360))))) (node (node (node (node (node (lf 286725) (lf 13087014976) (lf 286725) (lf 286725)) (node (lf 129204227498123) (lf 819750793988456494) (lf 129204227498123) (lf 129204227498123)) (node (lf 1513271052884099088) (lf 1044957722384859206) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 66528306077785) (lf 1098976173398310950) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5033517067) (lf 9664692240) (lf 5033517067) (lf 5033517067)) (node (lf 11216124835160998084624) (lf 13825441870) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 16644776150) (lf 8707836055084459556872) (lf 16644776150) (lf 16644776150)) (node (lf 9445859000902036996286) (lf 7453367412465659838520) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10403094675) (lf 113258019799064) (lf 10403094675) (lf 10403094675)) (node (lf 12416630952) (lf 122605478920212) (lf 12416630952) (lf 12416630952)) (node (lf 16040911047) (lf 972858889278357524) (lf 16040911047) (lf 16040911047)) (lf 3309873)) (node (node (lf 1826959) (lf 783718700582027304) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 1004400584847409194) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040714415) (lf 882798990016725028) (lf 16040714415) (lf 16040714415)) (lf 3309933))) (node (node (node (lf 7158066364012550996100) (lf 131952335093872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094009381) (lf 95663954804782) (lf 4094009381) (lf 4094009381)) (node (lf 14430134419) (lf 1098997069152944216) (lf 14430134419) (lf 14430134419)) (node (lf 136905641238745) (lf 6936804527508742930474) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11610988683) (lf 6442680344) (lf 11610988683) (lf 11610988683)) (node (lf 4094058533) (lf 9150666037728258162766) (lf 4094058533) (lf 4094058533)) (node (lf 843877) (lf 972854491231846412) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 8560262128882793775160) (lf 3195139) (lf 3195139))) (node (node (lf 5838675991) (lf 92363272028188) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 1004421474092253204) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1080992019110461608) (lf 8560090972305744085012) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3522881)) (node (node (lf 352291) (lf 11275075624) (lf 352291) (lf 352291)) (node (lf 12175328513094792527882) (lf 1004417078058942514) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9445818464107210014928) (lf 936849882931986468) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 756683906530738192) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303820) (lf 136351656640566) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443449541) (lf 828737101985251336) (lf 16443449541) (lf 16443449541)) (node (lf 8389615675) (lf 8707773023381373927466) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745222795) (lf 963864884028997656) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 122604673613832) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 7674674273965792755724) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 9003074060844199149628) (lf 3326221) (lf 3326221))) (node (node (lf 84628054252200188107210772) (lf 524316) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311917) (lf 122608163455012) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943787) (lf 7674692292762348781588) (lf 16040943787) (lf 16040943787)) (lf 3342667)) (node (node (lf 3825541159) (lf 783720901484331052) (lf 3825541159) (lf 3825541159)) (node (lf 1712325) (lf 1004417078461595704) (lf 1712325) (lf 1712325)) (node (lf 16443662515) (lf 972885277557686308) (lf 16443662515) (lf 16443662515)) (lf 1080953530431176720))) (node (node (node (lf 9739988966106397196292) (lf 8855220860888101011472) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4362461201) (lf 1080977167783411776) (lf 4362461201) (lf 4362461201)) (node (lf 135804250415303) (lf 9002812823478508863496) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056879) (lf 7969876243231931924530) (lf 1056879) (lf 1056879))) (node (node (lf 88520417976457) (lf 524312) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953558569) (lf 1004396184787566604) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638241477) (lf 8707754992490189996044) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 8707908145663846449220) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 1117024657037197340) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 105015306240038) (lf 1564847) (lf 1564847)) (node (lf 132507057823917) (lf 8707836061681529323540) (lf 132507057823917) (lf 132507057823917)) (lf 3408225)) (node (node (lf 12349415560) (lf 117659287601196) (lf 12349415560) (lf 12349415560)) (node (lf 100949364644900102929432590) (lf 1098983325056270396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147479) (lf 972891874627551268) (lf 8121147479) (lf 8121147479)) (lf 13087637548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695816810658) (lf 95663551938606) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 132505178595473) (lf 1004421477716131914) (lf 132505178595473) (lf 132505178595473)) (node (lf 113643749955258445950943320) (lf 972878680487821350) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11476787339) (lf 9150548910053085855760) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 14362312790) (lf 102816619585683) (lf 102816619585683)) (node (lf 12765696389844702937114) (lf 7231790286609372577804) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8658067553) (lf 8707746009480191049784) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 6443188248) (lf 12013756563) (lf 12013756563)) (node (lf 16644513960) (lf 1004400583371014164) (lf 16644513960) (lf 16644513960)) (node (lf 13282196226605860044900) (lf 846758097832951828) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506487)) (node (node (lf 2214830097) (lf 100066832859176) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 1004411579963850794) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129722695761) (lf 1062942977795899428) (lf 62129722695761) (lf 62129722695761)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 9663873040) (lf 4630585349) (lf 4630585349)) (node (lf 7315365933) (lf 9150666020136072118318) (lf 7315365933) (lf 7315365933)) (node (lf 1777875) (lf 1099008066416705644) (lf 1777875) (lf 1777875)) (node (lf 141303956185273) (lf 7231970447087142141994) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11610988677) (lf 783718697226534936) (lf 11610988677) (lf 11610988677)) (node (lf 7852154917) (lf 1080981566635507798) (lf 7852154917) (lf 7852154917)) (node (lf 876611) (lf 828739301008523276) (lf 876611) (lf 876611)) (node (lf 3293443) (lf 7674728343549600366652) (lf 3293443) (lf 3293443))) (node (node (lf 12282159239) (lf 783720896249823260) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1098983322371915796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925227) (lf 7231952420594004721684) (lf 1925227) (lf 1925227)) (lf 3227973)) (node (node (lf 3020234789) (lf 963862685677174824) (lf 3020234789) (lf 3020234789)) (node (lf 129206509461643) (lf 1044940128856637490) (lf 129206509461643) (lf 129206509461643)) (node (lf 1153054011731804368) (lf 1098979471933243428) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3359103))) (node (node (node (lf 4764803079) (lf 8855193839290336739344) (lf 4764803079) (lf 4764803079)) (node (lf 3154436111) (lf 12482986042) (lf 3154436111) (lf 3154436111)) (node (lf 1613973) (lf 936823494652755976) (lf 1613973) (lf 1613973)) (node (lf 16846250171) (lf 6936804531906789441586) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892968591) (lf 94566321848344) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 882810539452432392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7315726437) (lf 8707691942095406694412) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 9002902928456405270596) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 8322023452) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 122609103093796) (lf 8389107741) (lf 8389107741)) (node (lf 1941613) (lf 7453367392674450538516) (lf 1941613) (lf 1941613)) (lf 3211601)) (node (node (lf 57728185999399) (lf 8855256905078282829868) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712269) (lf 1062972119954849848) (lf 1712269) (lf 1712269)) (node (lf 16846315699) (lf 909835981346619428) (lf 16846315699) (lf 16846315699)) (lf 1597464))) (node (node (node (lf 92918464454791) (lf 102264245534736) (lf 92918464454791) (lf 92918464454791)) (node (lf 3020234769) (lf 6443188288) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061571222) (lf 7969822176946659196936) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105595) (lf 9002920932959310135346) (lf 2105595) (lf 2105595))) (node (node (lf 720655664502898824) (lf 136347495432216) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 1004406080392364044) (lf 66524279136281) (lf 66524279136281)) (node (lf 1099008067021611204) (lf 8707800028486463782924) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309861) (lf 7969930299621600002122) (lf 3309861) (lf 3309861))) (node (node (lf 1319067) (lf 774711499179786280) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 122608163455014) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 101158828163108) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 127555698237576) (lf 11543740460) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532717255) (lf 909834889686761540) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 1062964968028782628) (lf 16712130791) (lf 16712130791)) (lf 94568939749420)))) (node (node (node (node (lf 1335429) (lf 16107462768) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 95665833639982) (lf 1417261) (lf 1417261)) (node (lf 63228026216531) (lf 1044957723055947856) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445145505848) (lf 1062952873400696870) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1155085) (lf 79173159485456) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322978) (lf 16107044960) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778327) (lf 76968364376076) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 7674755362948341383224) (lf 8658034753) (lf 8658034753))) (node (node (lf 1220629) (lf 131948912312344) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1004406080929234964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136905372803303) (lf 6936741465019331723284) (lf 136905372803303) (lf 136905372803303)) (lf 3440955)) (node (node (lf 4362346521) (lf 11274813480) (lf 4362346521) (lf 4362346521)) (node (lf 963883583311200390) (lf 860288695843356722) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8657969257) (lf 936846584397053988) (lf 8657969257) (lf 8657969257)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 79173158895632) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 963870381587300406) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728709) (lf 6936606350433440595976) (lf 1728709) (lf 1728709)) (node (lf 9445854497302812360888) (lf 8560136020396645777450) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5301739535) (lf 963862685005709336) (lf 5301739535) (lf 5301739535)) (node (lf 7852236857) (lf 1117024657305698416) (lf 7852236857) (lf 7852236857)) (node (lf 1925349) (lf 6936741460621285212172) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 8707773033276978577468) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 95661806960668) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723839311931) (lf 122606955348004) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315742763) (lf 7748461254658811691028) (lf 7315742763) (lf 7315742763)) (lf 3162439)) (node (node (lf 88859811120685952419553314) (lf 1080956277868068904) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906513099) (lf 1098983324385181746) (lf 15906513099) (lf 15906513099)) (node (lf 7852679251) (lf 936852081955274788) (lf 7852679251) (lf 7852679251)) (lf 3539327))) (node (node (node (lf 10134560903) (lf 6862963493724590800912) (lf 10134560903) (lf 10134560903)) (node (lf 130854635823246) (lf 12483264570) (lf 130854635823246) (lf 130854635823246)) (node (lf 1761367) (lf 1098953083654012936) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 8707691962986127622194) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1140973577) (lf 95663954444312) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651925142) (lf 1004421473286946824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852630117) (lf 7453331359479384997900) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 7748569367438147846212) (lf 3440925) (lf 3440925))) (node (node (lf 12550627475) (lf 16107044892) (lf 12550627475) (lf 12550627475)) (node (lf 1548474) (lf 122610042732580) (lf 1548474) (lf 1548474)) (node (lf 13429734148749317144620) (lf 9002893894868871446548) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359063)) (node (node (lf 7046766629) (lf 11543248940) (lf 7046766629) (lf 7046766629)) (node (lf 15906414733) (lf 1004410481660166204) (lf 15906414733) (lf 15906414733)) (node (lf 8389566579) (lf 1062958370958917668) (lf 8389566579) (lf 8389566579)) (lf 8322048024))) (node (node (node (lf 92368171745412) (lf 1116971880478670864) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583670289) (lf 1117024657037197376) (lf 7583670289) (lf 7583670289)) (node (lf 66526963769431) (lf 7305793433487435923464) (lf 66526963769431) (lf 66526963769431)) (node (lf 2105535) (lf 9003056040948131495986) (lf 2105535) (lf 2105535))) (node (node (lf 936836693155233928) (lf 786456) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825541145) (lf 1004418175020449804) (lf 3825541145) (lf 3825541145)) (node (lf 7449927751) (lf 801722100888141844) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 8560262142076933308496) (lf 3227943) (lf 3227943))) (node (node (lf 1826977) (lf 8855211866882985787432) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 122609505796134) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 114354578309156) (lf 16175194347) (lf 16175194347)) (lf 3178857)) (node (node (lf 90068884532267570048622626) (lf 1080958476085837868) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092566125297806) (lf 1004421477313478724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880247) (lf 1098997064119549988) (lf 16577880247) (lf 16577880247)) (lf 102265520652346)))) (node (node (node (node (lf 1204363) (lf 113260637192270) (lf 1204363) (lf 1204363)) (node (lf 7315234859) (lf 131953073193006) (lf 7315234859) (lf 7315234859)) (node (lf 12470404365078690807826) (lf 1062972121699680338) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775456473) (lf 1044949469739221030) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 9887652997285959254020) (lf 95660598853656) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4094107699) (lf 16107143280) (lf 4094107699) (lf 4094107699)) (node (lf 70925010280529) (lf 882782497342259212) (lf 70925010280529) (lf 70925010280529)) (node (lf 17249018097) (lf 7969930289725995352120) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182728842672787832836) (lf 131949717749784) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399583387) (lf 1004413777510744084) (lf 103916399583387) (lf 103916399583387)) (node (lf 132506789388457) (lf 6936777493816350752788) (lf 132506789388457) (lf 132506789388457)) (lf 3375425)) (node (node (lf 6510092321) (lf 1116985074618204200) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 882810542271004722) (lf 1663051) (lf 1663051)) (node (lf 132507192074449) (lf 846777889042399268) (lf 132507192074449) (lf 132507192074449)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 1116971880478375952) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 100063880151094) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443400341) (lf 6936642379230459625480) (lf 16443400341) (lf 16443400341)) (node (lf 9445854496202495295672) (lf 7674728333653995716650) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 9731956875) (lf 783720896249823256) (lf 9731956875) (lf 9731956875)) (node (lf 4093943829) (lf 127558314950719) (lf 4093943829) (lf 4093943829)) (node (lf 1925351) (lf 9002812825677532119052) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 9002947960054632546364) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 1116988373152940060) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362575917) (lf 122607894986788) (lf 4362575917) (lf 4362575917)) (node (lf 16846266603) (lf 9002839851673342902292) (lf 16846266603) (lf 16846266603)) (lf 3342663)) (node (node (lf 2751782949) (lf 95669054717996) (lf 2751782949) (lf 2751782949)) (node (lf 13624713357) (lf 882810542673657912) (lf 13624713357) (lf 13624713357)) (node (lf 7718199347) (lf 1098981670956531748) (lf 7718199347) (lf 7718199347)) (lf 89619861864464))) (node (node (node (lf 891795199122014343) (lf 9150359758868735950864) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 7583686701) (lf 786496) (lf 7583686701) (lf 7583686701)) (node (lf 65426781003847) (lf 1044909887320277000) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020088513050675347516) (lf 7969840214434912895026) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5435957257) (lf 12214255640) (lf 5435957257) (lf 5435957257)) (node (lf 4362543159) (lf 860268902083624972) (lf 4362543159) (lf 4362543159)) (node (lf 7852564517) (lf 8707709956493916209164) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 9002947964452679057476) (lf 3408159) (lf 3408159))) (node (node (lf 85835946946058649289785356) (lf 117654187327516) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 129757338239012) (lf 516155) (lf 516155)) (node (lf 16175177963) (lf 9002920916466635718676) (lf 16175177963) (lf 16175177963)) (lf 3391835)) (node (node (lf 3825541129) (lf 1080958476085624876) (lf 3825541129) (lf 3825541129)) (node (lf 44535523139655) (lf 972882535489667132) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712114405) (lf 1044946171204288548) (lf 16712114405) (lf 16712114405)) (lf 92369916002344))) (node (node (node (lf 1006739467) (lf 9664413712) (lf 1006739467) (lf 1006739467)) (node (lf 7583834129) (lf 13825163342) (lf 7583834129) (lf 7583834129)) (node (lf 1549304248956297302) (lf 9002893888271801679880) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2023647) (lf 7969840217733447778360) (lf 2023647) (lf 2023647))) (node (node (lf 5570207763) (lf 963883575726948376) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023593) (lf 1099000914021089292) (lf 66524816023593) (lf 66524816023593)) (node (lf 6912794663) (lf 891794094777729044) (lf 6912794663) (lf 6912794663)) (node (lf 3195179) (lf 9003074071839315427408) (lf 3195179) (lf 3195179))) (node (node (lf 1237135) (lf 6862972514117985091624) (lf 1237135) (lf 1237135)) (node (lf 178127595151426) (lf 129757338239014) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943823) (lf 129749620146212) (lf 16040943823) (lf 16040943823)) (lf 3342697)) (node (node (lf 96218878664843) (lf 94566322274348) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192783) (lf 1062972120760156228) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150697582724241866934) (lf 846770192460890150) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 548928))))) (node (node (node (node (node (lf 548869) (lf 136350381572160) (lf 548869) (lf 548869)) (node (lf 102816082649227) (lf 8855256906177794457646) (lf 102816082649227) (lf 102816082649227)) (node (lf 12396716473473078771728) (lf 1062972120894373958) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 66528305946681) (lf 846777889042399270) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9597722763) (lf 8855364976076177129488) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 14362083414) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 666609713080860684) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105473) (lf 7674728341350577111096) (lf 2105473) (lf 2105473))) (node (node (lf 12013707411) (lf 117654187327512) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475176) (lf 860280997248581652) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781959) (lf 1062930883167944724) (lf 16577781959) (lf 16577781959)) (lf 3326257)) (node (node (lf 8191210140627507527822) (lf 8855220874082240544808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1613957) (lf 1004403883382341674) (lf 1613957) (lf 1613957)) (node (lf 8855513644349823500462) (lf 909820588183601188) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342701))) (node (node (node (lf 872488965) (lf 79166716444688) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 1080959575597514798) (lf 3020201997) (lf 3020201997)) (node (lf 16309182611) (lf 1099000919121363032) (lf 16309182611) (lf 16309182611)) (node (lf 136905641238713) (lf 7231952432688632627242) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 95117487743109) (lf 136347495137304) (lf 95117487743109) (lf 95117487743109)) (node (lf 4094058517) (lf 1080981565830070358) (lf 4094058517) (lf 4094058517)) (node (lf 876645) (lf 1044912086343516172) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 8707836081472738623544) (lf 3219847) (lf 3219847))) (node (node (lf 5838921751) (lf 11274616860) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 1044940126843371540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117020816129425576) (lf 8707664924895688933396) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3547567)) (node (node (lf 417827) (lf 131952670539816) (lf 417827) (lf 417827)) (node (lf 12175328519691862294538) (lf 1004418177570586674) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1153054011731837160) (lf 972878680487821348) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3441021))) (node (node (node (lf 882786900221427845) (lf 92368640737296) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129754989961356) (lf 12214829110) (lf 129754989961356) (lf 129754989961356)) (node (lf 14564237461) (lf 846751500763168776) (lf 14564237461) (lf 14564237461)) (node (lf 8255332443) (lf 7969930282029413957674) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892706443) (lf 94564442800152) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 1004400582565707784) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990819) (lf 7748461250260765179916) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 7674737355146901635140) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252196339615170568) (lf 6442975260) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 107764957872164) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846250187) (lf 8560136008302017871892) (lf 16846250187) (lf 16846250187)) (lf 3359055)) (node (node (lf 2751782921) (lf 819749694476828716) (lf 2751782921) (lf 2751782921)) (node (lf 15906513093) (lf 1004418177973239864) (lf 15906513093) (lf 15906513093)) (node (lf 16577880275) (lf 1044942872669356068) (lf 16577880275) (lf 16577880275)) (lf 94568939094040))) (node (node (node (lf 9740061023700435124228) (lf 819734301314039824) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7583834159) (lf 1117005965339246656) (lf 7583834159) (lf 7583834159)) (node (lf 119311441649815) (lf 6936804508817045258248) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 8707746006181656166450) (lf 1007735) (lf 1007735))) (node (node (lf 114908697043081) (lf 117653516058648) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737953558553) (lf 860285394758287372) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443613413) (lf 7674755338759085572108) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 9003074065242245660740) (lf 3178789) (lf 3178789))) (node (node (lf 221207) (lf 131949717749788) (lf 221207) (lf 221207)) (node (lf 4362575929) (lf 122607492284454) (lf 4362575929) (lf 4362575929)) (node (lf 16175177901) (lf 9002983966861419020308) (lf 16175177901) (lf 16175177901)) (lf 3440993)) (node (node (lf 15570763945) (lf 11543511084) (lf 15570763945) (lf 15570763945)) (node (lf 100949364644899552838074382) (lf 1099000917242314812) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147447) (lf 1044949469739221028) (lf 8121147447) (lf 8121147447)) (lf 963877534184423468)))) (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 95663954591790) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948497) (lf 1044957722653294666) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955258445950943288) (lf 1044936275599491110) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11476885643) (lf 79171280388112) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 786522) (lf 133603213631667) (lf 133603213631667)) (node (lf 1826911) (lf 7674512144379207122956) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 9002893914660080746552) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161240211) (lf 131948912263192) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 860288693830090772) (lf 1531963) (lf 1531963)) (node (lf 108807751488355205487820840) (lf 972858889278373908) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871)) (node (node (lf 4362346525) (lf 819747497601056808) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 1004418177033715754) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194665) (lf 828760191729549348) (lf 7584194665) (lf 7584194665)) (lf 3277173))) (node (node (node (lf 1409392645) (lf 963849490866044944) (lf 1409392645) (lf 1409392645)) (node (lf 7315234829) (lf 1116988373421981742) (lf 7315234829) (lf 7315234829)) (node (lf 14564352197) (lf 5460866824533992112136) (lf 14564352197) (lf 14564352197)) (node (lf 141303956054201) (lf 7305757423382114566186) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 774698310208405636) (lf 92363272028184) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7852154901) (lf 136347495694426) (lf 7852154901) (lf 7852154901)) (node (lf 942115) (lf 846753699786440716) (lf 942115) (lf 942115)) (node (lf 3318163) (lf 8707746011679214305340) (lf 3318163) (lf 3318163))) (node (node (lf 14429642887) (lf 94562295316508) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 1099000914557960212) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 7305739396888977145876) (lf 7449976939) (lf 7449976939)) (lf 3260741)) (node (node (lf 88255274378863047984037892) (lf 1080956277062631464) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 1044957721042681906) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011597586640) (lf 882808885621522468) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3383707))) (node (node (node (lf 4764917767) (lf 9150341744470226436112) (lf 4764917767) (lf 4764917767)) (node (lf 104465350082702) (lf 12483035194) (lf 104465350082702) (lf 104465350082702)) (node (lf 2007189) (lf 972852292208590856) (lf 2007189) (lf 2007189)) (node (lf 138004951548090) (lf 7231952437086679138354) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 7600842263877932630150) (lf 95661806960664) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 1004410478170505224) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852597349) (lf 9002839847275296391180) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 7969903274725300846660) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 13825064988) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 122609505796132) (lf 68723570745373) (lf 68723570745373)) (node (lf 68726792478765) (lf 7674728321559367811092) (lf 68726792478765) (lf 68726792478765)) (lf 3162451)) (node (node (lf 57727112241161) (lf 9150404810258172526636) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513037) (lf 1098983324787834936) (lf 15906513037) (lf 15906513037)) (node (lf 16309182643) (lf 936857579513495588) (lf 16309182643) (lf 16309182643)) (lf 131952334995480))) (node (node (node (lf 92918464454789) (lf 9664200720) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583670313) (lf 131948912312384) (lf 7583670313) (lf 7583670313)) (node (lf 9076798002144061472918) (lf 8560117987306438590472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105591) (lf 7969930286427460468786) (lf 2105591) (lf 2105591))) (node (node (lf 7674566190327676371080) (lf 8322023448) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4362543145) (lf 882810539720867852) (lf 4362543145) (lf 4362543145)) (node (lf 1892455) (lf 8707836057283482812428) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 8560226109981379395658) (lf 3326245) (lf 3326245))) (node (node (lf 1319063) (lf 94569274638376) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 122608700391462) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 103358119854116) (lf 7584211023) (lf 7584211023)) (lf 3539297)) (node (node (lf 1400875) (lf 963864884700430380) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1004413780731969604) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 1098993765584617508) (lf 16712130775) (lf 16712130775)) (lf 11678277678)))) (node (node (node (node (lf 1138823) (lf 16107724912) (lf 1138823) (lf 1138823)) (node (lf 3020251173) (lf 113261375242286) (lf 3020251173) (lf 3020251173)) (node (lf 50033618214931) (lf 1098992671106433104) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955257345633878072) (lf 1098981670956531750) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9887580933094851559428) (lf 9150666003643397701648) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089971177395601554) (lf 16643981408) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778319) (lf 765688905285795852) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 7969903268128231079992) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677893651) (lf 136347495694360) (lf 1677893651) (lf 1677893651)) (node (lf 103916399648939) (lf 882810540257738772) (lf 103916399648939) (lf 103916399648939)) (node (lf 132506789404841) (lf 8707628896098669903892) (lf 132506789404841) (lf 132506789404841)) (lf 3506491)) (node (node (lf 6509830169) (lf 927833887450071080) (lf 6509830169) (lf 6509830169)) (node (lf 1035941177349128326) (lf 1004403883919212594) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161873) (lf 972875381952888868) (lf 7584161873) (lf 7584161873)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 79169132396560) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723149) (lf 100062001102902) (lf 59927477723149) (lf 59927477723149)) (node (lf 2007251) (lf 7969624018563054534664) (lf 2007251) (lf 2007251)) (node (lf 9445854497302812229816) (lf 8707709972986590625834) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5301723147) (lf 92365016858648) (lf 5301723147) (lf 5301723147)) (node (lf 3825508373) (lf 122605479125012) (lf 3825508373) (lf 3825508373)) (node (lf 1990885) (lf 7453250294686092181516) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 7969930291925018607676) (lf 3211529) (lf 3211529))) (node (node (lf 48930482233365) (lf 11677319196) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094124061) (lf 105015306240036) (lf 4094124061) (lf 4094124061)) (node (lf 8255266891) (lf 7969822183543728963604) (lf 8255266891) (lf 8255266891)) (lf 3211591)) (node (node (lf 88859811084653856798556166) (lf 6715398563727063498796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415693) (lf 1099000916571226162) (lf 14027415693) (lf 14027415693)) (node (lf 7852679219) (lf 972880879511109668) (lf 7852679219) (lf 7852679219)) (lf 89619861569552))) (node (node (node (lf 13355786375) (lf 774698305040252944) (lf 13355786375) (lf 13355786375)) (node (lf 3154485289) (lf 13825065024) (lf 3154485289) (lf 3154485289)) (node (lf 48934106587207) (lf 828737101985267720) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419772) (lf 9002839868166017318962) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1140957193) (lf 1116988373152940056) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974287310998) (lf 1044957718224109576) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 7315693637) (lf 7674692288364302270476) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 7969930296323065118788) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 16643981340) (lf 12550627467) (lf 12550627467)) (node (lf 12685099180) (lf 127556167467044) (lf 12685099180) (lf 12685099180)) (node (lf 13429788193594314407980) (lf 7969885233938512265236) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424599)) (node (node (lf 31338833158153) (lf 927836086473326636) (lf 31338833158153) (lf 31338833158153)) (node (lf 1941645) (lf 1004411581171810364) (lf 1941645) (lf 1941645)) (node (lf 8389599349) (lf 936859778536783908) (lf 8389599349) (lf 8389599349)) (lf 94568939094044))) (node (node (node (lf 92368641532038) (lf 79173159223312) (lf 92368641532038) (lf 92368641532038)) (node (lf 4362412049) (lf 131949717749824) (lf 4362412049) (lf 4362412049)) (node (lf 53332287348761) (lf 7674728314962298044424) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056439) (lf 9003074055346641010738) (lf 2056439) (lf 2056439))) (node (node (lf 936836693155217544) (lf 16107044888) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8120639529) (lf 1004421473555382284) (lf 8120639529) (lf 8120639529)) (node (lf 7449927719) (lf 828743699055018004) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 8707836094666878156880) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 9150359772062875484200) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 122609640030246) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 115454224154660) (lf 16175194343) (lf 16175194343)) (lf 3211625)) (node (node (lf 90068884478223274941366282) (lf 1116987273641672748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 1044942878508122180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577781975) (lf 1062977062656868388) (lf 16577781975) (lf 16577781975)) (lf 1080966176089964602)))) (node (node (node (node (lf 1335435) (lf 1080977171206242382) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 136351119769646) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512451469747699730) (lf 1099000918718709842) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775456441) (lf 1044953867785797670) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9887652997286160605188) (lf 4295196696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3825623077) (lf 16644014200) (lf 3825623077) (lf 3825623077)) (node (lf 12987084341976450662432) (lf 891789696731217932) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17249009904) (lf 8560226100085774745656) (lf 17249009904) (lf 17249009904))) (node (node (lf 10000416900) (lf 136347764326424) (lf 10000416900) (lf 10000416900)) (node (lf 138001394393259) (lf 1004417076045676564) (lf 138001394393259) (lf 138001394393259)) (node (lf 136904835899561) (lf 7231925398996240449556) (lf 136904835899561) (lf 136904835899561)) (lf 3408193)) (node (node (lf 1319056) (lf 92367298756648) (lf 1319056) (lf 1319056)) (node (lf 58829979639883) (lf 1004410480989077554) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303419347177) (lf 882806686598234148) (lf 141303419347177) (lf 141303419347177)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 6346436645261274316816) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884109) (lf 117659958689846) (lf 130304812884109) (lf 130304812884109)) (node (lf 1777861) (lf 7231790284410349322248) (lf 1777861) (lf 1777861)) (node (lf 8389615731) (lf 7969876238833885413418) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956871) (lf 819749693805658136) (lf 9731956871) (lf 9731956871)) (node (lf 7852236837) (lf 1004379691844468744) (lf 7852236837) (lf 7852236837)) (node (lf 1990887) (lf 6936804511016068513804) (lf 1990887) (lf 1990887)) (node (lf 3195149) (lf 8560262131081817030716) (lf 3195149) (lf 3195149))) (node (node (lf 48932092846089) (lf 95665833492508) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575901) (lf 103358321360932) (lf 4362575901) (lf 4362575901)) (node (lf 15906726091) (lf 7231970434992514236436) (lf 15906726091) (lf 15906726091)) (lf 3162443)) (node (node (lf 31338833174565) (lf 783720899605282860) (lf 31338833174565) (lf 31338833174565)) (node (lf 1941707) (lf 1004410481391730744) (lf 1941707) (lf 1941707)) (node (lf 16577896691) (lf 891820483057057828) (lf 16577896691) (lf 16577896691)) (lf 10939924496))) (node (node (node (lf 1122313) (lf 6715398548333900709904) (lf 1122313) (lf 1122313)) (node (lf 4362461225) (lf 16107044928) (lf 4362461225) (lf 4362461225)) (node (lf 103367511432038939215151126) (lf 6936741458422261956616) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498824900668) (lf 8560136024794692288562) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 79724190736521) (lf 1080963973643681816) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655849) (lf 1004384090159480844) (lf 3825655849) (lf 3825655849)) (node (lf 6778560549) (lf 7674728317161321299980) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 8560262135479863541828) (lf 3440927) (lf 3440927))) (node (node (lf 10478020867438799962132) (lf 6443188252) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516151) (lf 134153237332004) (lf 516151) (lf 516151)) (node (lf 132507057873069) (lf 9002947938064399990804) (lf 132507057873069) (lf 132507057873069)) (lf 3490139)) (node (node (lf 7046897705) (lf 1116987273641459756) (lf 7046897705) (lf 7046897705)) (node (lf 61028331806795) (lf 1004421476776607804) (lf 61028331806795) (lf 61028331806795)) (node (lf 136355885498596) (lf 1062960569982205988) (lf 136355885498596) (lf 136355885498596)) (lf 819749701120606252))) (node (node (node (lf 1812045835) (lf 9664462864) (lf 1812045835) (lf 1812045835)) (node (lf 11215908652483279650832) (lf 13825212494) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1549304248486510616) (lf 7969903241739952013320) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2023615) (lf 8707709980683172020280) (lf 2023615) (lf 2023615))) (node (node (lf 5570256915) (lf 113255738097688) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023577) (lf 105013292859412) (lf 66524816023577) (lf 66524816023577)) (node (lf 16040927463) (lf 909808493555646484) (lf 16040927463) (lf 16040927463)) (lf 3309867)) (node (node (lf 1564823) (lf 783718698434543656) (lf 1564823) (lf 1564823)) (node (lf 178125514752004) (lf 134153237332006) (lf 178125514752004) (lf 178125514752004)) (node (lf 16040943791) (lf 134148203528228) (lf 16040943791) (lf 16040943791)) (lf 3178861)) (node (node (lf 129204361732267) (lf 9150666019036560490540) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412305) (lf 1098986074036666436) (lf 53331750412305) (lf 53331750412305)) (node (lf 2039929) (lf 909820588183601190) (lf 2039929) (lf 2039929)) (lf 1597504))))))
set_option maxRecDepth 524288 in
private def p26428 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe022acc4d50ab13d8e1ba849b09320e6a7adc61f0c5a1a1207bc08503ed03c607b817101e13d46131827910c13b9e7a884dd09b23b9a7a8cdc909aa372a77ecf511db6136c77e4f5189aa135c76e442b822210aa165c35f05953d3e276872a9e7f00b41c04f0d8eca3aa63d286d29cfb054424643f5893603341fa4e53818203c23c1c7230ed71db43b546fb80823c8c01246f18c92054c18946b786c219342ba86848d5f173c08882968d5313f4028838e8d4f0704351ce4d00ce18f637484ed8f3e1ada274c57b0b55008625b84bb0996008475284e109c6369c7538ea9034218f427482bf1cfa1abc35382ad09da394c394872d05321a8c354830f062e1bec3c18e290a6a07d413185548d5f00847528da709c23d3a31ec6ed0d5e1cc4276c0211d4a1394745836b1b4e00e47ad44e980423a942728e8b1b4e00e42718ea909c23a9c26584bb096a393410a82211e7e1bc2010c02118da369c0ed8f63099618f42748ea70452393437586a90d8213b474b8f0d0106026406c8f308c7b00846368da703b63d4475484bb096e3a2c31e82c3057e0ab469b8e7d1ca6041c14c83171c523cec6648f538082047a31ec02118da3a2c7b184ed1d2e0dbc2658f528c7318f433786389ec700ac6d344ed89da0dac7b144ed89da3d8e1dc8e8a8eab3d5c37544ed9eb61cc435786ed06f600846368f511d52142c25d84b71b4e13b40ed83c305860afc1568cc91a6e39f47298f3b020e0a6418b8e288d971d543d786ca9eb7132c1c04f4783b63932118c02701b202620d7c7350e5100860108ea709d23a2c6d38f5b035e132c1be87310d5e1bb41188cc9011238a47a1c1d5042e3932118c4cb1ea23aa40d784e91d160df439886af0dda369c7ad801d097612dc7a38e2903aa393411882ad1cfa3d0c7294f478e621abc3768da709d23a2c7a38f3a804300846d3437d86d60df2788c4b909660e5a010c54d035e3d4428584ed00423c427a4c4b10efe1e743b840218a660082788c50b0a9a3d4427681af1e7e3a5c0458cc900623c4437d86a30dce3d22788c1af1d2e024471485350a1615347a884ed1e7e068403d81f9061e3c427b0c58f0aa93c361e98cc8835f369c7a88ea9035e3c327afc2351ebb1634790c5330aa93c3625d84b905860ab469b8e53007a041c01246a785860ab469b81071ca506be0d786a71cfa12ec25a8bc91796369c0188cc91e1a38a411c8f4d04213c360d78da71c1a070c7ad8ea70346015c74984f10092092c7868f209eb713a46d380391d151a9e7a88ea9057e369a0d7c6a7035e369a7a6c05500a6003c7a6831d030d3d663968f578f261e0a7a6c0e5015d06be70681a300323d4475484cb097612dc0e181af057e0ab473e8e5305320c5c10b8e288de308cc1568f4d1c511a9e6d3804900ae3a4c37386a30de238340d184f1038606dc3538777849638a2353c0571d2613c470686e70d461bc402481a3038606dc12484bb096a083c35385691d4d1a9e70681c309961ba4353877700ae3a4c2788f558b1e14427a8c4cb09d6369c745836b00723d447a9c6ed0d5e1cc41c04f519b4e13ac745803909963d2c6d384e71e9f08a47534f4d842239f418b8e529e9707547264f4989ca3a942658e4d1e8f070c706438583f21bec351872907093d162fd813105a93d0e18b82989e83035c6364f11896e007c00e84eb1d52369c15682991ca500862748ea71b4e3cfc2728ea5099612cc03d836f078a3a742c680210aaa3c441d24f3f844208d4714808919910086010801707b60f741cb8e929e7b005c00880709e7700cc0d2821f09be06ba79cc4db006e0e1279bc59f0b361a1279ac5fb026211b2363c7890d8d3cce0b5875d0f4a1b72798c3c51d393cbe30c86210d093cb609285e502921854795c6cf0eda1e62794c5790b553c9e0b8816f04aa19ec16b40798af6095203bc079001e01da2adc61d0c561a122abc55b094e155a2d7cf23023d16a62d486710b5d3c9626485870b821a12791c1050206061a790c21d1e310fd62c283f484a70d941294f1f893616141fc4e5b8356396a789c00700063c4a37cc49b07e91ace35986f88e771d8439d4f0f9e1e1bea39fc79d0e7d1cd635187348003001400084f3036d3c763ce86fa9e371cdc3a04f19800a000c29a81f68ab319542ac47518a6a14cc71d46ab8d561d4278bc007000213c41c64f158d4e1dda39bc6a70e6d3c4e29983a48dff1bf437f4f118e7e3c3e3ce877e9e1b1bcc0db474389c613946e5424f86ca093a37ec6af0e851bce379879f0df93c2e3ce86f09e1313cc2894f07825604bc0124f05825a04a40124a3b8b5613842d64991820e0a5a470c06d00de009216fc2df05e60b74177899085bf238451d82df1339238617182f71315236e4708f0505f20b8c46d4f0591c228ec17088ec91c30bcc16e82f111c132ee1148227042e32ea781cdf3045e3292655cdfb045e32aa72dc1070b8a0a5a726c1a1035d0a8e78182a31c9930e661c8e5b053a0ac46ca4e5b9cb60a7c6da42a3854636f414f8e609e073c0c15a829d0562366a151c2a305723642726ce4d1e073c0c15482bf1b1d3c0e6d682a51cad39366ce8e4d055a3a02780c5930b2e3b0a61cce511b4a0a9473d437f86d60dfa617cf01185e009c0158c86985f3c0461c8031185d3c06014802f006a30c277fc19d06d1) (q (ReplayFast.packedGroup 6 0x4640c5815ea06b190c32d47178e2e057a819c03d00e140c609482d0a05f093c1038f04a05b0a347cd502b8e921da2378c2890de140a614483128e1f049c3875027820e0a4a812c13108dd408e24f8a239e861962387c49506ba17a414482cb0e1e19aa05ac0b50166288a7a6c68d1e9940867cd8254a03f033412a501d8bd20b2a80dc7630941406601e8071202f006408f5015819201c2793c1270bd23c9a804c66f0ce240220b0c6d902c11c5e36b8716a0271b740af501189a20e0a807c041015d40360fe8252a0170254122500784a2093c33d9006a0130954803c17d05ad3e160668f84a00b020c01983830132400e3628732a003144c7ffcf150e553ff602f850b03d53fa61b08fe89ff73d0c24f4ff982f203d27fbc54b0df13fc61008ff09feb1d743b24ff38dae1c8a7f8c28d00490c560a7833b06293fbe05582469fdb1b143c34feb8be61a127f4c64b065217262e486849fcf144c7f2cf150dd13f8e3918fe18ed6128a7efc05700e13f762a482129fb71a342504fd983f619b4338832b02f23ef218ac64506293f5e2a0820c9fab196c7e9c7890e3d3f463a586e49f47128c7d181489f9f3c543c04fcd849e09542bf82109f971bbc39940a780de029c0784fc986d23e5c0a44fc79e0a0b5a7e2c0bb07c915962b284c89f87029c05080248f571eac2384fc18ace16a27dfc64b02aa0a441964fbd83f6094a3d5c6af06591b7675486dc8db31b643d54fbb851a0b427dcc21304893d367a684a09f6f04940a44fb58a060fc27d9c6cd02953ec6321848c9f5f19ec2374fad9e1a05827d5c78309413ea627185269f2f1b3c3914f858b0a094a7bdc4e50a06149a7bac6ab0e5d3d9e321848a9ea31e243b84f4d8cb63d0e3c487649e7f1cc43704f2d80a601540c346ad8d5a1b82793c16b0dc93bfe2bc83f69cfb190c3c647b58d1a127a3d9c57b04a11c6638c876e8f6304442e782988f5f1b340a447ad802e3d323d2c3631f091e8e1b28f7a8d4f00ac353479f88f23cb23cec26b1f2d1e5e0168f748f2709ec7a8435b86b63d9a3c7c36b1e7d03de29c80f68f1b124c73e476d82e63c9a3b0c4d31e8507d60d281f483f306940fc41f7834a07da250c49109410e3e1b6838e859b0d7c16641b9834606e20dac1a3036906de0d181b68367068c0d943a586de0e92164c35f05910c461ae83108ebf0d6c77f436986b60da2393c03706fd107e1b8841e87170db41c5438d86da0e3220dc371083510761b8841c891b124c24646db8e4e1b6a392c7270e491c6639387188e1f1c9c387416b8eda05aa36bc76d0dad1d2e3b6874a8e371db43af46cf8eda1b3a006c71b00191c1e38d87068ddf1c6c37746c58e361b1235dc71b0d751ab63b086ac8d871d8436147538ec21d4a3c5c78d0f151d263c687488eaf1e5c3ab47898f4a1e8a3aec7a50eb91c4e3d287128dc71ebc37146b18f5e1ac23adc7af0eb51d1e3d787468e231ebc38847098f5e1c223b9c7890f1d1d663c487588e071e4c38146c18f261b023a6c79f0e991c063cf870089631e7425846a18f3a1a823a7c79d0e9d19ae3da866a8ee31ec433546e58f6619aa371c7ad0cd512c63b884b08dc31dcc258416b8dc605aa36fc6e102d51b6e372816a8da71b7c0b546b18db605aa006c6b100191ab6356800c8d4b1a9400646a18d42003224bc191092212843b287a50da6053c0af87a30c8a19643b187af0e220abc189c35d06250c561ae83148917124c245445f892a117a230c49508c10f9e24b83e687cb125c1f243a386de0e8a1d3c36f074d10861b88420893f124424f4f99833a3e627c5c1a91f1510ae2e7842a9e730dac79c4f1180ae3c42378c35d0de11aa61b686a880f30d9403c425186ca09421fcc49b07f1082e0d4820a841f06a4107420d835208321d7c377075d26460d5899087e7126c1f943f189360fc21fbc49b07ed0b4e1b182d285af0d8c16b42d986c60b62196c36106590c9e1b08326864b0d84192421183520842149c1ab05250a5e0d5829687330dd41cc4471893211c2237c49908dd11b624c846c85a30d8c16842d586c60b5214dc1ab05350a560d58294853306ac14c42138352084a1cdc37507350e5e1ba839687270dd41c9439586ea0e52234c49908d111ae24c846a9f0306a47c04f3589323cd2357c1ab0d5d3d161b18f449f4f138c2ef4fa5828a3e8e3b386cd8f2e1b3236ec6dd02d53e8601b83829f3f12fc2ef470b8f2e1c2a7cec57b0b4d1e4639887909f370324062802487070dac1c14f9989221a6c24f4f9784da09bc4394f899f2e3e2445882e713193e2617d8f889f2f239451982eb13293e561b280c100f13e4e27085269f2306443b7815f0db31c9c36c44a38922128a7c7c5770aea13227c6c7670f2b1e5c3ca4f8b86ee152c264432986c20ca27c4c8dd05ca23927c3c51300d21dec35cc7610d713e1616b812d00e93e0e1ba8503072d0cae1b0832a9f03152c04882109eff1a242eb865884ab0d9412a4f7d89a2144a7bdc2511ef3160c2bf84c888ff115c23f438584460e127bbc47908ee2a5a7bac4d107053dce50f8a6104ca220a7b8c0db01ba30ca7b7c3610b821714196438180660e021c2c4d70a6a0dac0d2808100660e12398c7610e613db627385de8d931c6c3644f6b897a12fc3274f69818203ca7b3c68f06d13d961b5838189ae) (ReplayFast.packedGroup 6 0x1a6c321834120ea3f4c32c406b804e035c113908f00d52b962ff849908f63c0a3b0caf909a2436c87190df07061ccc3778ae11c9a08543958f1515f2139c571876109e62b94288854121d1439612581b6a1c7439457c50dba1c62bdc57c8afd0c0a134487290db0ef61cc486f8382a1d316242b550e3a1c62be2873c3790855438e87190e583aa2b825abc51116ae019a871d0df09a20e0c3958f1521b6438624c85ff0909437e01c8ae0a1bb015c1ca50db89a23c2457150d989a2075483750d58d1a197a868c53320bb135c86a494fa0ba253a867c69d0c753d567ff8510911b07847aa488b91162232862c051036d423606d8098a0fb020c299908c9eeb15047ba5051883e002c1c74f75862e08425ffc4cd218a2ed67f28e4c9763035c5d6c08301312e66041853307492e0e2799040966f17ec8284b1783760c12589cf7507052c1e0de8e4c95cf00e482f4add86c20d4a183c29d15f60c1c5ce82ab162d0c1e589829d15f60c1c57382ab15b90c1e5858307160e2c2c1558b82961708e48414307966e0c1c58582c317692cde18382ad05562cb2183c4df00720d8459b8b0b07061ccc377907d060d2cde5cc82ab06c22ffc5d84b2782022cda183c4df00722c0c1b18e4d053e06ec0e18b0f060e189c5934b9984420aac26f803916060d8c1c187330dde393415b81bb03862e54183862717592cde2de842096270a7457d8b3717320aac5894b37853a2bec59b50cda1062e22852cafb1f970a945ce4b5f827201a25abc269036d2cde15282bd16151e6e392879a853b2bec14e907f16762cdc5a082a916be2d1c5818363060a0c240dd85ff0c4e42945ab84f31efa1dec398837c853b41fc59b829d16812ffe11f835295ff1acc3994afb95f60d841b19027052a17141aa8b5f15fe0b045a04be59e1606da57dc28715f6137c26e8bfe95f743348678be515f6433c8668be505862b725f2cfcb058600e458183830e661bbc86881bd17c9435e29a855497cb0d8472682bd042a0d445f250d58706434e7ac85549f970d841b18fcb0529426e1c18f75083d3f2e261909b160e00e458181bd042e3f2a57dcafb21a30d841b18b64a19f43345778b17219e43445c48239057a2f4a868cb03037a00d486782151c9a1b9c78e81a3049603dc1e08beca19f2c0c1b290831712085c12589bca19b0d841b19026a1370d841b2909aa19708d472650c9803a0a6a863c7550aa9431627890c38b1a1442860c4f1217f165c28850bda10a393278dc1d31c993c5e06b80989e270f747898f1b1e2d42ee12d8271142142e62c7822f0aa942de27885109f9f1334278858d0a223f3c2aa50b58d7a1cfc1d248878b5a03cc2cb80db110d42ce13490b184fa282a857c26904fa233a856c36106ca42a2855c6250a4542a612382410a82084a853c73b0dc107e678e81f8a14b429426984d1168d42965fb84df16ad428e4b4826512d9143e78a850ea09304948248f2b9e560512850c04d00d1427e26185dea13b08a47264bff86c20d8c5ff8b651739426e0448212a133020404c50979e2a144284ac54b0122084a7f0c53509611c367f0870ca127107c848c6ab0e71222e23c847b11152236446883308ee224a847c63d1c99423637386ed0dd61cfc3618f57074a02642008554a11716342aa508980ae0e62042c0850a720e9a843c1110b9e0a6a2a9cf570aa542168408098a1070d841b2907a9faf0d841b28fd69663103c0794b0396062cc25b5c4cd1ec12d962e2829496072c0c5b282a520fe2daa840c6c10dd541fe1b08354a0fb08541a8507b8112082a145c28b096141e63748f150dd63d5c26982290b1e1554254850ea0ef13c47be4b7f8b7a040420f4b0386c20d8c14a90270b8a2c0c1618b7e9dff103477f507586820d6a839c33906822922838c7090e3929fe838907314fe100443f507388060ff443c507191022a041ff8a94a0df00e47e5c37d1f963932835c4bf072e41aa836c1a904a141ae21484708b9b1a7429085a68b9317342e450699a663a8c1618da4a01b00947cd900ca0cf19bc33d85a69447190c34681911fb60d345115065809600b403490639e9e0dfa811c68d204502f605e80bf004941860a786450625417e26f83829e873d0c32f4c6f98de07840e98da898df31bc0ea8c448df702240d486fa912f225c54d505d87fa25527d6c19102a23eb424f410f85da043a166c2ed0246179c166505b845e08a46535059845e08a464c5057999a089c6d550559bee089c678505391ea3c0e7bb8a8699df3c0c114822719dd414609884709f47065c7d1504f832e0522826d04b151611ec479504b88ea11dc47c50498bca1842087c1232085042e087810b030d242e48f84751215411e01f8074a08b004400b8074a0871a4c0cb847b1f453fde0ca83410d1e0bc41b44aa590ea0ffc5334a83841e15f47fb489787fa2a0a444c8891562225c1ff8aa49113222420184011545222644983fd111140762c280cd07ed1e463c885d8a003049c80e4713a04e0a8a36ac7130e3d1b4e04485288a5740041c145298a82083a1aec88307fe2a0a0aec529096614aa06ac0c904a902be01d80ae81a7053c1ae818d01aa057406980d70da61b340a040d58daa1b4436686b101aa0502820c04b0371407e2c2901ea07f093c81ec17d05b140ee2a48210a073057c0b38140a06f))) (q (q (ReplayFast.packedGroup 6 0x169406c858d112102ee04e80bb0936126458d8b050106116c268803307061ca4785873f0e9e0e9c2558385165e10dc590842102020e4c00580f9161a12fc14b82c503720e8e0e18b00870b027459286730cfa174c3028633152502ee58d8b0508b62adc247848115820e1458c80bb08822cba1c2c3c5070902ee267804b039e009c04183830e521ccc3958f0b0e7e1aec78a81b9036e0e9c1d180670a2614442f380bb0ae214dc06c86011fa20f9222dc4f316090e1604a818502ea2c7c22d8b1b09020e14560445b89360f7453e438581de036443e437f89322a5c8258a8a834f12ac254905082a713cc5b741378932121209ac5410ad502e678a850c816308d4580409d826a02743688bf9090e2be401981a716b2137c0588b29087a306c1c1906f0e521d3c5938baf020e13dc08f40b18162046405c40b18da22fe45ac84df01622ca404e86d117f2121c57c8033034e02e421b84411836308407e83830e521d3c20e847712bd02c622781a6813b069c05c844f165204643688bf9090e2be401980b106fe1ccc3628083013a04d6243845b15f102c60d380b1086e306a058c48715f2303c22c8b91010206943688bf900660dac0d380b9157a123c22784411652308409b813501fa0efc6148f650e521ccc35086c5010200cc1118385013a02640a986490f1a02c47994487834e121c2208c208cd71264257ca8707fa2a22243c1a70172113c59486d117f21b6c39483d71852135c21b8c1b08e60dac340867307820f346078c150b4a14cc243847721d213bc5bd81a30962105408c895e890f1b445fc86db0e521d3c0d3844f165210dc60d80fd006e02e455e8499083a121c33584af02322572335c499093604644ad44af81fa1d3c20f84af083a1264247866b07fa2ab236dc6d117f2069c227872716511b4622581a68d8f014427e838c8cd7190c3468477032e1d3c1b880fd026a107c05b85b90db61dbc33583df1fb513de5bd803d09ee2b5a0d3c1a717f21b1c21f8c210cfa19cc31986d10772303a368c481180a02e421a8c1b08ae1b441ee83c518291b4624c849b15ca2a82363cad7034e2fe405c843f089a308409c8b28834f069c01c8b58834f30ac87881a6890f121c0a98c0f08b20efc1e08b9118520e1457c460f832e1a4c24f8f8d0c29069e0d38b291856175c05c84990886308423c849d88f62aa20d3cb291856183c2da86c709b60e0c39787730e661b14394874f06d602e455e8673091e19f424d85d9093a30a432a8443184218cc36880f9020e107c5d7812508ee069c5518963016e062c0a890128da3136c08f8041007a2d6457c8ad7046a41bc0e08b7a893b2ca432180b90d0219cc33e854d07961b4460a818b02a20d34221815f184218cc36b87a90cb61a2c24e85ad15611b461eb83cb077e2be460a8c0f0106036c04b46c78d8e183e60d8c2b06f2183a363cc2b09b60e0c39787730e521d3c05c85b50836108407e8b290da21b1c2ec84790dbd1b4661580b90ce619f416d86350da211dc36fc44318411b4655784430c0e3082363cb29185602e4339867d0d8e110c2eb8633155d1b1e092819708ee1a347d2849e8ccb015c7b144f783822d62240c4990936437222dc22716b1116624d841781220f8e2a583ae836b171414c411b912e2a5a05cc0b91842110c594844121e230aa05cc47311e6126424d80b906e61134225843507a60f441dc8b291856244460d8af91852303c27b8371082e115c01780830a6613546028393072a2dec277804903461ab205cc473017223cc55e8673091e19f40da8c2b122218cc321811b09021a3423a88a70fa205440c8834d0c1e306c229845b08b204540af86d10eb61ac437183e30919183e24c842b08722ebc1578b2889ef126420a85b7183610ac5d74481836a30ac33e84730ce618cc86f41b597f202e44798abd091e126c2e9844f086e2ca460d80fd08ae11646028b7b0cca1c9c39487330e5e1cb478586c50eb23d5c1a686c71202243424086430d123dfc3d387a10f2a1b8c307857309ee0bdc17181b48d8f2fe401b849909361b1c60783b3077e0f0460a839318522be425e84d7075e02445c882230a6a426420185548d8f126c24c8b7b034603f45fc803706d61b1c57c80830d4201241ca46c7893612645bd81a317f20dac47986810ce60f341eb8c150b4a0e4c61484ef09ae14cc258841511fe0ff44874665806e0474363872f0e4d046e24d8902817343cc5948835185223cc55e848f0936244c3e987d5120a246445481510322046c225843708822fe460d8c21006e3d9407e845708b61ca405b86b10dbe1d8c3a480b907ca199425040b99232126c48286810ce60fec1fe85a5123902de05b80b90d41046e48c88a90322244c8798b29106a30a447986730cfa30ac26a890b0bfe18cc21f842d17f2306c08d8f65082a1e42485c91911e6126448f890b0bca1a4c24f876705761e5430a50f38ce6126433e8443089e246461086331215240e48084751205244648688f30ce619f46108633122120d61e58c1507ae06140ba849b120a24641ff80f3106943c61618b58a1df126487350ed862e0d42875c2d9061143a624c849b1842115c1c98c04922311d448850e38382419286fc9190bae245a43dc49b093221ec54383ff14f5400e7b29003175923ce24c88f2a1b703442084f03833a) (ReplayFast.packedGroup 6 0x2b8c599804108922e0415680ef16cd02de1bf8b7d020205ac5b786c709a20e0c39480b716ee013c5bc8441170216d40d38b730e7e1a040c283d707962b8c5ba82c101060f745b683a50a5a14e45b1823b07c2095410643e1862e0abc5b3437f816e2ddc080816b16de1b1c26883830e52013c5bc8441170216d40d38b7306da1b4429984b103422cca0d3c10106da1b4422c83bf16c610645be416b809e10fc5bc40b7809e2de424c837908562d9c2188536809f013c27b8b6e809f040423986d10ce619f428584d10d8e013c00283cf15c62ccc0d080b716ee10f4319845106fd02de1b6845707061ca439a874f034e12c42de85e316cd013e36384d102022aec1b686d10932123c24d83830e521ccc39787350e9e1b243ac87270c922ddc22b841f083a203453d8a87071e16e432380b7009e05ac08c86da82d7047423f860902a206440b586b10dca1d8c1f084a08c9312641bc842b086e1922393c49901fa03ec5bb90e716cd1b6e08084990a16254423986730cfa115c7bb8b77086e18ca363c039166519265b38537855e2e0227bc10108e619cc24c867d0a16112c3198451151610d422b8b7688a32e043028b78873f1cec3764101966604045c086db158a1b44285839f16fa0ab4161864916cd0e7e01584d3111a08a43be86ef070904063638b7706e21b6c562802b03b6134c368850b073e0f3c27b845116de1e5c399872b0d761bbc78a83850a22223413a810100cd0e7e15b8b69073e10563148136873f1b6c56281db0d8e2ddc1b884d303421b4424c849b0a162de409c81e900d622dc45988b9116a2b8c23a84150a261dd4258852d073e14da363c4990a160de42158b670d8e2e0421e82ab079d1b1e24c837908561b1a29bc53716e51b7e15e83ce8db712045b846d189e213cc2778b710932126c1c946c7855a2d9a324c3cf020e13dc00286491ea62bf2353cf0b0d69196e0e181db158919261e785e309ee0f3c002809d0ce619f43b08af1088e18cc57b860506fd1806044820e890f0f5c00284868bc7010407744f7879e001427b83d708a22bc227bc00507ae1d8222dc76115e10f3e002809d15be116c58084d309ee2cac1ea8b1900720e0c3958f15079e2c7c2d2c4d303aa42fa2b8c039070514de24d808b075d13de580800515be027427b83d3163113de269803907061ccc37781d52139122e7ff90c2890f1d841e88af0883306942668fe087bf0bc40a280079f2e0da2002c00508b2001c1ef83bb090e106459a448780662d2220cc3b5169e0eec04e8b4920221ccc36280db043642621efc3df000e001404e8459166a14d411184cd07722d2401983830e5a3d5c1d9908b169d0f7e0038b5c82a7012c35340978e661b1484c40078062027426980050936089c05c86ed0d861cc4003853f076a0eec1d7838300f642345f84007813a02e43758f57044e134c0028459000e2c2459585351ec1001e04e80b90dda1cc40ea803109a611342278443070630045fe8bf50c0a41e2002c097000a001c04e81a109a600c405c86ed0e6211341c18bef17fa14cc21c844d089e0f7a003c09d089e110c1e8803109a6001c1c187330dde02e2077c107023d02e601884d3044e3d2a003c03109a6054c6008bf5044e07543028fe71c99001604b80b90066106404e8027006610e45ae800518162fcc5698481078a300c7898c12800b11342668033000e00145f781530a6608bc7b0877f096216d42278c00817302e45ae84870ba6025c04a809d0d0219cc33e80ef088618cc245818502ea126c1e580f311122d3a256c3dd0d8d12ae7ff838289170f2c2d64487812e113c5b0441987a22d2205cc097013a02e4226844f182230042c7822f21a102e604e8097089a110c05c822f083102e626684a9095a14cc5f78c0d0b1e0e0430280b90e55106604b844d013a133421c841918162fbc1b8858f21a60e0220cc67d0ba619cc04b84430c661134340854d0b4e027421c836f083213345f9815317ea16d43028f610b1e1dfc41184b08833163c86843df86de1b9c376873107062fcc60081530b6a12c21d3c48116950e8e279804b039e06da1c2c4d31e8d08de2698e4c8203012c5be40ef8c0a02ee2218b54816315041084097963a025c0588b1f07ba2c7c04a809d0d02061433981750936221a058c0b1163200cc04e84d107061cb47ab83cb165614cc85c40b1878a0274340867309362c7c1ee83d1165616942c68a80812f2c7404e8b1b0176025c58c80b107a22caa058cb0509022b0402581cf004e10d459081a301060dbc22d84cd0a6602c43ba90c3078a2c7a058c6a1083212c204bcb1d0066027426883830e661b141bd849b160a020c04a8097162a02c459583d9046e026486880d10b121042058c72b1e2a116c1e58b1f074642fa04bcb1d0066027426883830e521cfc39880bb160a068c041836f08b603bc37083a5012e2c7404e80330b1e02c486840978c8e0cbc3958f150e661b1401984d10106116c55b8499091e2cac1e58b1f07be0e8c28985110d22178c20086e50dc6025c38d87a102a2122c32d841507fa2aa2077c033013a13441c180bb163614b42998539073e2cac584823b07962c7c395874d0932126c07784050b1215ac259839281df03642408ac081772c6c05d8b1909022b0404a809d0d0206143398175078a0f4458f80ef1656)) (q (ReplayFast.packedGroup 6 0xd9c0f3896d0ca307146bd436b813636e46ce86510f1a278428f836a8ca313946d784e31b7a301428f8b910b2636d413e8c028a9f0be4460436b85e6280a04dc09b09c636e4116836b13ba138c5b18db886d7153c0dd809b06d6138c2c98de71b7208b42758dc70ca2329c019871b150e35ec6e9805109fa164c6f389e104ce09f41d981b71bba1bdc3a1c6c317591c6e27181e88ca3026c2718593079a379a2a7c09b06d6138c6dc822d0f190dae2a781bb09c636e42c98de7045a13ac6e384cb06d62a1c6bd8dd300a213f41e68ca70ca2034438d89d48ca313f4028822d0ca2215c38dc267068e06dc00186c18d821bd2328c4fd00a209a40db8a7d0ded0dae2718db90b26379c11684eb1b8e132c628802d079a0ecc6538ddd01ae0daa2a7c4e31b7208b427185931bce13ac6e384cb15520f341d98ca7200a37721b5cbad0d8a1ccc459409b86d608b44f4836b0a9e195404d409f8bce185204dc22d13d9000e04f80030135153e2a78df903c631546bf804b0e8606ec11684cb13aa09f42d9454f845a25441168b8286d70b6c2658db91b7a13946d7871b151635bc1b581bb03c6311c025854f14be09c42d9c02d0f1d153e13984fb8aa2298a1b5c9f506d626d41358a7686d727d410e8d83096a02241078d6f0346161411784e51b5e0dac5a18b3f099615b42a786530ca20f046d98a6504d624ac0c783690e461c7436b86e302c616cc27d8f3f1e7129964cd8a65038e0f346238db507ba36c4606c0571f05302e138826d133527d6139855104de267a38dc4e51b5e1c6c0f189e90b2636d4623802d13ea0f341d98c9b200636ca4fac0d7079a326a38dc71b14021e364bc827913c11c6e27282db0ca61944605897513ba09dc12f885b1382030438d83fb13f21d7c0ce8faa8e3736bc60683d901e60e740c4836912661c8c38d878d13e930362658095078236cc4998533031e15541b487850e461cc436b8f3902c5302e2728daf180b164c6da8aa918070f341d98c9b1b6600cc8014bff9552215c13c883e955309ec13e896c8f1f019c7a7878e9503256c5548a80975f0c044604aa989c637da540cdbb15022ebc1398aa8975f2cc46dd4a8192b636ec5408dfb1bee147c5578bae97f303041274baf93c22e462eb89de950336ec5c88aa904de2a025c8cdbb12a236ec5c1c9d504f20d044bc4b7d8ed21e2c2cc4b7b91d62dd617982f1123523ae53a82f911d52dce53b85d714e92d8e1a08a0096b3216c13289c096af175c1798e8096630d2c5314a1384e609745094b2986ce2752593c9d5155f0d044f6496382da05e407646a780960e8c353806692b712d4265895b0b2e258c0dd8aaf15ca2a2c116821d1b06022410782491ade000457cc3d31b5d2b962cb89e8955f06ec2cb84b5099636ec557821915163634044820f049235f40008ae387a6372256bc057072d00062798000955f165c4a88dba92c7256c4b18aaf045a165c4a84aaf8b2e12d42658aaf151608746c180891ade083c27981c904922b5c6d780018a221dd43bd8f0b0e6200041c14ad787a62a2a557c59712ea2a4e0e48d6e92c7165c6dd89631afa07241a4892a92c725d40e48d7c92b7256c549896295530d2c19e8a7692c7258c5548aaf0b1e254255ec033156f3d541c14aaf879a06ec28584cb19520ecc1e28ddf1b92020c0198d7d03d213cc5438dd500a20e0c39487330e563c2c3628f150c92247404c4aad8816161a1f5c3eb0dc92aa66dd8aa38b1e27a2550c4f30a21258e4b18a93879a2a2e545822d045632a2545cc9b045e36ea543c3eb1e212a06139899f069e24924b1c3cd12c625bc0e48c951afa163c2658a010caa35fc27583b31ae235cc2998b6b0f0a29f639888b292c736ec6b7858f039225d24afc27913a9257613b89dc92b736d44ad822d1bd1256e6f4858f1b6a2546500834113b9247e02587290e661cac78586bb1e2a2d5a48ec2690a21246632a8a009227023c10749119bd208b46da490f839235d2323c02b0c8d2436268852a921711e48244905a0da4032481cf7904a9240626c8f5e82d700c40b5406b83a601aa446c4cd111923fe26f906e91e7416c82a44978672125a3a4c4ff0e9122de01890ca916b13447d048b380660e0a443c4cd1eb9088e1118886870b00ac1c248a9839e2e0a453c33b20c11e5e0c88fda87030dac1c041a586d61e5a07bc1a501ed1d7e34d875e8da708f4369489181863bfa027c04f16f51f860b6817901e51f7611282171c651f6e3ee825904be1f6a3eec7dd04ae1f82444cc6f03a2077c6284887810214d40fb483589b60e0a3d6c0890472014c3d688279f9a082a411c3ab018e0fca406c5fb20491f5627f85010d091f4e2f382ca810f0224043825287cb128481583e48fa300fc03847a98cf619e42e88f8e8f4f016c1ca4791803204ac83547618a860eba3a4c53b09c21322393c1e300ed1b9628283968d8f1b1c36dc0dd01b630da363cc8101ae33a2358c27504fa2752324c4f3036d191e0e0908f00c518262e482988b7b063c0cc8195104d16e62ff90528a6f15f426444f781120842228c40f0b5510f60c8815e886306140ba8b3088570b0c1578b38883300e484d43e188ae2dfa1d2cbab05562d5207dc0fd01f62e9a1bfc5c50bbd069e18b820a82d708d45ff40b78d263eb2027c50b009e2de405b8005079e) (ReplayFast.packedGroup 6 0x13ec13f84b50966026c6b8806d11d62ab413f84fb145a3d1c04d8d7100da079c4a888eb150e302c02881bb09fa09240db86f70e76138c655851f1ba6181c35448eb92a2079c2718cab0a3e13946e988f3037612d4259860711d609242c2839718161c6e27e80510e3606da303c455090a33bc3038f772096245a475c20f01220f623d6c485085a11c218ec4b9096e19ec3b682d718aa29f4169409b9e8e28b427d827f013600ec61b80df01ca3e84271851f0f5a23ac18e8c9e9f433d1c27d81e69f2f297c52182e711ed30de61b8a2c9ebf05544704c9f91b612e425a8c9f200d1eb625c84b50d061a046d58dad043a360427b87ad062e1bec719cd8f055e33da328c1df0ca1377634a8f649ba741646d54c299bd60aec6804a2d89f607947a34a13985209cc13a825d10c123ae475827304ba284a475c8eb04b20bcc5164a1394260be44674c4383ba071462148f39ba638ca27dc4fb11e609fc0f18f54993f315427b48f384fe13ec7a38c9f12a223cc6b8806d0376132c7af8ddc9ecb06547e44f5f84fe1e2c04d84fb04fe327c4798f4712a23d7c5438c0b00a206ec12e86491e161dd41398d7101c603ac279805f05b6132c3418681063a061c09083fb11ca144c8218a5c9ebf09fc27d8f47193e25444798d7100da06ec26585951bbb13cc52f878b0a2209642c287750dca3c2c6058dd580a2192264fc09b09f635c4073859501be03947a3806f00be09fc3c582db09721a0c340831d17f2061c04481211e0e325647b8a89192a11dc54a4c95865e297c47b819502921b34390835b153930de79e80ae985701542384c0b993e08bc6ea49519afa08bc64a479d98161e746ee44fb84fe13ec3c5cc2b0ed309cc12e8a0a89f7026c13f8d711ebe25447aa851f05b60fec19784fb14be2a5461b8b9089f7142c1398a6104e6297427d859988f6239227dc69104e60fec2b68a5d128a064425187690f1613ec2cc49519eaa147c25a867b12a203c27a5ca9b11ee2a5423d8f4a9837306c12e826f13013d5679f8f549ec72a2454a847711ed3d8613789949ebf07a47a34c37986e23da7a5ca950f06297a7a3cf4704fe3d2c7a389a69837306c4cd8259130d314662181c918a13d7613589a69eab269c7a5c26b14bd3d1e13f8f3f84de09cc4ca4f33989e071c6bc4f1391ee3c4654d847b152935c613f8f111ae22202788c27f04e235c452f4eff9be608746c54e339b1a086c6544ddd84ea211a540c0c51501374e117821d192d2d5e34a819516ad30866b88c208c2b0da43cd86149aff012c2d94d7184ea09cc437431d82f20c74127405b80b6119c1cc4c5598aa05f48174c558d061a0433d8187205a0b6261bc47b153530ae52f8259143930560cb8c14985342ec439825910c9305623d85e702461a4c60a4c21910209c452f4c1b84d6095c5084c0b98161e744264c1589461d9c609c6cd0e161e5460946a780521a9a609c7d3028a0abc3084c0f8b1e3b6a602c0db1949300e406830a96e711ec4fc4b639be207246bc4b4380aa0b6259fc31705b1164665180d7189909fe4f4809b0b222cfc19784b70cf62ca428f827f1686273c80382d705a60c5c53ec129053109fe13f88c2939f29f44e782dd13bd2316463847511892cfe5b98b3e96872d8c17c8b4296e7275417888c293e30c5c27b49ef88f611e44f749b5919627ec23b89f08de71bcc0db471b8dee1cec35445958b2a164c5b945959bee165c6f445918b22026c3588b2903c6147c33d89d504ce26f44da871a8b23026c35882db065e300c59485951bee35ec2c98de701ce329c2c98de7150e374c27e80510b2206ec02f84cb0ce219ec4ea88c304ce06540db83690dee1c8439d87310d9a1aa4092879f029227ac23988b30c6613ac6e345958136300c59482db065e132c2c785971afa37a45438dd500a213cc2ca81bb00be27544618267032a19241b486f71e161c8439d87750d9a1aa428984791f6d300e0f48b289723067448c4b838b0a1952358c6b110b12dce2c78de696c7230413388bc96872d0c4ef46f593d60bfc4ea427f89ca138c0dd8dab1b3e164c6d281e5150e35b46d084fd00a21bd4124827f036e008437b873b13d611e435446f5896a12cc2c3840b06d509fe239805f1b5616446d682490b0a06dc37b86f50e621c0c5b180d104fe06541b487211e723eca5b1cdab0b2610446d24b57859a41c41b44b4384ce270a59fcdab0b1e36a2594c95f12dd2aa63948735071d0c7618e808f1f9927d60ca89f494fb0b8c17989c68f5f11cc0ca836912321c8453e87ae950302241274a7d8246272a532cfa50945280e501826704f225a2501c96d04c626ea4fac47b123126d625a867b079a25424adc17d01d925460608bf901ea13dc18b816f21d51e0e7cc87830ebd246634d8fe30ebd1e3e02685b28f1b035c087471b97f20304076830902de43b416c4655937a099c4ea436b86d609a4133885686d726ec13e88508137256c540809b06d608b45458db91b3a138c6de8d6f038a195438d878d0a3e2dd23c6c22d1ade07144d3471b9336147c5b94655845a164c13982750aa227d46da887701ce07921b5c95b1502026c1b589dd0caa0d9c6d484e3123236b232ac9dd1b72138c500865512ea147c5ab89fe8cab367417789dc86d7026c1b5871b13da138c32a8b291b591c6e1b5809b1b52)))) (q (q (ReplayFast.packedGroup 6 0x333404d851d16522142666c09b0af632ee4b78c9593aa097c4de490f921e3252594cb29081e026a64acde7037a3872487c1d5121d2dd60f081c703a635ea479ccbb11e52ca6594809b10b215ec437825910c52ca604d857b1652275413289bc965309c412d8a0a95573cac3084861862e08323cec1190f39215e23d8693094521462b185a8907f2aac41f885104d6095c430485190ae097c428483f955620fc420825910892aae594826d15552ca6851825b13012aae13089bc828704641a687970ece1d943668ea90286059c21e479d869a1e72540cffb21a928d634985d70f2e0d347a146a78d4e29924eecf910941195e32b86670c211e663c490d48ed31da464c821719651da6113821b1b011c3602b83f28d9f048c348810f209e165c3678799013d026e04d87690d973d544f4409b8ed223dc36587690e1a026c51a89dd09c2139c33d86710c6611cc31a82db0606017c54a8a430d360cf40918f6493bb1da47888a350d9609c43b48881165216143658a350ed21c3402f867b13ba2a0464a8ab1112e2aac34d812516ea3e8a64ac67b0e1a1da43658a35165216144ee8a810182017c34a82ff17f22a2464a81251eca08941158ca4950312cc56b806f097612e423781211e0e2a6c02f869505fe3d94112822b150232924eec4b30b0a2b5c02f867b090a277454d82ff1486048c6ee834312a92ca651a86cb04b21da450e4a358ed2297a365c76913d1052636581488f5f0d1c3c147698f5e09cc3b48b288f5f1da47b08b288ed31ebc61087af04e61da45be8a5c8ed31ebc1398a5d0e1a1ebc139805f0136138427384b30ce219ec34b8ccd0c6a0c0c31982db08e61da42c28ad7146a2392666c2730f16333447284b30b0a2b5c34b827300be19ec18e8fa30246049452c89dd1465333627089c185b6079a3d7c6b11706026c27384e10e1a017c4ea86990ce219ec4e08635060618cc16d865517f2333446387af19cb0d044fe4ccd8d32392a658c1231f4527064e089ea93bb384c5fc49c193aa24c44f3818f118627b423d86f5068e2462386c9dd13821c347ae89c113d127764e0870d1eaa2772501ca0303c207546264c8382ee0b62352c4ed0d49280e6f381d3190527063868f551651179634d8fab0ebd11862f2846092eb065c16648bd8d2e128a386c09b09c207a2166c2cd08f61c3242dc9751836280c4ee825f13811e7e3c586fb8caa27a212ec8c1028f22f413388c88137026c0a388f7029709cc472409b8976302c42d80c10b0a092437d82db04ba026c0a38227045208940a581bb099612cc3cf81e315ae2fe464a8cb119ca33c264ac06f00be12ec25c84b50d0619e434080e5011213dc4708155030e04847838109192a0ca23cfc1e90a3e0b6c7a546fb8976302c04d8147044e085c114814b10b6079c27186fb199a0ae467946fb83ca2fe4271806d018212ec25c84b50d0619e434080e5150213dc37d88e102aa061c084879e84bb09740a3827314b9216e3c581468f3f216c19440a981523c1212ec25d05b6051c13984bb029612cc338867b0d2e1e7c28f830316fa1e2c2c281e900be2b5c7868a359f4604840918125146a120c237479f84ba12ec0a38c0b02961e7c0cb869705b609cc259867b16fa0c74251878b0ece161436681e917f2017c56b904f0246049452c8e1314651e7e25d809b028e08a4285819704e615b45be831d0f3d097625d814b1baa051c139825d14ba0c7623d8a6084bb051c139825d0976026c113821704520894605814b1e32079c25c84b50d061a0427181e500da0c7450780c117f2236c6668e7f01ca1bec42d431d80de12ec33d82d702ee0c745074f19845215b40cb8b7d0f3e142c0f34b7d84e60ff43b4858514ad1e7e34b8b7d0945051e3cf89e8800f065408c833f000e051a693c10d030d1e7e69384bb1816052c3cf89d504ce1a644de858517f2278c4f383fd1c9712cc2c28ad71186078c16d805f0ce219ec72589eb060627240918fa31e1b11cc2ee86329c97230c16d805f2086043c09289c913ca384e25d84b9166e04c416c81110f62081c470479f8976052c3cf8dd58a3e079a3cfc4bb0296079c693805f0cf6142c46189d513d61bd40ca82670d321e7c4de89e50b0a327c4f189c913ce0ff40874d279a4e27a26e9c267137d349e25d814b1706349c0f24b8393ce0ff45c189e29ae311542424d2783d2147c556c2db13ce27544f58931118627d41a389ec9427284c5564ce599ca345e6ea8f0b0eea42da64fc13105ad2f965f286e698ab006403845538aa61baa61bc5350aaa1e1e3bf87871e3a1bbc78c8e4c981730845564bff89fa4312556c6b113d127be4f789b4950f063c0d6c34706b5052e0d6809b02ca06f40a58b2913d129f63ae871e92eb306c501897482cb3d540b24a2d8062254484c49f18062000c4a8d0811c9906b64a8809b035a254479f89a693af04640a04951813625bc4f4827913b60d6413c8a030b0a275c1fe81bd13c22544497495d8c6205724a8c34d079a384a0b2cb2912e9052e11482271961051e0a58165028d245e0c687970f3a1d9c3b280d70d9a3aa481c48eb82ce057a42dc85b05860aac72589f11ced216e6b58d17055a13dc18b8d268f3b1e5c78681628c0f1e745ff897512ba216a24bc68d092d13ee1cb80c9049d09fe558891b08ee2aaa04dcf47145a) (q (ReplayFast.packedGroup 6 0x17143d04cbb83520912609c94d03d12e0e4e08a6096fb1f9c52e40b7816e29ba3f3c7e7152929b634a8699153529a64aa8267126d289605580f082c70cfc7d68ff302c5283604f80ab1ec1279650f8267153527061338a1e92cf138477f4959927a099c4b2493f927e25824a6c6830cf21a0433887d51dfe12d42c3493f84ce24e2485c94514c63d2c52e48f1867e2562262c4d70b65109e33c867b098a17442138024902f205c1338857867e0d0449f4817867e0d044b34805956229c41338a288fcf099c50d47e580b20e5a3eec545041d09d61449000816f29dc7a58948813f049c05b809f11ca0964468416d82da3fe205bc275024e02dc12c8a608f43392422947918aee15e40788ad70cf63e3c3c880f5017a05bc079476f8262392416c434b8fba36d410c8d8884eb049c05b825904ea253409380b704b209d41a545b988f616e21a5c94708f6065c1a582f905990d260bc832c84eb049c05b82590692062c13a8a730232057c53640b7813e02dc50f472582de3dda05bc09f0e4a02dc5104725813e286a05bc0b7013e049c23d893505fe0d143c140b7813e02dc0938a0f14560d0c0c586118232057c51240b7813e288423d86930316049c1a7849f0eca1dbc3c48725016e375450645cf8232062c34485d70f4116e62bb85790cf611cc2dc8975102620442118f8e89ef11ec0cb82cd8bae1a4c30840b78d2602dc117903484eb0be4093847b0d260d247a1414b88f63d2a04fc57b013e09d448a814b04eb09d404f857b152909d60938273013e026c13a8b630af63c6433d8a71128e20145398691069e3de42a88947031629cc538835905f204642eb8d49121639fc7628a69061211242e74275824e09d41398871013f027c2bd88f7013e052e0a58126821f0ff4478409f813e15ec54d809f024e09cc53040f5884611c204fc127059a027c2bd8a430fca297a04fc4f7013e0b34087847b013615ec77f812703ce0b6c5b1857b0afe160c2c2867b14be205c7bc833d01ea1f9c02f8a89024a377204fc09b0af63bfc27b89c109ee06ec1fd82cd021e03442bd824910ae027c521485789ee15ec2c2810f08f6026c77f857f0b06049c33d81e90fce039c24283cb19dd13de2bd8f55024d0b3604d81271e7e15ec77f89c1024e2df4139826f021e034412482cd09ee28ca166c09b024e2df479f82730af63bfc2bf85830b0a19ec0f487e700be410c0928a58821f15ec6108126813f065c42b87670f2a11ec3498123059a027c08749c9843a360a353d05920ad13de0cb88570ece1e5423d86970d4d03d606080f501e205bc27b47e585da11ec0cb86930d620cf4390875e8bd30bb42f446b18246179c6094655835206ac81f412793ce026c2a786550d6214842bb85750ce219ec09387e50c69049e32a85770af21ac42a7809b0a420b6c1818cbb170619ec33885db0c6611cc4ea85db1392279409387671f3132ee2bb85750fc51f962ed87e38fca1f8c26446b18d6232ea62ccc5903a635d27dbc4ff0a493ece00d83969f5b063c19f83689f5726dc13288529f4b066c1ff84a29f47074c62d49bd937a2752555c4bf0986161a36cc119067e05160c583690e421c8c36686d70289057e0a8864302be1b647bf47a18246179c555454f9186153c4f546558caa27a22a7c9e70a9e1e827d0c5df05451e864f6847b032e1e843d7893092270c9c48983288f431a4c3d0892e9f231a347a14f8d82fa03d27bbc17d01e53d1e33c867b051e3d1c16c4f61881e03c22f4c19710ae3e342f44f5d93720cc44dd414180be05022f4c47b0d2617a27a8c42308d93d2e34481910f41195635886549e8f05dc1964f438232229a795c9b704ce271a78cc53b0ad53c360d582d291d7151430047a1869a1e82453c18b093e1d9c3b286cd1d52051647581448f43175c308c611093d1c5e3d086588677229c19d814f0e2d3bfe27f85229c97099c49645378b0214da5c1c67b11791ac6358857b13d1173e0988f350b9e0b6245ec48317051f9e0f4813115ae0b647248b368d631ac44f344f785b22fe414784f68d63230c3588e1f11791ac62bf85830b0a026c33d88bd08e61f9c3588b6309922e0e211897588da11a40978396917b2e0c0cb88bd0ede1c944ea8ff713d91b3e1bc837508d11a9e09186cf12ea027e353809e9c9306ac1bc85cf0991387e23b89e48eaf279c1fe89e28bd3043c7fe809e88bf00ec03a41278bd2049c33c867b0eae1c2c22f4e13855e365a678cea503aa369a3f4c4d91c991f9e1bc83750fd211a423b87e696c706a45fc46178c2e2d8a50acf0708dd185e0ea861688bf117c8008413050e174230bc1bd1c3d184e30b86630c25222644481dd18dd096e12d82591429096e505825b10dd217642e8265138526f64de826510b128564318271141518463b387650f2a1e2430886671efd2716046820e9313103c2d44257938a262412c8257133d262650a826b131127164e2897904be2782666ccf11dfd2ca632181510cb21b640af48519ea240d204dcb29199a026c4288e130135387632283109c2715ec6794dd5868a0bfc1ad46578f2a1e2432b49f585fe27d232bc5d70cad233e6ea826b04ae233a6eac8ad04b222ba6bdc70b059533ce679826b04ae282a679c98104b22652678c21704523922428c51d10a131760ea81bd18b9153e179854e999b) (ReplayFast.packedGroup 6 0x29da44cc89d1131287654c8a5d068e254a507c0290705235626f88d490bf153442f49ef8be63d4230ac6910c2915ce2b98fc4906b00b441a48b789b222da4e0c5fb193d26d602b8c2a935f00dc86847a58f4a0b5c01d8724913f166c44f498588e21212462c9b513de23124c1cf5906f9025e0198097070513fe27f84e50a49259e07382468edf1dbc79a493d802a006c03a493987fa205248dc0570dc9245e6f28e1b19d2391c77a84d303861c62449c893122e287412f8a5e922f098c13c8a0a87db14141f68ad691773a940f08c6c913b227412f8279144d22be4ca89a905fe22c244cc899133122b645d88af04ce22b23abc75713d1242e4b688ab05fe25da087c10f11ed1ab602886ac921306a412148df96ea317462848d789b637e246ac4d709a237da469c4d309b2137c77248a584b2260a44fc4ff09c2149244eca6f04c6283a44cc9af04ce261244acb370909191e0258646912726044ca8267134d223e6368da70382383243bc9a9134a11d44d148719352269423d88b090bf135c773485791e6049a2dec5bd113e375241ec2e905fe237a41dc67b0a0a25d47bb46f58dea230a21ec15108791e6e52e879b14bd20de26f8d7e900b134c38c47d388de3cfa3cdc3fd14ad1e5e23d8a5c8153028c0544719843e28b2309c95308f62282308c9e708f6230a2dec89f032a063c45245b981560f622b6c42509090446088845287cb19e40aa900d06590d763cb87190629064e273837e82cf1f4c0b3831282bf175c7fb879b0c25052e66280d718d503d62b38cba816f0be40a540b581ea15e405b815f016a235405b80f50af2057c05a891b12ce29740c982650b72184449c40b5816e03d42bc815f0ada02d41ae880507ca23920dcc05103710f96179826512122274469872307fe1dac3cb435d8ada02dc07a857902be02d423d835d05f2242a1aec26510ae0ffc50b40b5913e235c49e8a29016a04641a6868d06ba299c552879d07ca245c06b838911b6050c2398477101a29aa1aec68d069a0464178816301b6245a0afc35d10e2224c4188895107616f44e0811902be223a1aeca05113e20b41ae883710ee052c43a435d93821a6c1b487230ed60d7442f888486bb20f444c835d0f2d259e5398265145523661a0896690bf1a2423d849e8fd31fa442f480591b2099447746958d2a2012517ca151e7d058e08c816292330af46af433b83160cea42bc2f30336099442b891892cf0ce452547e98fd209f44b3493d9296099449e4a29945e099453c4a0d85f22392502ca0510ea0be44154a0585e20bcc41947e9940a28e21b9c3730fd121ae01d807090bf219c42f886a940b09a450249f18d1a0f924e0c341110924261328199121222741a388d892cf0994503485f84ce217a4b2c26511c903d64b2896704d203d24b3c965216228724b2c0b70fd321bc3f4888092b3166c4b348d591d2099446a491b9452099453848d791da099446b4373a1660dca3f4c26710c51e4684780688bcf20b485788f68b7316e413288568b730cfc41d44b9879a16a21bbca1b04ca21fa1b9ca1d01eb099452f40bf8e4a0b6205bca0d016e027c33d80bf081e02ac7e0872503c60b5a05fc8db06e6283403680b70af21b942c480d10376027c10a88f90ace103c0558fc119761c94123850b03c6147478c80f5065e3cfc7538cc91b4e3834749803109b227c402884fd1c9a1b9c3758f0b0e0606e414285e7031e02fa1b9c0b7013e159c46d8377141a02dc04f8215015632ec3c88373097216e44c4806d0af21b940dd859d03c61c9478c8f4a8f23027c50680b706ee02ac65d858901a206ec10a8791050a1c0437487e9131120163448a728fd301b42bc86e5037616740f1851d0e4a16e478c8cc91b4e3a9c01887e88f2302ac4c48695197601bc2ce851d100a1e4451f4377941a02dc04f88db0156246c1bb8373127f103c1ec491b815629145308a9702461a6c4c48805997601bc02f859d0a3a091c3c8832f1e7e3d92087c10f11e902de05b88f7182602de506880516f6246c30a8f1100be3f8405b893f0f0602da48dc805141a25945588f1100be29d434d8b7b000d201640282f917052016506805f100a27043488f61000e242a19dc28906752016402895912362a9a806c6830d02042469350058402024a7afc1571ebd400e34c8368927f001c49f4aa78d2e001c53049c196fa11ec609491b923620144e0831c92131a541b442c982460b2213fc27f154e242448a4aa788f611e4553490988ea242275ccebb0b1e3ae2454cf0b115140062e282969fc3205c7f04fff81860fca30ac6930d2a29ba05fc6950c29017605f805c9ffb13c444646a380561a8a3c7c4d70f1d3d2e6d38ea71e963a2a7fdc42508d9227e0ce8191032e227a771cee3055a39927fcc8db00413f8e34186810b5d3f8653b834d12913f6e2a282129fa30a648754fcd901a3cfa7e4c4e31dfd3e662728efe9f1b007414c48a78d2e229a7bbc5050725256e0b7895a825b02fc096805c92373ddc48d495992b2252a7bbc8ed04ce235a7b0ca691289304e472826711a1283604f80ab141a03c42058c129e9713648374f3fa09a414a51fc125024628fa50ac6cf1429250e198833f0682250a78cc0f5090939260b78f8c81eb19ec23880f506f23e3a19dc11906751c1635c87049bab23a40c589468f43))) (q (q (ReplayFast.packedGroup 6 0x16947f280b883ef092c29a8649001207da2f3c7e90bcd056e06d815b00052d4e2f7846c94231a7478840b18a8202c2439c23b0a5121962618b528f271e4c432826104be21ca432c86504ee28423bbc7771c190006268800097d329dc6b681c91b5129de0ea8a7697bb15ec05a4bd3848e02241214bbd8cde19ec2d640b1816208340468254875b0eb437c4ba98066020404c86bd0d8a3c7439981f7094e0e0a23ccde50b2e37c20efc1df03a237c2230cde503aa3bd20a4c479024a05242304b9d818209525c4c0c30af2103437c406192de216403088c296cb219c6e54b59840619341964b5383fe1e8a09fc13f21412d1e7f380b89647146c4cd4b0b897e12dc2914b03855a0afc1618d1c95f72bec15582bd1cc12bee6a582a51a512bbe2bc839107ed2b76008803b1f712b3677a81e31d3928e611084d9037a092c2c98c368447092c1114a0986c20d8c5048c2514722d945d44a39a0fe2f741528b5294132d4c1b0836305860ab459190271751281e24c8fea93a712fc25b852693a3172414d4131826217ec16c49bb92b20952250c30d05ad12362508ff509190c4e333831286730efc1fa41678672059a4dcc4c305320b4a4dbc67b05ad25f629085a892f7146428f84c891af19dc19444c1898212ec2914867979639a41558d5490ab134446b4451897a12d429142538352094a16ac3630252349c2f882d485d319e4194428b9f1e169a0facb0310ce215456681c70096114457d8b9d1eb22fec1748b890a6a3d441458215168e13640158e4d0dce3c7478581f5051206ca433c45115f62e741748f511eb22fec1b086830cea0d8c1b28bf70b4e163c5048289140d215643382e91ea20d841b2897b03c621544be497b968e114457d8b9d053e2ef242ac2e908a22bec5ce8f5106c60d94144897a88a30ba41458f5920150fa61f48c0c85d32d1c1748aef10aa035c566886708a20d941b0909517da3d645fd85330516085458188b710ba1b9c2c78f0b0e7e2fdc5ff8b9917d20f6c606485590aa219e58181bd168d11467ac8b030d0619d41b189b704c2097c13181b11472114443349b786ca0d8484a8bed1eb22fec1748aef0a660a2c10a885504d22d1c42ec4d9218e22da42ac2e915de0d941b0909517da0a2c10a8f5917f62d1c429c8b70e8700c41b5c7430dd90ba65a38b0b1ec22f4a145cf5917f60a2c117821d219a2bba145c28b177a21547ac86830cea214c1748add08a20a2c5de885506c6099c4e682e711910ba6341836506d60ba42e68b5890ab2c0c1b0836306ca26ec4e38f51058e08341058b9d09864322174c36306ca21741748faa90a71a0c33a836510b6114441f428b9eb20d841b28f5d1f02420c145885310b624fc41f428b936e26e4133836106ca3d7410684c306c6082c00e829b173a3d645fd908315de08bc7c08bed06de14b458181a30d0619d45fb85a709e62dac26689cd13a60a2c3bf485386c23d645fd8f5d21062bbc4db89b904ca0d9410684c306c6082c00e829b173a08bc0c1817303c603b442a828910a526e67ac8bfb1eba420c577822f06c6271c1b089d106ca0834261820b003a0a6c7bb49b786ca3d645fd8f5d21062bbc1178363136e0d8410684c30416007414d8b9d051226e27aecf5917f62e247a8821d15bb3d7456e4f7785122e727aec36506c23d727acc36106ca3d647bb8fd717123d4410c8f5c9f530074008811e9eef2d1c7ac836106ca3ddc5c48541042600747e5836106c60a4a7bbcb47065e07bc1208f61812a42927acd07f17a52b7656e8bd29ea32c0c1258b8897cb1a742d54a818c4a3ea23f4c2e10fd11aa622b86a88d5b068c35647178932126c32c470987ba115c53d46578d1e0bcc1ad87210cae1c7a379c68d15011a2637981f685c72f94726416785c60a2432286890bae1c5c384871102cd3d2e0c890229e3317742ed84c89e233e3c2d646598a060e4a0b0c1610cb137e66fc83f682c70bc40b14eff8a064222723c5c10b8616fc0bf846c9c3719c42bc8fb71dfe078c31b4e0f9faa0da26fcc17d08e137de28184709bab15e437c4d1f81860fda64fc6ef116d31ae77f85230a060fda248c49309222a3a62ec5010be613222acc03f1fbd0fbe1f787e4846708cc2ac4c518d561cbc1be4b078eb21ce22f2c4df160d06760ce85e48acb0d8c2f886848abf157c2b24c2b8a3614542644bcb97960b0c1568d1e88df17dc237437986f210947cd4c13863e40ea5e5ccfb055e364a08bc57b00f2045c1284bc9897a12d42934b838b920a522e3c5cb0b8e1a12140c5f30d0a172c2384211844e02e40ea86eb0e060a0208bc0c50421018e08b806296f7140c3f280788b8317042df868486231b541884b758d3a13a2593cbcb1792061a558c4e10a45266e2f685eb0991261e2f784830c651186092847908c121362f7846e800f0bc400348419082261c426826513352a9e29f83ae94ab1f54291497fa0e62952420c97f04fa099c420497f92fe09a44224aa584aa16147bb4a79a0da408253bc1bd03a2383a52aca630662295253ac4c11f6529be5938a6b867a2cc2533c4bf0fc9292e25984bd0ad52916039805300ae0fda02cc39900b21be251fc6790cda169a516c6790cda16aa515c52114531a742d64a278a061492495c1d3116d2496299822916d5248e491892b04ce249244ec6970d1a) (ReplayFast.packedGroup 6 0x30c2514687865e1a1a3ddc4991c8d179601c85e48cab17ac32a432784420c9a3dcc35902811e8601c89688f3b120c46a478781962bba36ec4df10a91b6634d889c875b15f41d644c78a7209241298f9a884f131c213465f897e1e820a1c1910285058e0ca81628cab12fc45e44bb85e21b62249c34d1f210d3e0c5879c864f13643c3432585ce2d5a126c0c30df1053640387cf0fe105060d4814d028209341eb8655029a05040d483251b0608a471b43258496094a126c14d0cbe05020a6c14d02820d141a787d8829b05041298259101105060a687b90fda05041a387d682831eec0a687b90fda124c0a084c70976177c192832682830b6c18187df0f8e048c1a083251fee06543e0824d064e1c8415586270d9a05040f44493829a1ee43dd825303ce124c29082670fd5124e26381ab09763e82126c25303520932193c25303521f12192c7c104a606a4156824d9b06092c6b7414d8f7606ac0d487bd0f861fd41928327100205343f884930fb2094c01180150f96047c0c581190dba093468647cf83561f6a3e1c1ab0f861fc43e787db86061da23e7c80904a6131c25d81a9100e177c2eb87c59c2e092c71c47c385121f0612981ab0352388c1258e028f7b20241a687d88f77094c3ed87b9835224241eb8240864f06ac0d48327064a19dc64146559bfa35bc1108e148693072c6bc43339a0e0a846cc42538fde1f0c1998b630f76094c1ff87c10f890cce3e187ef069206ac0d48b6320da093c33d867902f2195419687bd0f720ccc16e819c86931fec3e187ef069209f43e087cf066a20923e7d06d0cf619543f9819d05ce1f3a1a4c7ef04fa06ac0d4906d0f66093c33c83490fed094e12981a90f66207a3e1c7ef0f8220845b187c304fa200a3e0c1a90f651eee3f782530f761f043e147bb8fde094c201840110391ede6ca8da505423402199c7bd0f760ccc3db47c187fa1f02129c0cd0b0a094a4e4c9c91b75197e0d483130437326c10d8d828627085c1138cb485970c4c165465d8cbe198432e4a6586520c942a486009083120c426481b89e6134c0e18512902719ec33886328a1317b428447ff807e01ca3e6c5390c96193461546ad89fa1ab23c9c793108114e63ff881b0f9a14e41a08783102528f634e8f9c9333159c2e647cd93321f3251bc4fd01fa1ab250dc5f105ad10f608c843c9033065c532480f85fa1eba2a8c55117591c560c8868d16511b3e6bd87148a73204c29c880f08e61b3c3e6881308f620624eec347206e3fcc7fb453988ee1f320fcc0830062137c10f8539070607e439449b3842e089c65c49b183a207146bc49ad8e622b9a4cec02b09b2431c726499985e21ffa4c7c22711fd25c679981bd1f4525a626f8e4c835f06bc1c1494b8cee19b431b41b989fa06e24a3cbff15fe2b9a494cb0315f524861558c628dbb048c1af86dd206d23be1768c148d9f17bc36748e98af20fc2467c0cd1e3d22e615f8d968f4b12cc25f851505151da62f882d28e8f216413b89d48dab3a8c6f582b11d791b2e36a8a8684df407c606416582ca1b2c137895e862319141884159802600440ac46b19a9236ec1618ec48d0f1a1c15f8afa8d0f1a1c68482a919e91a1e15382c11b3515ce80f86e504a9128e20583bf0df10e2611d83588293052402b901f0dca0954060807686eb2a4c6dc4149829201da0c4c99504ca26020a4c1890292159c44942df8f5e249a0c4c3750292062416f8893081a16a216fc05708be01d41229045048e29dc24083970dca12f42838add06c21a144c4869e8293052402b904508be06241ba8389013e1ac44388d23119e065c16f85a90b4e0fec2068687072e128c25e8763041e1d1c47989690ae625c216fc2df06ea348c1df8b8885bf411429483750d62015c22f90dd061a270416f876912411e5e28385fb211105261ba805f07121ac44d88999117221c417f8195029224a44d989ad068e0c346ee89c10246263a358c18906ea173e18686508b33055c802431d87fa2682166c19113b906261ba805702ba140c6068bc91f262d94293840d14761a1c337845f018601d48228189150623cc166830d0f490b3616f8c951241062606180f303121c94123824515ba0cbc18b82d905be2674166825f14361e0c50f847b11a10b3616688e9146e29cc53889470f2e173a166c2cd11da252c18e8f42859b16640c4849f059a1d9c47786b11479267616f887117d226744cc82cd133d2fa61b487830e4226c445c86b1131d2f2e0c88f4c86eb0dd44494a778a920c7c109465194ee19445f445cb80ae411a1bac40f06ea224c34e8b650b5a140c24190888a7f0d5415143759126015c1ba869d16ca16b42d58503181a42240618b890a7e172a5b2c5791235172e34e845f127a1c940798c2b16a605cc2e58a0693172f2c5b2479985c2262a0d6c1ad068e1e6438f4dc78a7614f43424d239a46216a467c8cf1155348e303809f17391dbe2fd876e980b359c68282ad1a4525e62b48561099125de6028de492e719b42e84921915625cc4b6892112ee25e423d87ae9b5312d484f4d27a1ae3c3c07b4d1d82562d4a46ac5ef1ff50eb606383ac91a7234c46a8dc9099a371a61bc6e90952425a607cc370b2e303a61bced90b263b925b9cb73119130967808eb897f710942294bf7825611b25f6cf15154107de10e81f68fd3)) (q (ReplayFast.packedGroup 6 0xafc0e58b4905822c0411087290e6a02ec599422184fe2ce441a8ac303f300f407740bb857e0b0405d818103f2003c1cd86a9169502ee05d8b0083f30afc1608b0104fe03bc59c41cb857e0b040c2c44d160106060bd8b51183e0afc5ed417b882610dc21c8b0282eb072c0ba8bd102f62eec15f8b3c82f7072c0c08bcd167a05ec5c3821702ea2f441618b1106b211341228bbf079a0f0401c8bc50f8a2f0a0c0c1cb02f62e1c59e83bf07a20f5c1aa8bc3177e2bac18781f882f7072c0ba8bd1167a0b0c588827f172e0c5c33e818105ae409a0bac1cb04fe2e5c0c0867d0b8a05d404e804f05ae396c14a8c83167a0c5c0e18b8702f613ac2738bbf179a088447f417b8ce619f41bf84410c7505d60e5849904fe2e5c8738bc70c162c440bd8185030205d46408b270936112c5df8037167a20bc6068bc120be1ca439a86a916d120be5648afb21c62da2305c1cb04fe2e5c0c0867d05ae396a1d2c44f079d09fe13f82ab03962cf413f82ab022a0a1c305809d0856110421b804f074a2d4463183a71586196c02588550d761ccc0d2844b1691182e1558115050e10ac220862709c60e942ef860b0d022b843138185093205d4561813901da035c23ac831105e11d4419460b88962d2401b843716a2189c14381810cfa126c1eb8b5d09ae0e0c39487330e9e1aec1f08b4b181a0e6c16c8ac300920c2c0dd885484ff0a1c0e5827f16220f3c2158b010c4e138c22585df16321a04560860b15be0f5c0e9877116551a060f189d28c17112c58c8ac1044e15c60e988fe84ff113c13f857116c210e45a880bb0d022b842268b4909b600cc473839b0c162d2a473c00f202d1a061eb8b5d09aa10e45a88f53089a00645a4839b169631441f04571889e10e414382ad1526110c613844d1802137c01c8571159a3d4c00c839b1812182e58983e08ae3113c2268c0109be15c439986ef044e17945c0427f800a113c143860b055a2b3413f8443184d09fe1eb844f0ce619f42398633013a1a0424c8c2d0b4e163c13f460b800a2b8405d8673089e19f42398633013a1a0424c83cd169e16b42cb827e839b1c5c5eb41cb8c16072c04e81cd009d072e5908cb519023074590844f164210dc473860b160e126c0e681cb037e02745a88ac308ae30345a548e78c160bbc17a849911cd2c8665c82db0c160bbc17b867d0ce6110c31b8a608c172c843058b3296432c8430582b917012c86305844f160f2c1415b8b328c170b6c0c0867d05ae32d465c843719ea182c15b829f079e2c945908b0d0b8a0a5c225801916320e6c26f8039163606bc354460b85b619f40c082d7196a33d465c843716aa2d44580813b05422ce42e282970032182c271839b06fe2d2c2ff8b068c1732d45808cb919ea112c5a4803716aa0274368860b121933d62208cb999722d8415d8b0099730adc15c8b2e996b110c16d867d089e19cc31b82db0cfa060416b88da960f1aa4583847e992b113447f8c009907320c64a8b1105622c5264ac2b7057a2eea641cb3d16020acc5a24c818c4a04da1cdc4990936140c1cd4c6388ae1aa48488b7e98bb08a40e9899c985730ac17a82ef11c930ae45882f1132930765aa82b7164930565cf82ab16312fa601e811e9727189c5b2c4991e7d144e0e4851296bf30743548c0696af2b5456286a915a52ca62a0823b0ad52c8e5bb8ad303822ffa581c4990856439c53e8b208ea3126458145b78b6a16dc3a88b5088b314cc29a8b4d08b22cd2581c63109092bfe37787a08ea343bc59c432783920c9c5c5877117250c9e0e48217049623fc5fe8751064e2daa546c47715192bee09c813b1591196e32d81cf15852bbe57b822716a90f7e0ca83de95bb2e9c22b8ba0959b2bf41568ae89527307c1568ba69033049440c4a7d983e0b0c5a8442b88562cbc58082ad161910ae2158bb705562d82080c04b009a04022f6c4cf09a62d822f5c5ed0bd619ec2af85cc82bf0be40af45638aba158c2644a79832e046481c4a73959a3202538c1e700ed284607e841e9337138c313837e92f7094c0d5897b049635b470882ad1c01053617c82e105e205323e5c2c31a351f263e582dd0f910f7e09283de92f706ac0d48e211b020ab4715497982a240da4b4c1e90c4e07923dfc7bf04a609943fd493989c215aa484c0910a96083a482cdbd055e3642481c0cb0049238667982710182211a46ac1511ece29f454347ff80ae1ffa246c151032212323b8c22911fd0dae11380d700560dac495475d8c860e3c1c584f507ba1dc43ae8fb0917b429c1c6442181fa1082190c32106a922766e28c4f005a37cc8688dda90cb169c33d86710c6921560148b5e8a7314e450848258a7225e23d2c5390f49208629c8b22903f14e4432481d8a7225ea408c5391e31202e29c8c5c851714e414548098a7229e2403c5391335200e29c8fc6900314e4615455f8a72157a054c53901511fde29c8ff08feb14e47af45378a7214da3d4c5390f511d2629c87488fe714e448240bd8a7202f23f8c53912051fbe29c8f788fdb14e47e147eb8a723e3a3d1c5390f451f7e29c8f248fb714e478247d98a723c1a3ebc53911c1009629c8024899314e426447c7868e2a1c7e9865c85971c8438e870b0e220b2a3e2c59321a11f0e3f080928f8314e479785491e311ef640589391021197e25b865e8947) (ReplayFast.packedGroup 6 0xe6c5d08c0917d6178c077883515e600445b8873303821bbc11088ff1e76301c10a8f751719019607c80fb00d219cc24c867d013a18cc0ed81e910ed002e07c817b00d202ec13f818100162e9c5818ad3089a178c077802b17e62bd4008905f0e521ccc78586ef16ee2c8c0e0824911fe3cec10a81a7171d00360348adb05862b02005c00d01f61aa40bd80f90302002c032844d16dd019600680fb02f603e40c0800b08ae01ac1e2806501fe0f741c5804d16ad03fe07f82c307722c7207fc06907723042035c06918020b0c58c406580d62c7a005c06906f6114c3548115023a2d5c22b803920be1ca43a785b5083e002c1c580ff08361cbc3ac87730e661aec35484df01760cbc032813d071e13e427a848f1576061423e85d90c861a34371875d2035061624c85d70939019622b8499120e228c032847f07fe180c166411d80d22e02006c18101f21cd4394800d15ce0612006c7390eb21aac39e86bb0d9203ec22b818103420db407c80690932126c21581b7165e2b6c07e813900520474026800d083e107448388fd00ca11fc1d085bb07fe1a4c24641b781760b0c26e85b515822c14026802b0e7a1bbc359873b03420db427e81c10dc206dc726852d049207c410a88611611061639e86ef0d661cec0d0836d00d202ec13f844d18022b3c5cf84dd0b6a00ac0268b6f09fa070437081b71c9a14b412481f1042a21845c5418181f605ec0348b610b6e2d4422b81cb1692060439c86ab083e03f40c2418181f605ec0c08b50839703ec07c8ac302f62d440348b61106a1ca439a81818d522cca0b5cac515a20e6c04e860510350016570839b000903ee13f8bab01f62c9408380f915aa2d547a9844d17ea2de40e081ca81f306040b58069093603e45818b2f16020f3c1b885b5034213746068b1b160a014427e81f9163200e4554905e83f3126c1e78c0d16360f441e283b916562c7c58e853307ba22f207cc17b00d209fc01e811f01de113407c8bb716722e9c5cf85b509ba10620c0c17b00d209fc24d8181007a03bc2268bb716722eac5cf8add007230343328b67013a13bc0e18605121906060b58b2500d2126c58183cf08ae303458d416b82f601a408a80fb02d6114c24d8c0d00d205ec53e849907a60f14035818108ae29ec43d84310cd506060348c0905860e9a035c06900d505ae33980690cfa18cc5b280fb80d2309c1618b5480d730641618b4e80d305d421b844102d601a4225806b1336027402786d116a22d545a4803709a20e0c39487330e561cd435d8f150d522d2c07d8665096607e207dc65b1586040442a406b84fe2ce4034c44b030201ac027809d01f605ac01a81a1088210dc10f83bf08b60c3c5678bf317ea2fbc09c810106e203f404186a500d10c3e03580fb088205ac04e804f0302087c22d81c3131d087e0e184d3043e0c3c55f8af70272283c7a78068861f070c1108ad9184604e48324221846a23fa10fcacf15e22fd45fe8139116e18f4034418180d6013c04e81c301f6110421b818108962bc45f98bf5043e12cc273866517fa2fac45b839f0d51087e0c0827f08962e7c07d8af100d6027402781c309a61b441bf85ff168d073639a86a8830301ac027809d038603ec220818103972bbc47f418180d6013c04e81c309a61b4407d816b006a10dc1c188ff0e521ccc39587350dde3c5440d85110bfe16240c0819306fe12cc3328b5f046a2bd43548af2830301ac027809d038603ec05d827f15d222dc10f8bb3170a139c594406b82ea189c27185df0d0205d4225844f1336305426f80fb04fe2ba42208bab02d62b1c09c806a81f705ac2278175088209fc1e98181133603ec5638bab182a04e48718b6683030f041e683d707a6027402788d30da2070c0c08bfd17de2fc42c685110ef23d5c49241818302013c04e81c301760f5c1e983c111fe08541ab8317064d0606027809d03861b441eb83d311a60f340b58035089e09fc60a8bb3174a122c1c140fb87a605ac01a844f02ea110421b827f0936189c2718c0d1336177c5d08ba71756305407d85b108ae137c84d416b889e05d413f83cf13362c3205dc0bb030207340b582bd074905ae1108181009e02740e681c303962f8c0b5877117a905ae1e98481078a2bb45eb816b17b108860e681810176121c15e822108962f52110c1cd007202ec2738181009e02740e184d30da209fc5cd837f0bfe14aa0fcc37f0bfe144a0e6c1750176072c20a8b550302013c0bd8b51013a112c5a484d1074a00dc1c187290e6a1aa41d341cb8176072c5658ac3057a113c56041cb817606040e58441089e2f7c36f8b548397060404e80bb009e073c080844f08960f3c42a86bb0e6606945a482bd17a9060605d817504fe06044cd8b38830306040ba8b930175060605d8441089e2f7c15e8b24817702ec5b08be7039a089415e81cb184e2cbc0c0849b089a300401c8c9503f22b6c6068c0920be1ca439a86a9170107e605d81d316c1073615e827f176e2cbc00285e315f9072e2218b2e817702ec5a282c3162a072c2218bde839702ec13f8b9b168a0b0c58a81f901762d141618b15039611345ea41cb81762b2c0c081cb106a1ca439a8b6d0d520732034c02b0096070403441cb84fe2e6c5a282c3162a041c0028f5315d902ee13f82bf05822ce45808107017600147a98ae08177))))) (q (q (q (ReplayFast.packedGroup 6 0x10647f7839a8857078c1828355167e0912210c3552151106639381cc845f08bc4f1439b839a078c823805307a612341e8830d10b618b427281e3208e0f14029848d002e126c42b85aa839b0f4c0e6400b89ca0e6c292869d00160f7a0e6c3d1039a068c20c82c3089606f47084419981a07340dd904700aa10641e281a31ada368427e844b086a10fc1dc843108410db624184710cde19dc33d867f0b56072a117c3ff13cd07361dc81cd034630341e8843507a60f14117836d058636821b6c36d0586368a1b6c36d07ba111429984d5085632646568cc70342014427e85b5117911161618daa88570f745cc87410e6e0b0c2568d6c845f382c74a8cc51d223a842158e9a839b0ee40e6844b078a3a8a0e6c1a308960f441e98dad1d56333c74c803509b208d483e88b683470f4c606822f0376078c0d1852b07a211346858d2f19ee322469d8d3d116e111421d86e71a6e073469a452b834608bc0f1852b078a1134699452b834608bc0f1852b089a15461dc8d308a57068c11781e30a56113467b452b834608bc0f181bb09ba13e4226850d87a632220d1c44d03451166113845883470f1421f81a289f3089c29544598a56129c286441d89b213746b541a389f210d420e822f181a00fc27f844b07a20f4c1dc8459034514ae06d851380622544255450d81b6020c85a84aa89ff148453f441d883a13e6680844b09eb0ae46af44cf8fb211aa20ec44b083905360a687c8895700c45d6441d981a0f4421a83d3087e0ee4392846b083a068c15c8d591ac61c246ae41a39aca164c0d1449d846a14cc42e445980e23cfc02a846a87bf204407c422f87be01da0d1cd571a1e35946ad8d671ac2324427e81a3045e116224dc20f09362f221efc3d307bd002e2ba800a893714a410787dd097a2f9429244879b4e06f470643dfa08e014c1ef8c0d00aa1064246801711ce126c5e484851e7e121c1078d05136625ba24dd04700a60f7c246885b208e0f1402983df091a005c34e849b07a216aa24dc89f0fba215a1efd04700360f1460680550832014c246801709ca02ac1ef88930ace239c1228247090e1a742d587eb1fb6176c18b84350f51121e2428f3f061a26c469b43dfa08e303402a83df0833139442084190a4e10bc280847087bf22c44d2892713462654243833f0d360f7a24ccde51df20ab4737448f9b4a06f4705448d80f213fc12a448b93462694243c477116112060e281d11ae911fe431886f04be211a23ec2c31a8911762a383ae88b7211c1ff89a088b314cc1b784d50b6a3d24790445786c21f3407f442b86da10aa218c43108ae37cc3848de888af03f41b7853308b21c246f58ca308ae35d222cc53301fa0dbc6bc8ca51bea115e041802f0b6a1354356443186de378c6f78ded1aee0f7426a85330346014445e85d5150910ae2da84d5010600bc2998a368843376c6ec8de11ae6373422b80fd0b6a424c354441d9a0233fc6828d030e1233f21fccc0505860aac739439f873e0adc14f8d20873f34cc1558e50819702ac392407389ca106c01f839f0762102c1fc80cb00e5106e2bc8fb6883311bc426839a882b009c78b4413881a3ca21e7c3c317110e9e34e85211f390e961819006874324a44828cf8873f347c522431d934e211c4d28d1f06390e6e2728526871f1384513438b862e1ec21bfc5b514210dc62678f0886af00f408a43278af2102437c83f513890c3e04780fa85ab063c17889d6850319ec283824d072d001600287c084ff00145c14221800a371a10fc0050ab507e600289d083e7001416a41f1800a0a020e7c0050c11072e0028a54836f00142e341a7800a17020d2c0050ac9061e00287d4830b00142e4410b800a042a0c0c0051fd105ee0028f2c82eb00147ad416b800a3cba09ec0051e6d04de00286b6823b00143ef4115800a16ba080c0051e4503fe002868481f700140c340f9900e18da05dc59318b90276018802f19ed01ae1a3819c80d31d54790406580624212027c4bf096e1492006ca5908ee2392005c55d0b5500160028443000a01a405d832f02ea2c0c005800d16c22c0402785ff0c6202742f68065169e01ac1e28b4880d71b442db849b006e22d4399872f0e561b143b98f150bb214342c4841101a20f341e583b315c22d742a88b4c80cb1b4407e8ab90b6e10fc5a488b50e521cbc395874f0ee63c54210841f0bb2143422e868b0c86123c2c5858d10a1013e09b8004801b00140ba800d05861d441e7400d800a10fc00281750ea202740ea806900d6027459788b50e563c54368800521c23df2005c00500d2002c08a87170902013c04e83cf001a070436885ed006a10fc035891f0349002e0348b0306e2001405d8b610b6e2d2c5998b010e2e120407e809d158617b40e781010052002c39481a5087e2d22005c1a30d4201ec36881a31e1612c4350864908b207cc1248b5d10e62cd2002c06901f203ec005800500ca012407f8b6116962b0c5998b01005204e438b809d0da217b40e786051f0d03fe002800b01fe1c5c08ac06902290196002800b00d2019407f839b022b2c6c1618c0881ff03ec0348673093219f43198f3e80cb126424d839516950016005827f022a239c0328b391696178c002406581f203ec005844d11ce01a40328adb159e05ac26e80390955019600580bb089a239c034827f00ca) (q (ReplayFast.packedGroup 6 0x22141a2886e813729ac04d81af00022a2c10d8541042a302c2bd8079040e045a04dc0011ade36e4279837519362a2c10a809f0136111204fcc9b1ade0dd46dc84f30b5d026e019820a800306bc0a08215044a085c11482270002337471b809f0412030470a8255037a026c3f780c104aa19e40448827203e083475780430792002c0b683290b8a03bc358420d9c2a407c068824909be08346bf8c72843b002c0a480728413027c11482250002089c66e81af0492085480f8e15037a08241e48eaf0072302c5bd8eb317fe1bdc398905e8413407c75d821d1d5e002c1de8c731d6a0374605887916f6082210ece15037a407c12484df041a31cc025821981ba16ca106cc0d128e3aca104c3dd1d65027e1148225000206bc12482151d86075480f8e150412030412a809f0bfe08347858775103508361d18bff18e6246c759420b8b761624605420984520894000822719ba12e46104133826603ea103c1790a56081c4708994840f09ac136886e838b3a041618d2a80030f5c0d782090af607142a08227044a050410a8f95022e01e480f8caf040e05e40de800109c2167c2d0852b030213242818aa7079e2124138899684130f5c0e28541042a24e4000c1af044e08941248cdb03aa32bc1e583d119ae33442cb800083e711f475e41c5835e1ecc0d78bf9184106be3c58209038a06bc10a81f31516083410c822d1b1a2d6c47586010a9205d412d8ae3097a12d429381e318a635f402581bb081e314c1058de8841b07140f98a8b041206bc10a8b411b7608746c188eb0c0212f425a854902ea149c0dd81e31ade311c025825b01a2131457c41f387ae1e2c10481c5042a086c29481f30022005c106883e84170374016906300cd082610484ff04b50826104820a84b308641168d8c8413082412c83430da6096c073834b038a0f541e18db91b06165c67981bb1ade170612580008b6336cc1ee8db08687096c0e28313068613fc07843438b620966598834304b224da2d8c215038a086c29485b1078e36bc82281bb1ade13cc3c58c9b006616242ddc4d1156d16c60e282150436326c2949045037635bc27981c50b5f36d42cb81cd08330f446d7421b843608641158c96878736bc10c8d84862736e41158ca6839b134455e41c5835e085411282170452089c0e6825b038a38dc5f08cdd11d6180425e84b50a9205d42938e150376078c112822918e6012c015822719ba034403386bb0e662b9c1e98eae838b096c06881cd042e08940d783130da60f547168cf303c6317c0e28dfc8627089410a83130a52004400b820d03e61e2a106c0751836168407841f38b3614a42a080b1011e14aa0e6c1f3079a07320f9c225044e07340f98cda841307a467941f3844a08a41138cdd0f1616241e38cd103aa32bc27984d303e614420e6c1cd04121b4c105c5a90f1508260e68229042e089471b834b1c6a0f547168dfd09e616940f9c9ad0ef50736112822719b6335c65784f3044a08a41138cdd0b4a1dec3988ae707a233420e2c1d3106d06be1058215035e242453581f31b66096c0e281cd0282083436988eb0c02022407280e701be36ec12684bd1b6a2b5c2c98db107ba0f0c10487d70b9a1062106c215035e07cc54585290a82004400b808f041a16c42d745b795561d222d7c1e7035e08540f98a8b208a14a2222c3c71b5d07ce0f9820b83ca33ca0f9c22904b608540d7890914d607140e681410b5e420c36988eb0c02022407280e701be3ad412684bd0a92082c75d8ad71d660f741e1806d03ce08243eb87f5043e07cc0858a6501f6347422245af844e08a40d78a6b042a337429485410022005c047820d0b5e16c603a878b0b3614aa2d7c215035e08a4535822719ba14a400b801103ce01d21e7ccd519a60f7466b43c3914a265a15dc2bb1b7906be0d78a6b1b0633cc0e685af1ade092c3c585211416234417f8a1e835f33cc0f2825b14d6085c18982291c6e16bc073834b0f1637f41ea8e2d0072137c1e78e2f078638c40d784ac8b5f079c67943cf879e30322c5ca0d14c1159602b886a8a57050428b84e10b3e060426444ff881e1e2a104c089041618040a0803b00da1fd4532820911b510660f98f96839b07341128219045a08ac6c08dab0da632621cdc107004907160e681d1038a35ba0e6cd9d042e08a41138e251cfe1b4c65f41b589ae260c2aa416182a2190c0b0405380a61c320d1c0ab06b1002e225800a828f06d414a81290735002e1e9800b0a56123429083d1025e07340d181470832230408c892e828f10640938b9d05e2051a246c00b0a5613fc246452b87a614aa104c28d04120092117c22f10b1156e24d82d68a570f4409781cd05b6236c4e084851e7e33bc37a4419856e0aec655413b82e6060c079401b8a2e158a005c1cd05b60f14823801b007e10fc00540cb80aa032c038412f891a0fec606803f086a0f4c21f813b08d604bc20c413b8a56068c0e6848d089610fc09d85211e7e156a09dc13b0ab70adc15d8df4827704ec087452b87a20f4c65d843f091a0fec0e682db007e002e823800b002e14044018f88893719bc33d85aa891b07340d1844b078a10aa222c109026510c62e2881d032510ae15b82bb1bd5106639280708737286c16b85010a4507361e881cd03c6411c1cd84190156015421881e3060a0c342f8842a8863) (ReplayFast.packedGroup 6 0x3a4c636804d040904de05480ab025e04dc4c4436d85e223e2097c0a9015604ba102cea718da195c6d3412f8ac6104c29c851d0a2e171c05485d9197609140978485081a2b5c102840f0e4a0db2102c4850ada108c3eb82050991103624280a9048a091c65d8f950a3a145c5c48891081a3e2c84a809108ce11942318a2d0fc20c5c3eb85d108921112097c0a90826091465d851708522b5c097840f0b8e104c0dd86090002126c39286650cfb236c250442980de01b428e8517171222442068f8b01220e6424d87d70852182a339c1b708d919ae100832c8ccb11cc3e945c78b8e104a32dc2dd05e2237232bc4d90d45192608680fa8827104c05580a88c7b26940ce89948827104c2b145d5975a3fb479044138a72176431e80a9025e175434e84128c7b02a42ec8245127e105c0a48890868f249c4d58347132918ee34e86348c23297450e8611153117f654c88f514ba17f44a9433b8676254a308c68f1c1d18263048304862b2a644a98a5d0d960c522fcc7f50bf10c564a98315149d096e12d8a9886772a6447a8a410676293a307c9430f050ca60a0820106520a443eb460b8fb211b22e3c5d90b8d182629c860583c6158a24bca9f12ae125c52945f9811e084a07ac0a9015603d22b1c40f0ac517662b380a88a73103c29c4563944a02a229ccfc1015104de207872505ae0b44337867b0a02126c0d58a3b026d128674588ff1b4d123e30180010bf1120607580e301f509c64ea8aaf0a71065e13880fe82bf1a743d240a9832e02a429086030a16000446189eb13da057c4ea4325918e230446687af1135065e20783250c0616a42a68001118627ac0cb89db13fa06542404197800227ac46189d5032e180c2d4854d000227b4240c3410cad02a600080a912dd058e0938c45038e35b209bc3630b3e15742b18227030a0b62093c1bd03a6074462b40bf8902123a054c1bb015204dc05f860302c625c2054c40f017e04dc0dd893d024e126c2ec80a90941176605f8127093606ec3028136824f049c09b81bb017e24f45e484e1044e4114304803b0bb1182609b81bb127a02fc5e482270c0b1c9425045cf8636073a093c1bb0b9e02fe207869d037604dc30280bf0002049c2d540bf8b4217b434e85f106c608842cd85a1127a20040c28b4308be02fa302c40f064b1a742d682578002049a09bc137036300044ea4137826e00040d883251f2a097c0dd82571386203c4964325826e180a0d8c137000233940d8413783763e5400082e5064a2c5c00082e5026e2abc1a98e07037a3672192c25f04ae24b43d789be826f0004239869d0c0217bc31b90cf026e138c2ed85150fc50b9617d82e5117d06c600088c713f6272c19281b11f2a26fa301c00105cd18064618e1f13cd17f634780068bf3230c4f689e7092624c22fbc5f713be0bec46545f785fa2eba173c61113d5075e4b688ab05ce25aa0dfc1d7037e316a29cc9d51722279a21dc987090610ec5a9446f86c61f6c01280fb021a0b620bdc69d177a14e42738634826705ec09941f183e211bc2644037806e321a17bc2f505de0bdc476457f825615fa2f6c3d701e1177e23d860e8bb31f6c25045d580163dec0394163861a058a2e6c1311e7d172628085fc8b8f14844c4453d91de250227ac0e50a7910ae614842b09e90abe1578d8e8b6725d40be86f88453061411445b18d3a187c22b835284b3096443f421fa07a01e2062c36504aa094410f80c5182516be11382d88aff1094235454782f6117a29ec0df02021f5a26dc4db09be217c6fd422d865a192c116452b834e06dc22944ff879603c225cca4b1561123633d86710c6d11f6281846e84e70d8407f813704e511d6325832c888b15b408944198cfe05fc3e98a08880b245408c896087f3028c3ec415582aa03ec084832c87c70eac37c43cf94c6175c530425b949e096c52041738d3a2192076c173030603b21e1c67706360b621bac22701fd0d2e7198dac85bf26544d582df13490d164ca8b9113490d0e242826a867b15ec124825306ca1a7440380fe862711cc7e642e18a7a09ce32584c884db2a641368a9e84e3281c2fb84c884db23ec4778a4684d730141fc8e131be9096e0b38a9684b320e4442882d016e220a116c64d099108a60db8112844f17e42fa84c8844b222c23a421b8492094c2c1857f1022204a10bc54701fd0006000821506b108365ce901504a9082e0588250840f150426441af81ae3292006c00d14b905b651982e111c9058e4e0848481271f5c05e8092815f15b44c2409f8096026e06e84c48113335c06d80d718e1000604d83cd0136081c0b68089042a00040b180ae8003083404d820702da022400081af203e058c61085a916f6027c1f1820b188d083610380011221058e0d7901f1f2a081c04d8095000229ac6dd8db50b261e6c54a88f712aa1a6c0b1409f845a314c6f480dd013d082e2d8820981ba21e2103c3d7013505b60008259139103ce1b389948137000454583cb013606bc7ca820700022a2c0b6809b035e030407980f1203e09543cd889f04e6078c3b6833d1f2e3672103c0011b6a08ac651416d800205b45358c9a82db05b40d78f95013505b60008313045636d404d80f101a22a2c20c859704560004268803311663d5439581bb1e2a1d342dd90c1080a13bc6d883db15ad045e80f848c813f))) (q (q (ReplayFast.packedGroup 6 0x269235dc69d0a2a20840028636824f058c0938c4282973dc40a546b78a6a36020dfc1bf111d0b5e11382d68a8b27041c987a70a0e0b5a17fc829109e0bfc4224429889a0f621a4c22705a505ae2a2854902d50afe15f8e7a85eb3aac6d582c3055a34ec4c88e5485bf3a8c1568da4837f06fc1a44061800210a4000896f00020bd435b80a900c20b7c63646b780021ada17ac0010c0204ac2f788c305ea1adc054869d00c218dc62285db086e113c79a8c3b052e248235bc95f13d110a61738429111e25ba352c00112dd1a1e2728a2686930d2462741c5838a3672342c67b2079197e32f8a63069a25122b5cd511b8a0aac73244c3898615aa19ac9ab132a0cd44c9465f868223c2328c953151e235454c4649821e1acc3e38a8d1531185e15f891883e707cc6da44cf8b32009225ecedd096b0ab4731445f857e0a9473443a18d0e0e820a2c2a71b7101d603b80a900ea117c055814488df17c4237410b8216133a230c363063a40c222ec4b31f3d0c7608486488617181c03c883e8437086c5ce42ef84ae2e7203ac685112601d403b8bf9173a095c0fd83550796259a175c2450dc2091a16fc2f505de230203ac6cb00e902fe00080be84bf197c6f24075985601d205fc1d111fd01d6000825f017e0c3403b872500ea0c141b182df0c3e18b410b82eb0d0a0c2c82283ae8617052480e83ab097a216a05fce871b4a02fc47f42eb80ea0b7c3428077208a185c55342df8292097c37f830d0bfe0b7c31482eb1b86379c6518dcf0dba00cc1c1872b1e2a243c83b42eb8292097c1758ed91d8e337c26981d509e22d1a175c001121e23fa16fc25f02921bfc1828685101a12d423082de84bf1b2c03a868504be411417581490e120eba12fc30b08e60c74342805f00ee1c940a4845d203a347c44c825f136e194445686d90d4a001c3cc84928d4b1b64003899e88bb000403a868508ba1d5a185c6850e1a0c2a30bc4e1113e289c68f45cb85e2043a185c077208a0524392831d00ea1a14185884d0b960bac1d7430b8d0a0c2a2e5c4b50d490c2e0a4815d0616172a2a1c6b70489085e2a1821688bb0efc20b8244863b01d4342845d00ee41140a4870901a21d8418e445d861a0c142f880750d0a185c03b904505d61c940a4845d1a3e407412b889f09791176182830d208a18b422e462f842a1aea30bc30d060a0524342805f0c2e18a4406870d096a1e6c08782790d662a5434d80068c2f0c141868685208a01d430b870d0c5e1172386c1490e1340744494617861a01dc34288130c2d1b2e1dc807488bb11743b081a4880b298c4728493128901d6342814900ea01dc03986cb07b101d66158074828b095c06a885a80eb01d4342814900ee0514487847305bd05167ff84730f360b7c13c86b3067e1e0c2028ab3122a1a3c0a246ff80023a1c74f90d91b491b8e40d86df89a62ed205cd0dd211216041264075817201d43428245048e1b8444940758dbe00fc34280748dc307ec1aa46df87b202e605c80770d0a1b2e44f8617973a224a05cc14900ee1c9405c884d0d0a224c25a8b9d17f2185c12b8c2b134a26540fd860e8d4b00040ef8c2b094112d6245800d04f23d8a23cc43716a5108e23f8f8d215102e603b80d102923ffc23c8073096a02e4342814900e60c3408d879b05e6108a05cc0011dea37946748eed0e8602e225ac4b508f31a1403b81491ffe0574000830b0c2e269c4d089a508f20ff432fc8ff1dad0c2e43883130615172e000830d05ee077c2504111820e044225ec53905b10a662248298896b172c03986a510e20c2e185865086eb188c32f41f19f5e07c2172c0390d95098e1b1837484bf097c13182791245075e17281d685d712f425a852485cb0b944e382eb118101d612b80748da303fc5ce8a7680eb216c06a8074806f00cc01b46cb806200d464643eb80ae0faa364c6770cda18ca12fc25f12911aee48488f28d6f105c1ec46b3929e254a356c8250cf21422355c509104915ae25b856a83bf077c67846a98a6e0fda17bc2f7115d097e491825f1275098e49182631269108e2e5865110e23a9474984f108451a962e583128d0b02a403b46818a6606d2153c2a7057a0a9469242a79cbe0aac6a340f79b2633ec1538dae810b03dc37f80848cbf186c110881088af1a7422b40f588ee206200dc0f5003516de2cd85b68caf12d440f46098986197a302c00116d517de2a387f08bcb151c3d1428580020a12141c001050506460c887b480e701cc00545d982523eea2e8c0010bc904ae095879c81eb03d43df454796c61efa24ac4951e4d12ee33d8e1a8457135c69341ad832206b20adc22b02b5121e11a885c88ff06ac3fb4301860221d2215c2bd057e34f2214c5f71215103e24384a084c310ac834416f875e0f6209bc47f04c209dc505412f8d1e12ea054c40f025e04dc1b180a902ee05bc72485470e4902a6214812f0be202a416c45c79b6e336475f87e91d6d158e01280bd0f85156e4728119128902a620780a88a7309142248212815302a40d5812f08521a742ec85ab0b52146c3f5828f0aea2dd409b80ab01e209148228212885302a4055840f085111261228317048d10a621485d9025e1c942ad4429826e0c32211ce9d1d4a33243f48da6826f02a42b381371311104e01890bc826f18140548567026d10367868802840b) (ReplayFast.packedGroup 6 0xd541b0826286730c2407782d886431414844431b8292246c80f80b4851f092c171426381f60c8407f41af9f0a06ba12ccaa5019203341ca41c78bca3efc26341af86f212cc27d417786aa05dc184405d87ae0172076c47d109a2ac205ec1c7037a313202ec33909c206bc318869f04b203b4078895b08a2148c26081cb076a12fc281850100ba1214238856d0866193c02380bd099d05de1708177051e0cb212cc339035e18c4270821502ba148c1b981bb097e140c80f85e503f6122c53f823b12fe0c8a0d7c4ff04f213fc0d741f184a6205413387fa835f16bc11d833909c206bc316856106e61efc1b28f85049e0de453f817d03e20cbc2a682db08be0c6400641af842a0ce42d785610d3e0c243df84e106aa06bc18d828f0e92098a0d7c1bb02623cfc0d782588b5f13fc12081bb06e6162e10a81fb203e25fc2088a7f064506be0ab88ff035e313a29ec53d12ad131e263824e8abf298c54e826714410dc647f8ee284f7341447f8d5084f31bfc13d888104f221ba1a2c23d09fd0ce61b8823d09fe0dcc0f483cb06720d12245c411076a233a244c27d14850dc61eb837088bf0c642028a5c86e313fc1b8427b84f609dc52f43799f0a1794533824e86e30dcc7c281e90689064e0c98da90b5e0c2218cc5bd033a2a643288953151e23d4308848913b905de0bb831905b10d1637f841114fe280a17fc34506f20bfc6dc8d6f1b7a1cac78a837087fb2a7454c83fd15090ffe6a788ff1a010f7e30a868d0d2e2ad2063c0c712050de647f834511fe117a1b6cc9b11fe33421a3c1f511fe2d021a2cdaf1cb20ab475843239d5a23fc6da430f8fb60b62185c29507410c066de88ff1d61065e33786770cf6065a17fc6dd11650a9e15382ff060103de172803701ed0bfe1558e5905fe380a180cd0d19f234fc17fc1c311fd0aa622986af074109fe0198ca2840b081413f82a9117109fe73982a51be908167608e5d055a36da0f9c6770cf619fc0cb41d783e605b630b8deb058234020b1c3470c79022604480db01ba30d20afc00113790236046830e82133d04664409b82120bfa002c1630ace001404d869d01521efc0af90670b4e18d42ba881082c700140f58001013602a4185817d1436075c637896e818b196c0b6409f86461b62002c09b015214840028a1b02fa01e409b4005813614840548301013614840548005013e166c2b38061018a20fa04fc09b0a4202a404f857b026d027e04d85211f120014197869d040a16ac1fd81630689001604d85210d3a02a43df80050b3609fc3d98541013e200213fc5210152159c41f4005813614841b6869d01521efc002861d06f2167422b827f05450de629080a916ea04da1b6c5150a421a7405487bf0c4a0014030859b034e157a180c365026d08ae2998c5c836b162c179836c82af31ec06b8ce08137079417b809b02ae07ac63780010ace25ba0abc09b0ace026c2d08157029602a4000885882af0f5c04d409f8ace02a404f80b1030205e40ab80790a51027e3d9883e8137027c04d81eb0b5231bc0028485138202a41fd8589036a08ac45889a513521e344c641b5909e20a4180884a813f026c0f585a918de08141fd809f065e0d1204fc09b03d631bc2d483b70b1200041a38e7f013e319a04dc1b507f6026c197820502c607941a241b5836a052c1bc41b581360f7c10a85890472058c0da43798152096204dc09b048e0f7a04fc09f1b3e1adc742409f89ae00b41c190d10e662bfc6d1409b879a026c0dd865f013d026e102809b09360f7c05487bf014a02b424287d9026e02a43df901f00f22dec1bc847087bf07940b186a4860323bc42141b5836a367c7468e091c4e28e474341b5836a23fc6d5422b8456332a17ec53520b90bee0b7842d1bf108ae6198cc1005a32b42798ccb0b763302102c1e5040a11cc2b38060840b11cc0f28005840a001483390cf0b520fec1158f9d05ee018445d8345065e3f6419a422b815204da102c00520ce433c444887083130a6c8438bf6826f04dc0c441a588fa132440586728213042417d8300821320ac17e8832813706fc6368e0d0096026a04fce7b1c0e319c73c809f1cfd001600282050d3a04244a5848d0349042600282050a3602a43df81090fd617143b48f888213081430c851b01521efc0af869d08ae0f7c1158769143604244dc422b9f1200120d2c1a51f110016102869d01521efc0308005141231b4753822b1b4e0ffc2ce83c9199209141b586bb0a963a5a1ffcea71d3a3ca41ff422b9c1a012c0e38ea701521efc0af869d042a3a2c04d859d045618dc41086570e2d08ae504869d01521efc2c481a70456200204dce8b1d4e026c74e4005840a1a74093848b0bde18dc4e0851b01521efc0af80610e5e16743dd845710020a5432b898d1302264c1448b951c0200141258e208e5f02a43df815f0d3a16ac2ba83de8e2f02a470681c7031108ae50486190d96085c714877704563a5a0c4c189108d081617b8061042a049c438802118da3a9c7068da70a4e00ac02584d909de140c1718061042a081413289948e1b02b40234709803a1fca1ffce0d18da018410a8da7037e13641ff81528d6f14cc4ce405980b219622a9c5531c9906d647f86b703691bfe423899504fa269a36cc5490c9d0b7e16f8e5088b7116c4d246cb835200121ffc9a107fe)) (q (ReplayFast.packedGroup 6 0x89c5128358856719bc4b9422787960aa40f480e10152114411382ef1f52083c47983fb1559038602080e0844f102c0dd80ab1fde0914370830912b608540548451098203447d488e70a723e0c2e682d90866089c26584e5056503a62578a7a81c303840748114863300044f442b386e20d0a154c1e905660c64318830306da03c41e282a886db0f4c154431986320d8e1eb84fe86330acc18c80f100020fec7f78aac86330acc7f781bb05b60f4c1e68603015229bc000825706460c945ce86b106720c642c9849314010ce600089db1ba627e2159c35903d202ac0548a250566102c4b1833906bf146430f862d06aa09140548449040207ec5ac85870da10ce60548a25056602ac18483550892173419c43478152225c23d810e868737146bc8d7f189d0ce60988342865b163c141431980020c64497432b81521acc195409f830a027c07f432b914214f44a9425d800202a412e4329849601443444145862e051205ec0bd18b10c865878b3b05862f3a18cce4b12650c2e26d8ee68327064c2384301873e1eda17fc5d7092d0ba63f6895a8583127c3c187630eb627644f08e7d125d0afe4fc89ff119227345b9869319610aee00e84250c150ad61a9830a85670f1c02e42a78ace01720edcc3d1a8e076c67c429585f213da0fbc1c903ed0a4e3898176851f151c32b41ab83560e6a103c1a9040d09ee3df80a91029051e2e2814684c70ca4195409380de024a10dc34d14f105ee0bd85a883e706ac21841d786be12520e2c5f505a506b606a867b081905de0d68177038a0aec67c41c5856a0acc68441ad838a10ac6d682c119ed064e33781f28307060c36a82b5057236d20c1c6d5057e36920bbc2b705620ae46a54145863a0a4a082c1830d061be2081c6f907e616041cc40f781ee00bc01a8ca281ef34040188c8e80e30f4402ec05d00e202860f1807480e3017403a810501a2028427381bb00e208542a682db01ee0cbc11f823b06aa158408187e10e4a3dbc7b6862910820e540f8800d0ba63dbc26485090a6e192418c4103814203dc1aa8561020a017411d8bf9047e01c407580e3076a102c2cc81f106aa0d8427381770fae188c30d83e50a12047207bc10501560284273805d048215040a0810500de174c0dd8071042a153416d865f028a17fc3148303020604ec3f08725109a064c07b85c5052a13240fd84ef0a120c8c2e385370abe003435981ad0fcd064e31481411cb6047c00e83750436142417490a88207197c03781bb042a03ac071810304f603da0a2c0a109ce0504082819307961c92082c05d0f7e02842738467028a08ec1aa817706064004082837282ef139c7b6845d0b7e05da0a2c3cb037608540eb40f7828a0a9c07b8daf064236c20ebc65f06e60c8c80f8a7e820b1794127817908e902860508355020a08ec11f832f00ba0ce41e581d700e2017c16d826306060a3c357845308e617f43c18404851f07c43f0830084c70d5439287e102760c241e1832d059e1a7c05a80fe820b0ce41e580a1047e1f8411d805d00de01c41aa811f01de0cb47df8023051e19e435583088143050402e833900da01bc0eb826306c60c0c05a80a1074211941bc869f030902861818363028201bc08f80ef01420074082842311ae42a2131c65f028201b416d830905fe0e84232865f05fe0e840a0805f0482098c08884730bfa1e0c4728a5f128a156c45342ff8bfe050403781bb042a03bc1a380a105fe0db2219c43311290ce60eb837286030cb423a86ac84f709040a08263003a42b418e42638fae08041494103823e040c08a8fe3003a19fc33a82632159075e0eb823b17f20944197901f0a9a0b6c13d881308e629fc22f427b83ae08ec12883550b06151c1848f471049075e02e81d7007608f42638bf908cd075e02e8071042a09040fe81fb079607bc80f854705b60c040378b9d0e4a1f5c33d897f062a09ec409847305b6110c307879b03ad09ee0dd83390cca02bc13d8ec1058636da180d01906020c0c23f430183760c0223fc46705260e82180c97f06020f3c23f85d7110609f454d447f910a298c13e8a9c88cf004c62a4465812a039406f87ed060e0c72211c10306710c86278890c8637031c1fb428f97d20d54082810307860cb205cc051051d01c602e807101720c84241831a8143028427a407180ba02e421180710906128c86e442381720174038848508ce119402b83cb084511e625e8dc2884702ac3f0813b00ba01d403783090d3e0b6407f81ab030a20941df8f6b051a11fc0494071817201c4241825906e501c602e80b900ae01c4009848508ca119c1b981af203e07ec56b84bf1fa10fae22c8d5c817302e402e842306420fac33d807500de032c2368437017214ec02e85050ad20c843b788130611108e05c805d123616141b941cf83fa131a05cc05d0846015c03a806f039e0f2c065848b08f202e21cac917072a37146708edf100a38fa1cac39511fe37c2245cf6d08ba27bc1cc41cf80ba01d4211806f00ae0f2c0e783030156032c05c8b5302561abc21c84a3077e29d424540b9877e02e2245c56304760e820e7c42300ba0f2c055813b00ea01bc065805706121a7c3cb82d901fe04440e785cf08fe09021f1c025018e0f8a211c05d00ea06ec1b981af0476162a1cac59711fe35e42e08d8a86f3090421183a084c7) (ReplayFast.packedGroup 6 0x330c01c84fd0171040607580e300ea2cec6b68d810202092c12987d68223044464c8d6d1b42360404e812fa13213f402886c121c9044608881330e3204ba099c4dd09be3a3a088ce2b0586344a048c01f00ea078c04780cb01d6038c036806f037606a406f8111012211bc0128133027623fc59d8dad19ee0514157413b83ea05144c54133820207d447f8b3a8123039c03d801d01222fa418580a901a204cc1728e4d0dda1b0c39880991982333c79c8c88826736ac64c8dad1b3e368c67b809d05523ce2097cccf05863222088c07503c601bc0bb80ef0545037e1e5801e8197039c1e586a6812702a43cd80a90b95008e6d380ed1d15007e047807503c6008c3928a1b0196053403a81e3011e007c60680230196037c3928a1b0fc2147c28c80a90126081c1c4813505260b841314093804601d4047801f0fc204ec3928c0d03c6032c06f83bf0a3e14645fc80930b6e04bc088822d0a7d04be30e862b088610b4110836c81bf1c9442081bb01520f6420b824511e618044f6835914de0c8c087879b025e1aca065c13b0a32186431080af1022085c11083d88047008c0d18140804701d404a808f0046186422783070c42039406f851900da20440b5822101960d641aa87ed0c9a0552065c0df00ea023c28f80230bb617dc05482430f3d008e00f807503c6039406f8075037602a401180cb021e1e6c35980ab01460bc408c835112f60d843eb84f5063a262c085ccf701db000447f40cb81ca037c04a82610bc60d5c14e8c17055a2e8a011c0a3028201d40548183021e1e6c35982f1067e05dc5dc84f4803f007c05583c104ae093200fc075203e023c28f806d00de04ec00f801d0046032c0768537084e0a44210825681db023c00f8d1f02563bfa065c0230a3e186431080cb049a069c10b881c8197008c2ed8536816b09145e9820106a9007e03a806f00da007c01280af8ff609ec1338252803f1c9403a808f0a3e01b403781e3003e0eb441183e3100e3bfc24186710c6e10dc236408f80ea01b403780a9161613040478133015e007405180b507c60eac3a483d8816b30340478075015e028c09981e3037602d406583d901220914479837481971c9405484c108a2138407682d71e7e000433e40b5981a02bc04780a30e4a01d4054813303c6142c02f8485016a10b413540b5890a270423980a30e4a02a41ec87ad012217845fc824511e6273c12e83250236177c19c40af811e04cc05484c108a201d4036806f004a042c24287d905f202bc06180df02dd02be05484c100ea01bc0368025011e04cc08584850fb20be40f189c101962c2c22880b5181a05bc05780e50cfe03ec27a87f5056902d603a81e30152023c09984c100de01b401280cb021612144e087d905f2407c0e583c1016a09320e5ca8308e602a41ec88f3073a236c2de833907be29bc16041338152002c27280c318d5042e08580cb00ea078c0dd813303960bbc67780a908a203441078394839702a425c41338216032c05484c100ea01bc036802508a2078c06f80e508c20bfc10783d708c233344e7840e8217032c05484c100ea01bc0368025011e0b9c79f87d905f215fc15d8c0d0502407c1e0862e819702a4260807500de01b4012808f161611440f180ab0196042c2398f3f08fa270417c8523057e138c29c88db05ea0b7c2c98f128217023c055813b0fc201d403780cb01521304036802508a2078c10985d9026607ec0858fef0a720c7c34f88db0396008422184448217084c05484c100ea01bc0368025026607ec04780ab0276032c10a81e303762ac44ac887305f214042818d1f090a002c34f809f021630e2099c07503c6176404780ab00de032c0dd850b00be02a41228ab112b20be42818d1f090a236c005813314e5084e04780ab027602a422882bf0426091455889591ed6140434f80fe85f302a4558826b0ada11f215fc08f0152114480f80c100160ebc4dd83d884d7130422884e11562202c6fb4133842a042e054810f02360be4250408f876601d407383cb057e09147f7840b181a03ac07180a909822c2c228806d00de078c0858f3f090a1064195801d011e04cc7d482990692138c135432b890a106479f824501521304585802508c2172417f894d0d3e1b4217fc0a916163fe42fb410b80ea039c1e582bf048a102c60680eb01c602a4260845100da01bc17f80250fb2042c057867b0cfe2e742fc84808217106408542ff80ea078c4e080e701c60afc2cc840b079609140f783fb065609b412d82ff06ba288c52642bf80ea078c1bc8001090a270423983fb00be097605489cf057e095c5ce833904ba1a5c6588f2a872b1bd47538da71d16332471484d70e310de6205800b00ea078c0dd800106eb0b9c37a84a086e323fc26e8e270e323302194c4fd065105360a6897a86db008c089818510390ad67d382b486bf01dc03043438062393216cc02b0f210aa639487330e7e1b145cc8bad07b6436a113c8d112ca20b2102c61312ad038607085ed0796038610280e1044e0aa416d88e703d23fbc4ad80f100020fec2058f8310820b62102c0e1044e0d64512896308160d7c0f440e1844e0aa402080ab01c2047c077812b06b229bc1a186310002180410243438152309418c42d98c0209c2113c22701e20aa451282d9008203bc000830902622314242820485b3)))) (q (q (ReplayFast.packedGroup 6 0x407c6888d3d000201dc6b5841d147201a468c834302ee0a7c649803504720c5c83d407787aa0eec1f58c9280d31bac7ab80011a12153426c859314723c842aa8d191aba14b41d58909077a14e40574051803e01446aa83c9078e002c08183b1192635ac1ed81bb1aba2e646848c9f0e890146028801f023606ec0f18d091a2234f42e886e71e1601a46ac8bff0372092416285e680d3342468885d10dce1cfc00f805707d230344358d5d07b6324c5cc83cb1ad5014600f85a30b3a16846b581051aaa033c6ac8d1100ee13f402880010b122cb40dd81e30a2e14746848d3d0f4201a43738d5d1e1606e487282c71a3200d40c28f8a820b102400540cf8b4235ac2c483e91a1235740348d10815f0a7c01a401b87ae0224221808907a2148427085a101521efc1df85670aba006c0b6800f008e1c9c24289c1015e05fc08280011f06273c0c985c3064102be0b680a90f7e167c27085170b36006c0448521090a17cc139815902da003c0c3859f0036166c05481850022159c290851709c21efc05789bb0a5208b41a9859f0036166c0c140af8ace02a40678251015e082a0c3c59f0036166c0d380a9030a13842ae87bf0ace0efc28b85a1064e1be40bc822d06a60e820b6c01b077e166c2d0859f01521efc0b686f9020a05e40be8229018d060e0c281a7074105b605480890b4214842b3854d02da0004117416d80021104498816d13da060c4f98a3513ed060e3218bcb13cd06063ec8192829b007c05a414581c207b209ed0ed02ed02262b383bf0112060c2d0859f0b36138405487bf003615740db813d032e0534234413d8b36167c0c180890036069c0c283bf0a2e14842d080a900b223a400082e7045e1262057c389030102262b380a900ee0f5c04480a90f7e157440085a1028a01840578c0301521efc2ae88011e7d02be36381a08113168403081830aba04f42cd80a913a6192c1eb897f015e0004044413d8b3e138405487bf027a061c4108526834325c4423418386ca02a40b5c56702bd053628180590b6606920a2c0a90ace028c0af40e781ce361a097c04d022300040e986a281cf37fc08880e7028a38ea08ec4e3215504460888c61038200ac02580d100ce13b4374812f023a38ea097c02b009603440e0806709da1ba42e8411d879232dc45b83c71c89044663081c10056012c068806709da1ba407880010ba2393471d84d907aa3912073c0e7003e390c27981111c82007c3f48e4281cf007c72180a9078e039c72288f3048a2a8a088c3d3196d00d66cd811d007200c47348cbd006a0f5473b4035823a366c01a8e7509a6381427981c3025e39c42c685110ef23d5c6cd8031197a00e473480351cea04bc7388001110e044208ece05006a39d42798d9b038604bc738807380021b7c2d240359c0a01cc632804b1b3607040978e71006a39a426f8218806b113401a4073806a04bc00f803d029a39a42728447001612ec7ef87bf007a119c18d406382560f8a01ace051b3600040de803511fe39a201ac0731a5200d400f8558806b38146cd81bd000204bc7388c6501ba012c1dc8e6d006a32f41ea8e770a6602ea01ac36f006a068404184ab0d7a1afc35084ed00c501ce6cd8d29006a04bc7388e051cd6014400081bd11fe39a403984d91cee05ac63280dd00ce1ad439a84ad023905ae7028d9b037a04bc738800b07aa0eec1ed8cbd08b239b2039cd9b025e39c473580011c0a06f447f8e6900a234a40aa8c6500e6078c15b8e5682ab000406e86a280d3136400080690ba1054e27985d10dd23c543738f0b09be06f400083a3123a054a097c12f079639da097c3b3078a39a40aa8e75079a366c70285d10dd63d5c00084df1cda3c8437686c30dce1cfc78581bd197a04bc1b58b9904d231941ed8bff181a39aa0aace051b3606f40a68e69078e0f241d88e77197a39b42c7849c829b38146cd8145837a03b20a0c23d035d04be65e812f1b3504ee000857082671b0c118412f895639b208ec3bb1cd9046e00f807682230ef473641038ffe01ca080c00115c903ae45b84870dd212a428740e39e7a403a06fc607079601d42f640cb8096070416c40c380ee001205cc4d90aa502d60f38074815f02a43df85b08147407c5bd408981122162048c2db091d001e054879b021e046c3598615000d023e03a80f0806f0b9401b401f80ea01bc036808f003e002c048840b01860ef405580a3020604ac3dc8024812301d4047806f0a3e007c005840b018601b40f18725087e02bc0488eff07ee1aa42ed848c812304ac4f7853707c5007e05c807501be023c3e7801f01c601b403780eb08de039c05a81b1012201d400f808f01721f3c071806d00de03ac23782f1015223dc13388d100022fe40fe88c281730314048c01f081601d40f1808f0a32007c06580e7037603446068091017206a40808b3b02d62042080c1bb020223fc74141018352188430c86250a3e14640dd80a911fe07d47048e8b02d6207408e85c50b8609247278e8917fe1bdc3a983e08173040405c88ff1c4d02e605c84a709be33047048e8301020ca2080cc991ada367c6c0824b1751024600f8c0d00ea078c06580e703760344048810100f6044464c8d6d1b42367c6c08033025d044609980b9082632ca080c0d100ea06ec0738111020204cc05c83711c5502e638c8cc1195a) (q (ReplayFast.packedGroup 6 0x41407d401d8022007440441638022058a0b6c1fb0f6505ae2398f6482c700740e741438002223c25040bf837601d446f40b5809e17dc3c94091817e34fc1e980b51a8e33e405f8d3f028635246458163187a002c10e83db048e06ec04888b71a1a1b9c78e873f04462e640b5416399f2050c6a4892b0dda1b0c0a18d490306351467c82350462002426c80d90d46074c67c40b582c6351428580b503b6050c6a4858d02d9058e0a18d490b1e142c05a81db19f2050c6a481851a8614cc0b184871915061605f83b11a7d05b667c80bf1a7e050c6a483b907a6350c24e8c8a816b33e405f8d3f016a050c6a481831a8a16341dc83d31a86322c2998901090e1dfc0dd873f0ffe05b45cc4183817e0f1469f4163817e0f2469f40bf9a1a050c6a484d7017e351c0e4858f19f217445f686e882773c7478581f6817f04ec61e80a1017d04ee09d8cf8816b058c05580b502c7058c69f800119f2060c6a3801f0ae230f20c1ccf90002058c86c8d3e82d734544848d4282c702a400089e902c635140a18d490b1e351c00f83c9187a322c1d88d4306d633e20b1c0a902863524000859313d1050e0b583cb1a8a060c05483d702c6050a0c1c3d719160f2c6a280db000205ac42c416d87ba35020b5c3d11a7e0a9c05fc0bf1a55058e00f80f0828f3da4006414587b6116205fc0bf19f1050e0808d46826b07ec0e341178af20164474410f8c861c7c3c48f7e820b0d9400640c38152030a074c0d70ba9037e054856710b102de000874712dd029e00982ba806f0dec01b4091803e045a010c0a9004101b6271814680b3140c02c4063993223fc660400d812202a400680010df602ac05a400d8166298c059809101520cbc4a2800d08e623940c58b7d0f6a1d94754843d14b5003604880a9016623940068a6116fa0cbc14a400d816602440548945065e07c400086fb11262df4006855b0e2a296a006c945065e02dc2e980ab0152297c34588e5128a062c2ad9037059a3aa41fd879b0eca029c078849f003e01b4006881300c502de0a88a5a81670244054855f0166037c4f28b7d016e29a206fc091015202cc00086fb0abe2df406f80e90ba63fdc38f87890e461b5c39086cd05e202a40ce865d07f6164c512895500be086a074c0df012202a45be855f0d1e02cc0ca80e904ce0414087819d0e3e164c3c490351431041604880a905e202ca074c001012202a437d80df16fa02cc0f8889305e202a43c1819d08e611dc1fd8a89014e289409580e9003e01b440983e2816b02a405a824681bf02440548816816b037c12040b391a2099c47b40918122057c1b9856714c60dcc09a8f73016a11cc4378a5d0336282c08280b3128a175c3fe87f903220d347a586f30ece199c33486410c7e1e54306850b0c0a13342d4877f07f610242588a5709e227c209bc5ad003616aa09ac0b506e6057c2b38a5d06e604dc437894512fa0fec2398a63044e050c06b834e816b298c04880b51ee6297411380b7128902d60af813706e61efc34e85eb0a4218cc2ee85db0ace0a2a048c37701223dcc05a888506820a5411340b584ca288413282f30bae3c0c50c409182be04dc1b987bf0d3a17ac05a8091044d02d64428373026e0d0405a897d07f606741788226816b05ac1b940b185ba21a2048c15f026e0dcc4cc819905e209943df8373026e288483a87230ed61a3c29085770aea15e450b83771f4a11cc40886328043037c09a80df06b2037c05a84b706c6007c0b1802100ea02442a0830310261b245ce80b102da244a010c01f0041037e0c18344804318e40da8603004102d605a818506ca058c2a080df047a0f2c72940df9272051406f40b5803e061c05a8256830f2e740c2c18507961504107801d09861b4c0b1808f030e0244181844306b20a5c1d04187830a058c221835902ed06160b1823b07a20174221817682c7139c09a81630307007c05ac3d1016905b6107801d052d058e2738345026905666158162816b017405a4093815203a40ac4007803e02d403a803f01d2024c1fd801f000e0c0c0958655052e1ee4095816d023e0d6421d8623074105b61fc8724800f03a402f8603000d03a60a6816d01d201d403780ab07f61c943f08093003e060c0c2812b0caa10ec3eb8297023e19b4311866b06aa0e820c2c0e90611060e05487bc82ff11b42358507072d05b603a80ab07f6007c0f382a70a8503a603a806d00be03a42a286e506062e740548007068e2df2074c0a901560fec049880d166e10bc2a1805d1381024e04980e8821f400c0b640e981521acc054810f0f3603a4092805f02fe1c8436682d482ff02a43cd8a8707f905b63af8a9482b300043ab411b9f5206aa082c1050d261a52082ca970d362982081ca5d0806297a067c0cf1bce13446e140cf89a6137c76c40af87ea1604126815f0b020fc42818fc10b0209341fa837280ef29c40f5405180ee014468440779a12074c0ea807680a3000405783c51a120f4420e80cf00a231046af8d110096037408840cf819e0f4c64940cf9a1235a406781c31a21033e1e28d5f019e35746b48d0909a613e2067c3bb1ad635a468481d51ad20f146af858d1a12134c45b8c37090d02be47f8d5480ef31040288d6880d306ec03a40519a1201d40288d5503c602fc69e405180a2357c00f800b02060f6c0dd81e31a12) (ReplayFast.packedGroup 6 0xb400180290a423cfc009801b0afe047a00dc02d0a4200a400d80351e7e000c28e85170152028c02384290812239c1cb40138a4200b479f8035005e000c014851d0a2e006c054800f0022004c01b80a3008e009201bc02d0a4200a401e81e506260c2201ac029008200b4001801b0a4202a43df8f3f00020b9c05287d9006a102401b88e702fd00de21c8028806b3cfc05487bf0936029c7a9402d805a000c00d852119de00bc01a86f5006e078c67780a910b21b6c13840378376128201ac01b005a00ce1228055048d00be2268028805b02a4014802d08ce3d4a016c0a90a4200bc052821500520104001851700361efc0dd81e5005a0f2424d830901de0c3a016c0a9033e01042c4807f005a0fbc08a402f805202a4001801b0376038c0548589089a01fc045900e805300cc1c385210052006c24d8517000600bc0748f3e805f145c0dd801b000614845ee8029006600bc1e9803709360e1c1dc8034806f126c054800b185e01f41dc8037086a25d41c9407d870e126c000858909b239343758f571e420ee4074807c806f3bdc7798eeb190a0f74104403581521efc37c8117014e031a017c03307a6000c682802900660dec000801b0b1225dc652802f01fa32946f98ddb0896175426a8df48067148401480010a3a145c001801b015216240dd803707b200d408680ad12ee37946528dc51a0a0e0401987330e560bf436287070e9a362c0ad8285082e0f6c2038a050f0502b600080a90f7e162447f8ce1090e14b426486090ad500d600082e7006a03b402ac35503f6003201bc5210052006c24d8bdd0002000c05487bf037600dc79f82e7014e02b4404800c806f16241e0800100fe033402a80a11aa20adc25040298a422f74000851d0a2e000c00d80a90f7e16242d18409078a062c264852d005200142338ad7006d01560668dc4806f06ec1d983cd00aa03ec066803705ce0c4c82e8155066636aa07dccfb1b8a367c173831302aa0a846c9405591fe01542438c8d056e330202acee11aa60b9c18981550556399a014c51d0a2e02a43df852117ba168c00183c50316132429683fb0002006c2c481bb03c60ecc1e6807f185e3cfc17380350a92080c07d80ff06162fec2fd802900aa23fc4334055837601fc000820500aa4174136833b146a125a086cdf311fe3b82082d01f001903f61dc8dc481f736a40c140ed848e180a074c43501521efc4ba860b075625d4236817d1ba9033647f8ddb1be626bc682407f8002227447f8ecf1dc208ac63d407d9dda045c02c800b1dd2063463f405b86aa11241ac4025803602a43df8f83004a102402083d8808f18bc17382451f16152c4f7876f0346069201ac8f3048a0b9a014c0ff034e0552001c43f006a148400d81bb0b12110c21684410052000c02d830b079a0ecc61780011c9a1b9c37686eb0e9e1b0c7ab804700fa01fc6718ed101ae12aa03fcf2105863b4a03ecd531e42353202dc0ed000700a41d980010052006c21f8441061610b42218035037616241e68c2f00aa0e0c39487330e5a3c2c3a786c50e0e3d5c0018ca91bbe2ec46294003985e0004868905d0aae312c6ec8de119fe32846b984a90a6214bc329837f01ae026403f807d00064104142818f03ad01560008c491b9237040748c9c808f30fc63c805518f900a600685170052016c290813717ba11042168443087e00d428e80a90f7e2dec12c80cd0f0e067c02340298a42000400d843f08820c2c2168443006a14740dd858901f60034124802906fa23fc3998707050603f46f485910d02041207ec00101ba036c6298c310d020f04625402983760c2c00682490b1200a407e8edd1d9a063463e4029989233ec6df8dc301ba00a402682830e0a019a07ec1bb001a2f7400080fd021a0b0c1ff410d861606ec0c682c3187d03f60dd80a90f7e16247658ec718ea08bc4ce870d003a14b40c0848481f7407400640478df203ec1e083a9008e13241f1810d0565015607e85b51ae2107a01ac01b006a126c29080a9027a21ac02a80570f5904f600d8521006a02a479e849b090a055c0af842d07b219c400d813d048a00d424d84410a3a145c7c5854b056614e405182fa82bf10bc4da87d082af006c79485ab001615d40b74035827a16742d1844103c6148400d80a908ce0f3424289c102aa110c46d803482ab11240c2413d83c611042908bdd0152055400080a9090a27040af813d04a1055681980d502bd04f64e7813d006904be79a838b1e8900b61de812f005a23fc63d8ee11d92317426c804d0a6605540ab8ece805b313c6e28df31ba200b482e804d0a6613146ed80dd02af0edc12f412f99de04bc6528c4f1b8a37cc6e880d70f1d04be47f8c7b1dc2055c0978ec8834f0b3c0f240d38922034a0d2c30903c9068e02a90328307138c0c184c881db06ec07641a180560704726419b80023c6a073c24901650206040808301cd0636026815480c7018c0c680d70336367c6d0878f1b55066e47f8e8d1d0604be26c812e831b31a447f8c4482c306340b0419780ba091a09bcbdd026d023e055808e832703840f240358696064c02882ab0069064e15687ca820b0f046eb408d820a0232070c10501c1027e082809e83230414365418b820a14aa0c3c1050441061608281f8830704140d34175820a05d208ac105022903fe08280fe81f7))) (q (q (ReplayFast.packedGroup 6 0x159c1e5804d006700cc0388c0a80670084019405380a6000c01486190c42061c0f9807300fe0f2c80c8003001a407c53f830080ff014c0f24073800600a400f896880a7000c029406782da25fa031c6271f4e000c4e940618b1e0c6202ec1d900560e1406586e30dce0bb4454405b849e1a141284007890a001a02cc5350c0a04ec3bf40538c4e00a2026c05504ae28ac01f402d866e00b2022c34d12f1003e00781ac808300ac0cd403d91ce004408d403397f2003200ac0b110dd00460088014804f00d451e401580c201040194011808a00f4020801101e2019c039827880230054013801100c20104123805b0ed1009e03382f700c2010400a8245048e00440138443025d0056033801505ee004403089c1004d0056033801100c200f400a805309c216841c78a1b009a05f405a4053807a22241fd806702b1011602282a700c1004603f805300c60184022804100220164001805d001a0a3c80f841102dd016602c806280a7018c01e80e100a60c2203fc06700c501f614f8e6280c70c140318073807a0114002406384f2003406080630042093a031c3051f12030401e80450082003c093857300c5019e01e81e480c30154030800318160154030800305de1e7a030c05500b300f40f440538c4e07a201cc2ef001900c602980390062337a029c27f1b85013602c8a1a808717c420640279e7e1214013403f8002153a016c14f205100a65858fa680471364075400b812629fa004c883153609f45304007800e0f14013800900a9001e0138055000e00260dd8022800f001c014800b1d3a16a406d803e800f00b40048c6d0086001c1de80530fa1010e0168a7f1d3900fe1ea8cc8805b0344014c00b1d4a3a740218027801231b40a680270796009c2b380291d160f5400340298016077c6d3821511fd009e10a840f078a3a9c10a800918da3a7400585a91d4a077c00383bd1d2e14cc7e78026800f332401483d11d4e3a740048c6d0016001c7528001007e1e14443802c807f0f6c37e8b99005b0ee474b40299d3a002c7528597013a3322013c5591d25002e0048c6d003e1efc0148e8b043a002c01f80030772009c05780610afa2044246402980020dec2074009809a00241e48e9d077a0f5474b8ea70a6602ec6d3402780fe0182004c0091b4e009c26f83d11d15009e02f8009021200046d38cc9004e066c37686c31b4e12ac1df8e96801300046d38cc9005a3a9402f8ea7009a00a40dd83c500123a72026c05f0285010e000807d020100b670684f3000200b475384cd111a1df437781a11b4d00b66d3805f0096134c0888153005a0422014cf3118da010c3438e93009a369c01581bf01ba063403384a509b21ad475387350051010e0398cc907923a740548043037e116a039c0891d4e31b404080731d2d02061d88e9d015231b406c81bf108d01ce1b58da680c71a9c031406580ca22da02cc12d02520ba2023c5270006148a021c3bd00860f24272841b008e093437c80591ef61efc039407f87e21be402c80738256031a030c4e51f323ed4291404788360fc201ac6310025005e00b800300ea004c17b8143002e00d42d180130006011c17b8e9d00ea3dec80e8e9300c20ef474b406198da037400180a907ba06fc4244047802e000c03a8061042a00d42d18089002602a4363809b18da33247538e9d037e00246d34017800600d42d1866f002615ec05480471ef601cc1c3807500c201fc00b870880ff01d43df8a15044a0bdc0a54073806a000c00980471ef619bc2bd80a90f7e021c0218a2e808f000c0614035800601d404484e9078a0012009c04700e6000c182804700060154039804701521efc2bd81750c3e115c34e803503fa004a01ac047011200d45ba4073808e146c28a80030af602a4128819112960cf40ff835e808f15ec514869d008d00de0398d33006e0f146964073806e34b428680371a5a0fec039807f187600dc696821d001633dc0dd83db08b2154203fccf7010234e402f80371a5a074c04184dd09b2014469d83bb1a6211641ee8d2f0a0601fc0f280890d0d020e0e98001006e34b427c8d310776002469d4081806e34b41fd850b010500de01b8d3b010230ec67b80690ee100de0008099187600dc04f408186f6020467b40a38a0601fa04cc075037602640858d2c813f23fc67b4099878e0f541dd8d33191234c4039800b028a33da039c083187601a469c8d330b2e01cc04c85a9013e0ef404e8c88813f34ec2668d330b2e000469888870f023c545508d0a813b036c44040999a7234cc2cb800107aa322406d80df110101ce69c80d100e634ec1ea80211912344c4028cf680e702a46998101015632242cb8cf7013a01cc2548486810734e4699859700be037404185a90202289444040839a7234cc06e81e10b2e00041ea83bb191234c404184150d7e1c04045c28301ce0a12040c0010ae234b203fc11d00062a0203ec0a910b1015605b80a902c9011e1e58f9c806f074c0ee8cf68013036426c83430d461bb40048132805f00bc16d81e705b600bc05487bf00ea0bdc34e803720ce05cc2d38f8905a617143f584eb000900de16d82f7005e3e241e585f10c7602a43df817b0b8a071201ac3cd048900be0018c2a805b0f547454029871a0f741dd8e96804b000406b864680370344040809880273f7404f821e8007) (ReplayFast.packedGroup 6 0xd413c8c0b004602cc00081fb074a005444290750e461b5c038804510f9000601080351102008c13c81bb01660924000886d066200a47c283a510f221a400a856f0512400c01687210e461c74385874b0e2209d4378801302460b24165871b02d2007a01ac195002500a601081ef005200d4009402d804200b201ac86910da0654016c025110900a60598c0b03fe0084436833111021a6401182790f7e0c0c2f88a1b20120b4c009807702420794178851f00da017c0b580f8804b0a2416e8331062241d2011c02100120bcc442834114da01c47d6810f10f9008613e8a9100e2054413e8a9d13ba004a00fc08507cd007600e8021003e048c2448a328043292413e8a50803b21a4437802d10d9006e064800790d607a2001c007001a000c01f8081074d001e2b3800d0af600740018a3d0b52419c2d383fb000e402406a821f05b6019c128801903de07ec0148073062a00c44fa855a800f00342bd8003147a419c51f85a907f6236c0068309000e008400d825a80433ef40fd817902fa06bc3d5401b8612236c136897f00360674519816714c1007e08c833701a5006e4718a530bd228c2009c8e511ee09f4416400f815600ac078802b0042003c1e8801f00560084007801301a2085400d8ced1bd23bec26985130049006e00f802b0042003c00980d1042a0ee400d8ceb1bce214c777401b8056008400783b9004603dc00f80d1042a133400d8ca31bae16542ea401b8056008400783b9004603dc0098215046e1bac7ab801b124a339a00dc215005600840098023001e03dc11b86eb1eae1c0c37686c30772034400d8065035201ec03a87e10e4a0cb430287d7049214b429c84350225008601a8069006a00ac03a806f0156007c1bd82150042053401985b907da0834006402180560dec06780d111fe328c6f38dcf012e13c46c481cd0042165201ac0ab005603c2018c35512fe0242015c00d079600e417580ab0071001e79f8006805323ec45088e500d623d2012c3b91de1008e226800e8027003c0dd890f043a02f2007c031004a052463b800d0492008c2818061035e09640fd800f0052132c25b84e31dba370c0e980410dce3c2c009815d0bde04141cb8e19009206cc16281890969004e0188025029231dc006800f1b86074c76b801310e100a62928013008d003e0068061006206bc0fe82590046028c00783911b863b7423c8035003300440d5400f8062003403081af03f607f401280230a062dec1cb804f12ba0064007829b1d0e01f46e14025801a092401880230a0601840dd800304de31dc01d8e87006600a46e18efd1c32407c020804b0dce3c2c3a781b3058a015c22a8397035e00640fd80250c62118c5858ed505362dfc7314025804600ec743800d0062140c030901f0fca09540d78e1904de31dc0258249037600cc0148efd1b860104000802b05c612a43758f571dba3b6c76b883b00b200940294059827210e46a74057801a008c018901f0cb1014e66f823904663ab201dc2db0062008c006826f03c900d61618d4e804701847e0803100c200ec0118c0f00663a1c0d7823b0069008e02b803b0046018401881af03f60d540cb402380c200ec0188ed900ae337c0d7825900a606ec1248e871382370c10883671d5a08ec76d883d0045015e01880830aca018402b82391d5a370c01d81fb1db200c40a08c0f00a606ec76d84cd000231dc01580410dd23c5428881bb0952236405c4057806206bc01d4053806205244d381e118ed00ee01d8ead1b86014c15e8d4e80a700ec75680111b860a940778e628077370c01d806100a60f6412290950892398c1558479089e353a029c03b1db6018411c8e3d1db2016470c403b80663a1c01d80310106370c0f680572066018a01dced9006200040a48c771c3202fc4d38c0f00663a1c6e180cf00b900d675682b11b8500c600680350062370c1248ec7010601840438e8700a600ec23384c704720ac475640539d0e06ec6e18c7703da00ac03f86ed0d7204fc76b8e870882014c76e408783763b1c0198edb09b2022463b8087008102260198ec701423b646078d171c31014e15c8dc2806b370c03a8c77005600d474381d100623b1c0298edb09b2010437686b9027e3b5c22082b91db9014e7438061047e03cc756403580ea31dc0198edb1d8e370c26c80410dd23c547fe8ed901060c3401a82788063370c66f803100a606ec0e9807518ed014e0198edb04923b1c04388b6806300c46e18e8703a2337c041805318ee035c423405380ea00c66e18e8700623b1c0f381d1049200040298e4d010f1b9c7858bff1c31014e26c84dd00a5020e0438083003e079c044808301ca00c40008dc3010e06ec00f8ed9046e1bac38180d10066303c0454089828e02ac0304087811e0182041ca2500c101fe02082b909b2014e76e80531db5018e15b8d4e80c301540dd8257000238640308dc300fe092480f825502e205f40648063006600a40f18efd18ee012c01582e309fa3e0c76340639b863a1c15b8d4f0022018c03e407f80aa018403f8003142501fe00f807f0325018602a80611db6020601981e680c3153476c85a900c101ce24b8a9680e3255441c827d1289018e08381ab011a131a014c62700c600a2026ca5f080221ba016c14f05e2063c19f812305120b2c1b486610cc61b3c01640338066)) (q (ReplayFast.packedGroup 4 0xac054800b144900060008003001a00141868033004d00160008003000a02fc42389950332015400687b303de07ec19a8993000e01e40be802f06b61c743888e1d050e0b44012898c800b00340008017000601543d9844100ea001409383c5088e30ac423814b047205da003c001000626ac53182771109000600a8001000e28cc008800910de09e40098a5d020617a200ac033002a004400486910002001c519886f1816003453183cf02ce29240fd824500e2197c04a816114b500466058279001a004400c8033003a07ec127801b0489007600080070032004c16d801d1289006613c81e700230034605828f0f7e09e440e851f0002407c0038a330032004409a8a49204e0a2400f80c50002295c02684111ca1007e00080071466005452b856f05b6298c34586450e1e195452c4019801a302c14787bf04f22074000801905b6004c2ad80150002298c345800d203e295c026865514b203d452e4019800e0004062855b006d001e6058279001a00043df901f02c60a3c52b804d000e0c0c3b48043002201dc40e85c508220982003c00110de01c40038a49002625fc2ad81b501a6049452c8131007a00c2003cc0b001a09e40b1800103f6093c128805b200e03247a3828d0066006414c83cf0ab6001c7e48050802b297c000c0130042) (ReplayFast.packedGroup 0 0x20034177901f001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26428 : (runProg 6 (evenMask 217) (s26428,get4 s26428 0) p26428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h76 h82 h83 h88 h90 h96 h100 h102 h106 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u102 Z2379 102) 106) 110)
  have u112 := (R u110 (R u106 (R u102 Z2385 102) 106) 110)
  have u126 := (R u110 (R u106 (R u102 Z2391 102) 106) 110)
  have u78 := (R u110 (R u106 (R u102 Z2392 102) 106) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4534 u96 96) u109 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1057,(R Z5416 u126 126),Z1057,Z1057⟩,⟨Z2040,Z6568,Z2040,Z2040⟩,⟨Z3082,(R Z7320 u83 83),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4865 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1204 24),(R (R Z5765 u36 36) u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6864,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3260 127),Z7642,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5032 u76 76) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1414,(R Z6104 u82 82),Z1414,Z1414⟩,⟨(R u113 Z2622 113),(R Z7046 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3546⟩,⟨⟨(R u79 Z753 79),(R (R Z5212 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6292 u83 83),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),(R Z7190 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4710 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,(R (R (R Z5472 u36 36) u100 100) u126 126),Z1083,Z1083⟩,⟨(R Z2108 u42 42),Z6680,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3108,Z7411,Z3108,Z3108⟩⟩,⟨⟨Z276,(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),Z276,Z276⟩,⟨(R u26 Z1291 26),Z5826,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2478 u46 46),(R Z6909 u82 82),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3317,Z7671,Z3317,Z3317⟩⟩,⟨⟨Z512,(R Z5057 u78 78),Z512,Z512⟩,⟨Z1483,Z6148,Z1483,Z1483⟩,⟨Z2691,Z7100,Z2691,Z2691⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5269 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,Z6416,Z1886,Z1886⟩,⟨Z2897,(R Z7229 u82 82),Z2897,Z2897⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5613 u36 36) u100 100) u112 112),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6747,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u63 Z3126 63),Z7461,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4941 u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1307 26),Z5960,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u113 Z2533 113),Z6972,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3375,Z7726,Z3375,Z3375⟩⟩,⟨⟨Z586,(R (R (R Z5117 u36 36) u78 78) u100 100),Z586,Z586⟩,⟨(R u26 Z1513 26),(R Z6190 u82 82),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2733 113),Z7119,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3663⟩,⟨⟨Z973,Z5324,Z973,Z973⟩,⟨(R u110 (R u102 Z1959 102) 110),Z6460,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R u113 Z2943 113),(R Z7249 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4018⟩⟩,⟨⟨⟨Z158,(R Z4802 u96 96),Z158,Z158⟩,⟨(R u24 Z1188 24),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2214,Z6785,Z2214,Z2214⟩,⟨(R u63 Z3232 63),Z7587,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z383,(R Z4989 u76 76),Z383,Z383⟩,⟨(R u26 Z1397 26),(R Z6036 u82 82),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u113 Z2568 113),Z6996,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3464,Z7761,Z3464,Z3464⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5187 u78 78) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2789 102),Z7158,(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3756⟩,⟨⟨(R u24 Z989 24),(R (R Z5372 u96 96) u126 126),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1983,Z6526,Z1983,Z1983⟩,⟨Z3018,(R Z7271 u82 82),Z3018,Z3018⟩,(R Z4270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4550 u96 96) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1069,Z5451,Z1069,Z1069⟩,⟨(R u102 Z2059 102),Z6600,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3088,(R Z7333 u83 83),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z226 65),Z4881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1236 26),(R (R Z5776 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2314,Z6889,Z2314,Z2314⟩,⟨(R u63 Z3265 63),Z7646,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5044 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6112,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2645 u83 83),(R Z7052 u82 82),(R Z2645 u83 83),(R Z2645 u83 83)⟩,Z3572⟩,⟨⟨Z758,(R Z5221 u126 126),Z758,Z758⟩,⟨Z1765,Z6310,Z1765,Z1765⟩,⟨Z2859,(R Z7195 u82 82),Z2859,Z2859⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4734 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1089 24),(R Z5504 u112 112),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2125,Z6704,Z2125,Z2125⟩,⟨Z3113,Z7429,Z3113,Z3113⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1295 26),(R (R Z5859 u112 112) u126 126),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u49 Z2514 49),(R Z6915 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,Z7681,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5069 u78 78) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,Z6160,Z1496,Z1496⟩,⟨(R Z2698 u100 100),Z7106,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5275 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1900 102),Z6430,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2908 u88 88),(R Z7235 u82 82),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3878⟩⟩,⟨⟨⟨Z88,Z4776,Z88,Z88⟩,⟨Z1129,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1129,Z1129⟩,⟨(R u106 Z2178 106),(R Z6754 u82 82),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3140 63),Z7481,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4949 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1362,Z5984,Z1362,Z1362⟩,⟨(R u113 Z2540 113),Z6977,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z7736,Z3420,Z3420⟩⟩,⟨⟨Z590,(R (R Z5145 u78 78) u96 96),Z590,Z590⟩,⟨(R u26 Z1517 26),(R Z6196 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2744 113),Z7126,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3684⟩,⟨⟨(R u24 Z977 24),(R (R Z5342 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u102 Z1963 102),Z6474,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2953 113),(R Z7255 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4828 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1192 24),(R (R Z5739 u96 96) u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2236,Z6819,Z2236,Z2236⟩,⟨(R u63 Z3238 63),Z7596,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z394,(R (R (R Z5008 u76 76) u96 96) u112 112),Z394,Z394⟩,⟨Z1401,Z6052,Z1401,Z1401⟩,⟨(R u113 Z2573 113),Z7017,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,Z7771,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z732 15),Z5193,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R Z6248 u83 83),Z1629,Z1629⟩,⟨(R u102 Z2798 102),Z7171,(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3761⟩,⟨⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R Z5379 u36 36) u100 100),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨Z2004,Z6534,Z2004,Z2004⟩,⟨(R u63 Z3037 63),(R Z7276 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4300 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1074,(R Z5461 u96 96),Z1074,Z1074⟩,⟨(R (R Z2081 u100 100) u112 112),Z6628,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3094,(R Z7342 u83 83),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z239 65),(R Z4895 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,(R (R (R Z5780 u36 36) u100 100) u109 109),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6896,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7653,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5049 u76 76) u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1469,Z6124,Z1469,Z1469⟩,⟨(R Z2670 u36 36),(R Z7067 u83 83),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3589⟩,⟨⟨(R u15 Z762 15),Z5245,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z6340,Z1809,Z1809⟩,⟨(R u24 Z2874 24),(R Z7216 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4747 u76 76) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,(R (R Z5588 u36 36) u100 100),Z1093,Z1093⟩,⟨(R u106 Z2165 106),(R Z6714 u82 82),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3117,Z7436,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1299 26),(R Z5869 u112 112),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u49 Z2524 49),(R Z6930 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7696,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5078 u36 36) u78 78) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1501 26),(R (R Z6170 u82 82) u83 83),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2705 49),Z7110,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3639⟩,⟨⟨Z922,(R Z5308 u112 112),Z922,Z922⟩,⟨(R u102 Z1951 102),Z6442,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2912,(R Z7239 u82 82),Z2912,Z2912⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4784,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1177 u83 83) u88 88),(R (R Z5669 u36 36) u100 100),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u106 Z2182 106),(R Z6761 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3182,Z7571,Z3182,Z3182⟩⟩,⟨⟨Z353,(R (R (R Z4956 u36 36) u76 76) u100 100),Z353,Z353⟩,⟨(R Z1388 u83 83),Z5996,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u49 Z2544 49),Z6982,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,Z7746,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5151 u36 36) u78 78) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z6212 u82 82),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2768,Z7132,Z2768,Z2768⟩,Z3703⟩,⟨⟨(R u24 Z981 24),(R Z5352 u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6492,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2961,(R Z7260 u82 82),Z2961,Z2961⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4855 u96 96) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u24 Z1196 24),(R (R Z5748 u96 96) u112 112),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,⟨(R u127 Z3250 127),Z7617,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5013 u36 36) u76 76) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u26 Z1406 26),Z6064,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u49 Z2597 49),Z7034,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z7801,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z744 79),Z5200,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6260 u83 83),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R (R Z7178 u82 82) u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩,⟨⟨Z1027,Z5406,Z1027,Z1027⟩,⟨Z2024,Z6544,Z2024,Z2024⟩,⟨(R u127 Z3051 127),(R Z7284 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4584 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1078 24),(R (R (R Z5468 u36 36) u100 100) u109 109),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2102,Z6652,Z2102,Z2102⟩,⟨Z3099,(R Z7355 u83 83),Z3099,Z3099⟩⟩,⟨⟨(R Z270 u38 38),(R Z4903 u126 126),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1286 u90 90),(R (R (R (R Z5785 u36 36) u100 100) u112 112) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6905 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),Z7666,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5053 u76 76) u112 112) u126 126),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1479,Z6132,Z1479,Z1479⟩,⟨Z2682,Z7081,Z2682,Z2682⟩,Z3596⟩,⟨⟨(R u15 Z766 15),(R (R Z5264 u96 96) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z6406,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2880,(R Z7225 u82 82),Z2880,Z2880⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4758 u36 36) u78 78) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1110,(R Z5605 u96 96),Z1110,Z1110⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z6731 u82 82),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3121,Z7443,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4933 u76 76) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1303 26),(R Z5886 u82 82),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u113 Z2528 113),Z6941,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z7715,Z3357,Z3357⟩⟩,⟨⟨Z580,(R (R Z5098 u78 78) u112 112),Z580,Z580⟩,⟨(R u26 Z1507 26),(R Z6184 u82 82),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2719 49),Z7115,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3647⟩,⟨⟨Z941,Z5315,Z941,Z941⟩,⟨(R u110 (R u102 Z1955 102) 110),Z6450,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u49 Z2926 49),(R Z7245 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4789 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1184 24),(R (R (R Z5711 u36 36) u96 96) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2192,(R Z6772 u83 83),Z2192,Z2192⟩,⟨(R Z3200 u46 46),Z7578,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z366,(R (R Z4965 u76 76) u126 126),Z366,Z366⟩,⟨(R Z1393 u83 83),Z6024,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u49 Z2548 49),Z6987,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,Z7751,Z3458,Z3458⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R Z6224 u82 82),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R Z2778 u38 38),Z7144,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3729⟩,⟨⟨Z985,(R (R Z5368 u96 96) u109 109),Z985,Z985⟩,⟨(R u102 Z1973 102),Z6508,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2986 u42 42),(R Z7266 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4860 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1200 24),(R (R Z5752 u96 96) u126 126),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2252,Z6842,Z2252,Z2252⟩,⟨(R u127 Z3254 127),Z7633,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,(R (R (R Z5019 u36 36) u76 76) u100 100),Z406,Z406⟩,⟨(R u26 Z1410 26),Z6092,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2608 49),(R Z7042 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3506,Z7826,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),(R Z5207 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6276 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),(R (R Z7183 u82 82) u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3795⟩,⟨⟨Z1048,(R Z5412 u112 112),Z1048,Z1048⟩,⟨Z2029,Z6560,Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R Z7291 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R (R Z4513 u36 36) u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4538 u96 96) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1058,(R Z5417 u126 126),Z1058,Z1058⟩,⟨Z2050,Z6580,Z2050,Z2050⟩,⟨Z3083,(R Z7321 u83 83),Z3083,Z3083⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4866 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1205 24),(R (R Z5766 u36 36) u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2271 106),Z6866,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u127 Z3261 127),Z7643,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5034 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1429,(R Z6106 u83 83),Z1429,Z1429⟩,⟨(R u113 Z2623 113),(R Z7047 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3547⟩,⟨⟨(R u79 Z754 79),Z5214,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6298,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2850 127),(R Z7191 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,Z5486,Z1086,Z1086⟩,⟨(R u106 Z2112 106),Z6684,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3110,Z7412,Z3110,Z3110⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4915 u76 76) u78 78),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u26 Z1292 26),(R Z5833 u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2479,(R Z6910 u82 82),Z2479,Z2479⟩,⟨Z3318,Z7672,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z518 15),(R Z5058 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,Z6150,Z1491,Z1491⟩,⟨(R Z2694 u100 100),Z7102,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5271 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z6422,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2902,(R Z7230 u82 82),Z2902,Z2902⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5614 u36 36) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R (R Z6748 u82 82) u83 83),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u63 Z3127 63),Z7465,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1308 26),(R Z5964 u82 82),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u113 Z2534 113),Z6973,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,Z7730,Z3378,Z3378⟩⟩,⟨⟨Z587,(R (R Z5137 u78 78) u126 126),Z587,Z587⟩,⟨Z1514,(R Z6191 u82 82),Z1514,Z1514⟩,⟨(R u113 Z2738 113),Z7120,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3668⟩,⟨⟨Z974,Z5325,Z974,Z974⟩,⟨(R u102 Z1960 102),Z6464,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2946 113),(R Z7250 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨Z162,(R (R Z4803 u36 36) u100 100),Z162,Z162⟩,⟨(R u24 Z1189 24),(R (R (R (R Z5716 u36 36) u96 96) u100 100) u126 126),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2217,Z6806,Z2217,Z2217⟩,⟨(R u63 Z3233 63),Z7590,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z386,(R (R (R Z4992 u36 36) u76 76) u100 100),Z386,Z386⟩,⟨(R u26 Z1398 26),(R Z6040 u83 83),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2569 113),Z6999,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,Z7762,Z3465,Z3465⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z5188 u78 78) u112 112),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6236 u83 83),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u102 Z2791 102),Z7162,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3758⟩,⟨⟨Z1016,(R (R Z5374 u36 36) u100 100),Z1016,Z1016⟩,⟨Z1993,Z6528,Z1993,Z1993⟩,⟨(R u63 Z3019 63),(R Z7272 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4274 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4558 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1070,(R (R (R Z5454 u36 36) u96 96) u100 100),Z1070,Z1070⟩,⟨(R u102 Z2060 102),Z6608,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z3091,(R Z7336 u83 83),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z227 65),(R Z4890 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1248,(R (R Z5777 u36 36) u100 100),Z1248,Z1248⟩,⟨(R Z2318 u46 46),Z6890,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3266 63),Z7647,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5046 u76 76) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z6118,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2647,(R Z7056 u83 83),Z2647,Z2647⟩,Z3575⟩,⟨⟨(R u15 Z759 15),(R Z5236 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),Z6312,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2865,(R Z7197 u82 82),Z2865,Z2865⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4740 u76 76) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1090 24),(R (R Z5505 u112 112) u126 126),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R Z2135 u109 109),Z6708,(R Z2135 u109 109),(R Z2135 u109 109)⟩,⟨Z3114,Z7433,Z3114,Z3114⟩⟩,⟨⟨(R u102 Z289 102),(R Z4921 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u26 Z1296 26),Z5860,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u49 Z2518 49),(R Z6916 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,Z7687,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z551 79),(R Z5070 u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,Z6164,Z1497,Z1497⟩,⟨(R Z2699 u100 100),Z7107,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5276 u36 36) u100 100) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1901 102),Z6432,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2909 u88 88),(R Z7236 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4780 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1130 24),(R Z5660 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6756 u82 82),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u127 Z3163 127),Z7488,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4950 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z5988,Z1364,Z1364⟩,⟨Z2541,Z6979,Z2541,Z2541⟩,⟨Z3432,Z7739,Z3432,Z3432⟩⟩,⟨⟨Z591,(R (R Z5146 u78 78) u96 96),Z591,Z591⟩,⟨(R u26 Z1518 26),(R Z6200 u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2745 113),Z7127,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩,⟨⟨Z978,(R Z5348 u112 112),Z978,Z978⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6476,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u113 Z2955 113),(R Z7256 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4835,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1193 24),(R Z5741 u96 96),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2237,Z6822,Z2237,Z2237⟩,⟨(R u63 Z3247 63),Z7604,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z397,(R (R Z5009 u76 76) u96 96),Z397,Z397⟩,⟨Z1402,Z6056,Z1402,Z1402⟩,⟨(R u113 Z2575 113),Z7019,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,Z7789,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z741 15),Z5195,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6250 u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2801 u126 126),Z7172,(R Z2801 u126 126),(R Z2801 u126 126)⟩,Z3762⟩,⟨⟨(R (R Z1021 u83 83) u88 88),(R (R Z5380 u36 36) u100 100),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨Z2009,Z6536,Z2009,Z2009⟩,⟨(R u127 Z3045 127),(R Z7277 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1075,(R Z5462 u96 96),Z1075,Z1075⟩,⟨Z2083,Z6632,Z2083,Z2083⟩,⟨Z3095,(R Z7346 u83 83),Z3095,Z3095⟩⟩,⟨⟨Z244,(R Z4899 u112 112),Z244,Z244⟩,⟨(R Z1282 u90 90),(R (R (R Z5781 u36 36) u100 100) u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6900,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z7655,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z455,(R (R (R Z5050 u76 76) u109 109) u126 126),Z455,Z455⟩,⟨Z1470,Z6126,Z1470,Z1470⟩,⟨(R Z2671 u36 36),Z7070,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3591⟩,⟨⟨(R u15 Z763 15),(R (R Z5248 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),Z6344,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u24 Z2875 24),(R Z7217 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4749 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1094,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1094,Z1094⟩,⟨(R u106 Z2166 106),Z6719,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3118,Z7437,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z308 15),(R Z4929 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1300 26),(R (R Z5870 u112 112) u126 126),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2525 113),Z6934,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,Z7703,Z3328,Z3328⟩⟩,⟨⟨(R Z562 u76 76),(R Z5085 u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,(R (R Z6172 u82 82) u83 83),Z1503,Z1503⟩,⟨(R u49 Z2706 49),Z7111,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩,⟨⟨Z938,(R (R Z5309 u112 112) u126 126),Z938,Z938⟩,⟨(R u110 (R u102 Z1952 102) 110),Z6444,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u49 Z2914 49),(R Z7240 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4786,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1179 u88 88),(R (R Z5670 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2186 106),(R Z6762 u82 82),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3188,Z7573,Z3188,Z3188⟩⟩,⟨⟨(R u24 Z356 24),(R Z4958 u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1389 u83 83),Z6008,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u49 Z2545 49),Z6983,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,Z7747,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5153 u36 36) u78 78) u100 100) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z6214 u82 82),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2775,Z7135,Z2775,Z2775⟩,Z3704⟩,⟨⟨(R u24 Z982 24),Z5360,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z6494,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z2965,(R Z7262 u82 82),Z2965,Z2965⟩,(R (R Z4117 u76 76) u126 126)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4856 u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u24 Z1197 24),(R (R (R Z5749 u96 96) u112 112) u126 126),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2242,Z6837,Z2242,Z2242⟩,⟨(R u127 Z3251 127),Z7626,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z5015 u36 36) u76 76) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u26 Z1407 26),Z6068,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u49 Z2598 49),Z7036,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z7810,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z745 79),(R Z5204 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6264 u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),(R (R Z7180 u82 82) u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨Z1039,(R (R Z5408 u109 109) u112 112),Z1039,Z1039⟩,⟨Z2025,Z6548,Z2025,Z2025⟩,⟨(R u127 Z3056 127),(R Z7285 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4588 u36 36) u100 100) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1079 24),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2104 u42 42),Z6664,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3101,(R Z7378 u83 83),Z3101,Z3101⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4905 u76 76) u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1287,(R (R Z5786 u36 36) u100 100),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6906 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),Z7667,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u26 Z476 26),(R Z5054 u76 76),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1480,Z6136,Z1480,Z1480⟩,⟨Z2684,Z7095,Z2684,Z2684⟩,Z3613⟩,⟨⟨(R u15 Z767 15),(R Z5265 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z6408,Z1817,Z1817⟩,⟨Z2886,(R Z7226 u82 82),Z2886,Z2886⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4764 u78 78) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R Z5606 u96 96),Z1111,Z1111⟩,⟨(R u106 Z2170 106),Z6736,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3122,Z7445,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z320 15),(R Z4934 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1304 26),(R Z5890 u83 83),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u113 Z2529 113),Z6944,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z7716,Z3359,Z3359⟩⟩,⟨⟨Z581,(R Z5099 u78 78),Z581,Z581⟩,⟨Z1510,(R Z6186 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2727 113),Z7116,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3649⟩,⟨⟨Z970,(R Z5316 u96 96),Z970,Z970⟩,⟨(R u102 Z1956 102),Z6452,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2929 49),(R Z7246 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4796,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1185 24),(R (R (R (R Z5712 u36 36) u96 96) u100 100) u109 109),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2193,(R Z6774 u83 83),Z2193,Z2193⟩,⟨(R Z3201 u46 46),Z7581,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4980 u76 76) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1394,Z6028,Z1394,Z1394⟩,⟨(R u49 Z2549 49),Z6989,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,Z7752,Z3460,Z3460⟩⟩,⟨⟨Z688,(R Z5166 u78 78),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6226 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2779 u38 38),Z7147,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3733⟩,⟨⟨Z986,(R (R Z5369 u96 96) u112 112),Z986,Z986⟩,⟨Z1977,Z6512,Z1977,Z1977⟩,⟨(R u106 Z2994 106),(R Z7267 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4190⟩⟩,⟨⟨⟨Z194,(R (R Z4862 u36 36) u100 100),Z194,Z194⟩,⟨(R u24 Z1201 24),(R (R Z5762 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2261,Z6843,Z2261,Z2261⟩,⟨(R u127 Z3257 127),Z7636,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1411,Z6098,Z1411,Z1411⟩,⟨(R u49 Z2609 49),(R Z7043 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3517,Z7830,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z750 79),Z5209,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z6284 u83 83),Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R (R Z7185 u82 82) u83 83),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3799⟩,⟨⟨Z1051,(R Z5413 u112 112),Z1051,Z1051⟩,⟨Z2030,Z6562,Z2030,Z2030⟩,⟨(R u127 Z3063 127),(R Z7292 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4514 u36 36) u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4540 u96 96) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1059,(R Z5432 u96 96),Z1059,Z1059⟩,⟨(R (R Z2053 u36 36) u38 38),Z6592,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3085,(R Z7331 u83 83),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4867 u36 36) u100 100) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1208 24),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z6876,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u127 Z3263 127),Z7644,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5035 u76 76) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6108 u83 83),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2632 113),(R Z7048 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3550⟩,⟨⟨(R u79 Z755 79),(R Z5218 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6300,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2852 127),(R Z7192 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4726 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1087 24),(R (R Z5499 u109 109) u112 112),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u106 Z2113 106),Z6686,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3111,Z7423,Z3111,Z3111⟩⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4917 u76 76) u78 78) u112 112),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u26 Z1293 26),Z5835,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u49 Z2509 49),(R Z6912 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z7679,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5062 u78 78) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,Z6152,Z1494,Z1494⟩,⟨(R Z2696 u100 100),Z7104,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5273 u36 36) u100 100) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),Z6424,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2906,(R Z7231 u82 82),Z2906,Z2906⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4773 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5615 u36 36) u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2176 106),(R Z6752 u82 82),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3128 63),Z7466,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4946 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z5968 u83 83),Z1341,Z1341⟩,⟨(R u113 Z2537 113),Z6975,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7732,Z3380,Z3380⟩⟩,⟨⟨Z588,(R (R (R (R Z5138 u36 36) u78 78) u96 96) u100 100),Z588,Z588⟩,⟨Z1515,(R Z6192 u82 82),Z1515,Z1515⟩,⟨(R u113 Z2739 113),Z7121,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3670⟩,⟨⟨(R u24 Z975 24),(R Z5326 u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6468,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u113 Z2947 113),(R Z7252 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4038⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4810,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u24 Z1190 24),(R Z5729 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2223,Z6817,Z2223,Z2223⟩,⟨(R u63 Z3234 63),Z7592,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z390,(R (R (R (R Z5002 u36 36) u76 76) u96 96) u100 100),Z390,Z390⟩,⟨Z1399,Z6044,Z1399,Z1399⟩,⟨(R u113 Z2570 113),Z7007,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,Z7766,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R Z5190 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6242 u83 83),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2792,Z7165,Z2792,Z2792⟩,Z3759⟩,⟨⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R Z5376 u36 36) u100 100),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨Z2002,Z6530,Z2002,Z2002⟩,⟨(R u63 Z3024 63),(R Z7273 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4276 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4565 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1071,(R (R Z5459 u96 96) u109 109),Z1071,Z1071⟩,⟨Z2066,Z6612,Z2066,Z2066⟩,⟨Z3092,(R Z7338 u83 83),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z232 65),Z4892,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,(R (R (R Z5778 u36 36) u100 100) u126 126),Z1273,Z1273⟩,⟨(R Z2319 u46 46),Z6891,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3267 63),Z7650,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5047 u76 76) u109 109) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6120,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2668 u36 36),(R Z7057 u83 83),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3578⟩,⟨⟨(R u15 Z760 15),(R (R Z5237 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),Z6316,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2871,(R Z7200 u82 82),Z2871,Z2871⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1091 24),Z5506,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6712,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨Z3115,Z7434,Z3115,Z3115⟩⟩,⟨⟨(R u102 Z292 102),(R Z4922 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u26 Z1297 26),(R Z5861 u126 126),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u49 Z2519 49),(R Z6920 u83 83),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3325,Z7690,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z555 79),(R Z5073 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,Z6166,Z1499,Z1499⟩,⟨Z2700,Z7108,Z2700,Z2700⟩,Z3635⟩,⟨⟨(R u26 Z875 26),(R Z5299 u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1913,Z6438,Z1913,Z1913⟩,⟨(R Z2910 u88 88),(R Z7237 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4781,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1135 24),(R (R (R Z5667 u36 36) u100 100) u109 109),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R Z6757 u82 82),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u127 Z3165 127),Z7567,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4951 u76 76) u126 126),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,Z5990,Z1366,Z1366⟩,⟨(R u49 Z2542 49),Z6980,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7740,Z3434,Z3434⟩⟩,⟨⟨Z618,(R (R (R Z5147 u78 78) u96 96) u126 126),Z618,Z618⟩,⟨(R u26 Z1519 26),(R Z6204 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2753,Z7129,Z2753,Z2753⟩,Z3690⟩,⟨⟨Z979,Z5349,Z979,Z979⟩,⟨(R u110 (R u102 Z1965 102) 110),Z6488,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R u113 Z2956 113),(R Z7257 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z173,(R (R Z4839 u36 36) u100 100),Z173,Z173⟩,⟨(R u24 Z1194 24),(R (R (R Z5743 u96 96) u109 109) u112 112),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2238,Z6824,Z2238,Z2238⟩,⟨(R u127 Z3248 127),Z7611,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5010 u76 76) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1404,Z6060,Z1404,Z1404⟩,⟨(R Z2593 u82 82),Z7020,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3495,Z7798,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z742 79),(R Z5197 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6252 u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R (R Z7176 u82 82) u83 83),Z2806,Z2806⟩,Z3763⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5381 u36 36) u100 100) u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2015,Z6538,Z2015,Z2015⟩,⟨(R u127 Z3049 127),(R Z7281 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4310 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4578 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5463 u96 96) u126 126),Z1076,Z1076⟩,⟨Z2095,Z6644,Z2095,Z2095⟩,⟨Z3096,(R Z7351 u83 83),Z3096,Z3096⟩⟩,⟨⟨Z247,(R (R Z4900 u112 112) u126 126),Z247,Z247⟩,⟨(R Z1283 u90 90),(R (R (R Z5783 u36 36) u100 100) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6901 u82 82) u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7660,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z459,(R (R Z5051 u76 76) u112 112),Z459,Z459⟩,⟨Z1471,Z6128,Z1471,Z1471⟩,⟨Z2678,Z7071,Z2678,Z2678⟩,Z3593⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5258 u36 36) u96 96) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1813 u100 100),Z6402,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u24 Z2877 24),(R Z7220 u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4750 u76 76) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R Z5602 u96 96),Z1095,Z1095⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6720,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3119,Z7441,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z309 15),(R Z4931 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1301 26),(R Z5872 u126 126),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2526 113),Z6935,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z7710,Z3351,Z3351⟩⟩,⟨⟨Z569,(R (R Z5091 u78 78) u96 96),Z569,Z569⟩,⟨Z1504,(R Z6176 u82 82),Z1504,Z1504⟩,⟨(R u49 Z2707 49),Z7112,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩,⟨⟨Z939,(R Z5311 u126 126),Z939,Z939⟩,⟨(R u102 Z1953 102),Z6446,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u49 Z2920 49),(R Z7241 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4787,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1180 u83 83) u88 88),(R (R (R Z5671 u36 36) u100 100) u126 126),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2189,(R Z6763 u82 82),Z2189,Z2189⟩,⟨Z3195,Z7576,Z3195,Z3195⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4962 u76 76) u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1390,Z6012,Z1390,Z1390⟩,⟨(R u49 Z2546 49),Z6984,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,Z7748,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R Z6216 u82 82),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩,⟨(R Z2776 u38 38),Z7136,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3716⟩,⟨⟨(R u24 Z983 24),(R (R (R Z5363 u36 36) u96 96) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z1969 102),Z6496,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u26 Z2972 26),(R Z7263 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,(R (R Z4119 u76 76) u126 126)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4857 u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1198 24),(R Z5750 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2248,Z6839,Z2248,Z2248⟩,⟨(R u127 Z3252 127),Z7631,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R (R Z5017 u36 36) u76 76) u100 100) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1408 26),Z6080,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2606 49),(R Z7040 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3501,Z7824,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z746 79),Z5205,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6268 u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),(R (R Z7181 u82 82) u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3793⟩,⟨⟨Z1045,(R Z5409 u109 109),Z1045,Z1045⟩,⟨Z2027,Z6552,Z2027,Z2027⟩,⟨(R u127 Z3057 127),(R Z7286 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4634 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1080 24),(R (R Z5470 u36 36) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2105 u42 42),Z6668,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3105,(R Z7380 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4906 u76 76) u78 78),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u26 Z1289 26),(R (R (R Z5787 u36 36) u100 100) u126 126),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2471,(R Z6907 u82 82),Z2471,Z2471⟩,⟨(R u127 Z3295 127),Z7668,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z5055 u76 76) u126 126),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1481,Z6140,Z1481,Z1481⟩,⟨Z2686,Z7096,Z2686,Z2686⟩,Z3614⟩,⟨⟨(R u15 Z768 15),(R Z5266 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,Z6410,Z1871,Z1871⟩,⟨Z2891,(R Z7227 u82 82),Z2891,Z2891⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4766 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R (R Z5607 u96 96) u126 126),Z1112,Z1112⟩,⟨(R u106 Z2172 106),Z6737,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3123,Z7446,Z3123,Z3123⟩⟩,⟨⟨(R u79 Z328 79),(R Z4937 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1305 26),Z5942,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u113 Z2530 113),Z6970,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,Z7717,Z3372,Z3372⟩⟩,⟨⟨Z583,(R Z5100 u78 78),Z583,Z583⟩,⟨(R u26 Z1511 26),(R Z6188 u82 82),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2731 113),Z7117,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3651⟩,⟨⟨(R u24 Z971 24),(R (R Z5317 u36 36) u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1957 102),Z6454,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2932 49),(R Z7247 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4797,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R u24 Z1186 24),(R (R (R (R Z5713 u36 36) u96 96) u100 100) u112 112),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2203,(R Z6776 u83 83),Z2203,Z2203⟩,⟨(R Z3202 u46 46),Z7583,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u26 Z1395 26),Z6030,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2550 49),Z6990,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,Z7753,Z3462,Z3462⟩⟩,⟨⟨Z692,(R (R Z5179 u78 78) u112 112),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2782 102),Z7151,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3735⟩,⟨⟨(R u24 Z987 24),(R Z5370 u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1978,Z6514,Z1978,Z1978⟩,⟨(R u106 Z3005 106),(R Z7269 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4863 u36 36) u100 100) u109 109),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1202 24),(R (R (R Z5763 u36 36) u100 100) u109 109),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6847,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3258 127),Z7638,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5030 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1412,Z6100,Z1412,Z1412⟩,⟨(R u49 Z2610 49),(R Z7044 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3519,Z7832,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z751 79),Z5210,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6288 u83 83),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2846 127),(R (R Z7186 u82 82) u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3800⟩,⟨⟨Z1052,(R (R Z5414 u112 112) u126 126),Z1052,Z1052⟩,⟨Z2038,Z6564,Z2038,Z2038⟩,⟨Z3068,(R Z7296 u83 83),Z3068,Z3068⟩,(R (R (R Z4515 u36 36) u96 96) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4546 u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1063,Z5440,Z1063,Z1063⟩,⟨(R Z2054 u38 38),Z6596,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3087,(R Z7332 u83 83),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z221 65),Z4880,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1235,Z1235⟩,⟨Z2313,(R Z6884 u82 82),Z2313,Z2313⟩,⟨Z3264,Z7645,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5043 u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6110,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2634 113),(R Z7051 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3551⟩,⟨⟨(R u79 Z757 79),Z5219,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6304,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2855,(R Z7194 u82 82),Z2855,Z2855⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4733 u76 76) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1088 24),(R Z5503 u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u106 Z2119 106),Z6688,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3112,Z7424,Z3112,Z3112⟩⟩,⟨⟨Z285,(R (R Z4919 u76 76) u78 78),Z285,Z285⟩,⟨(R u26 Z1294 26),(R Z5857 u112 112),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u49 Z2510 49),(R Z6914 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7680,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5063 u36 36) u78 78) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,Z6158,Z1495,Z1495⟩,⟨(R Z2697 u100 100),Z7105,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5274 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z6428,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2907 u88 88),(R Z7233 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3876⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4774 u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z5616 u36 36) u100 100) u126 126),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u106 Z2177 106),(R Z6753 u82 82),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3136 63),Z7469,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4948 u76 76) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,Z5980,Z1343,Z1343⟩,⟨(R u113 Z2538 113),Z6976,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7734,Z3417,Z3417⟩⟩,⟨⟨Z589,(R (R (R Z5144 u78 78) u96 96) u112 112),Z589,Z589⟩,⟨Z1516,(R Z6194 u82 82),Z1516,Z1516⟩,⟨(R u113 Z2743 113),Z7125,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩,⟨⟨(R u24 Z976 24),(R Z5341 u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1962 102),Z6472,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2952 113),(R Z7254 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4827 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1191 24),(R Z5730 u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2224,Z6818,Z2224,Z2224⟩,⟨(R u63 Z3237 63),Z7595,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z392,(R (R Z5006 u76 76) u96 96),Z392,Z392⟩,⟨Z1400,Z6050,Z1400,Z1400⟩,⟨(R u113 Z2572 113),Z7009,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,Z7768,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5191 u78 78) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u24 Z1617 24),(R Z6244 u83 83),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u102 Z2795 102),Z7166,(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3760⟩,⟨⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z5378 u36 36) u100 100) u112 112),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨Z2003,Z6532,Z2003,Z2003⟩,⟨(R u63 Z3025 63),(R Z7275 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4568 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,(R (R Z5460 u96 96) u112 112),Z1072,Z1072⟩,⟨(R u102 Z2072 102),Z6620,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3093,(R Z7340 u83 83),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4894 u109 109) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,(R (R (R (R Z5779 u36 36) u100 100) u109 109) u112 112),Z1274,Z1274⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7651,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5048 u76 76) u109 109),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z6122,Z1447,Z1447⟩,⟨Z2669,(R Z7063 u83 83),Z2669,Z2669⟩,Z3579⟩,⟨⟨(R u15 Z761 15),(R Z5243 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),Z6328,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u24 Z2872 24),(R Z7215 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4745 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1092 24),(R Z5508 u126 126),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u106 Z2164 106),Z6713,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3116,Z7435,Z3116,Z3116⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4926 u76 76) u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1298 26),(R (R Z5864 u109 109) u112 112),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u49 Z2522 49),(R Z6921 u83 83),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3326,Z7695,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5077 u78 78) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,Z6168,Z1500,Z1500⟩,⟨(R u49 Z2701 49),Z7109,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3637⟩,⟨⟨Z887,(R Z5307 u112 112),Z887,Z887⟩,⟨(R Z1923 u109 109),Z6440,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2911 u88 88),(R Z7238 u82 82),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4782,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1176 u83 83) u88 88),(R (R (R Z5668 u36 36) u100 100) u112 112),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z6759 u82 82),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R (R Z3175 u109 109) u126 126),Z7568,(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩⟩,⟨⟨Z349,(R (R Z4955 u76 76) u96 96),Z349,Z349⟩,⟨Z1371,Z5992,Z1371,Z1371⟩,⟨(R u49 Z2543 49),Z6981,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7743,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5149 u36 36) u78 78) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,(R Z6208 u82 82),Z1520,Z1520⟩,⟨Z2762,Z7130,Z2762,Z2762⟩,Z3697⟩,⟨⟨Z980,Z5350,Z980,Z980⟩,⟨(R u102 Z1966 102),Z6490,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u113 Z2958 113),(R Z7258 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R (R Z4849 u36 36) u96 96) u100 100),Z179,Z179⟩,⟨(R u24 Z1195 24),(R (R Z5747 u96 96) u112 112),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2240,Z6826,Z2240,Z2240⟩,⟨(R u127 Z3249 127),Z7613,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z401,(R (R (R Z5011 u76 76) u96 96) u126 126),Z401,Z401⟩,⟨(R u26 Z1405 26),Z6062,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2594,Z7029,Z2594,Z2594⟩,⟨Z3496,Z7800,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5198 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6256 u83 83),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),(R (R Z7177 u82 82) u83 83),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩,⟨⟨Z1023,(R Z5404 u112 112),Z1023,Z1023⟩,⟨Z2016,Z6540,Z2016,Z2016⟩,⟨(R u127 Z3050 127),(R Z7282 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4330 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4580 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1077 24),(R (R Z5465 u36 36) u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2096,Z6650,Z2096,Z2096⟩,⟨Z3097,(R Z7352 u83 83),Z3097,Z3097⟩⟩,⟨⟨(R Z269 u38 38),Z4901,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1285 u90 90),(R (R (R Z5784 u36 36) u100 100) u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6902 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7662,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5052 u76 76) u112 112),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1478,Z6130,Z1478,Z1478⟩,⟨Z2680,Z7080,Z2680,Z2680⟩,Z3595⟩,⟨⟨(R u15 Z765 15),(R Z5260 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1814 u100 100),Z6404,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u24 Z2878 24),(R Z7222 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4757 u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,(R (R Z5604 u96 96) u112 112),Z1096,Z1096⟩,⟨(R u110 (R u106 Z2168 106) 110),Z6726,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3120,Z7442,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4932 u76 76) u109 109),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1302 26),Z5882,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u113 Z2527 113),Z6938,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z7713,Z3352,Z3352⟩⟩,⟨⟨Z578,(R (R (R Z5092 u36 36) u78 78) u100 100),Z578,Z578⟩,⟨(R u26 Z1506 26),(R Z6182 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2717 49),Z7113,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3644⟩,⟨⟨Z940,Z5314,Z940,Z940⟩,⟨(R u102 Z1954 102),Z6448,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2921 49),(R Z7243 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4788 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1183 24),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2191,(R Z6767 u83 83),Z2191,Z2191⟩,⟨Z3199,Z7577,Z3199,Z3199⟩⟩,⟨⟨(R u24 Z365 24),(R Z4964 u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1392 u83 83),Z6020,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u49 Z2547 49),Z6985,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z7749,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5155 u36 36) u78 78) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z6222 u82 82),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R Z2777 u38 38),Z7140,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3719⟩,⟨⟨Z984,(R Z5365 u96 96),Z984,Z984⟩,⟨(R u110 (R u102 Z1970 102) 110),Z6500,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u26 Z2978 26),(R Z7265 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4858 u96 96) u126 126),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1199 24),(R (R Z5751 u96 96) u126 126),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2249,Z6841,Z2249,Z2249⟩,⟨(R u127 Z3253 127),Z7632,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u26 Z1409 26),Z6084,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2607 49),(R Z7041 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3505,Z7825,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),Z5206,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6272 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R (R Z7182 u82 82) u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3794⟩,⟨⟨Z1046,(R Z5410 u109 109),Z1046,Z1046⟩,⟨Z2028,Z6558,Z2028,Z2028⟩,⟨(R u127 Z3061 127),(R Z7290 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4638,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z5471 u36 36) u100 100),Z1082,Z1082⟩,⟨(R Z2107 u42 42),Z6672,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3106,(R Z7389 u83 83),Z3106,Z3106⟩⟩,⟨⟨(R Z273 u38 38),(R (R (R Z4910 u76 76) u78 78) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u26 Z1290 26),(R (R (R Z5788 u36 36) u100 100) u126 126),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2477 u46 46),(R Z6908 u82 82),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),Z7670,(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z5056 u76 76) u126 126),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1482,Z6144,Z1482,Z1482⟩,⟨Z2688,Z7097,Z2688,Z2688⟩,Z3615⟩,⟨⟨(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R Z5267 u96 96) u126 126),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z810 u76 76) u78 78) u96 96) u112 112)⟩,⟨Z1885,Z6412,Z1885,Z1885⟩,⟨Z2896,(R Z7228 u82 82),Z2896,Z2896⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4768,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1122,(R (R Z5611 u36 36) u100 100),Z1122,Z1122⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6738,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u63 Z3125 63),Z7448,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4939 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1306 26),Z5956,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u113 Z2531 113),Z6971,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3373,Z7724,Z3373,Z3373⟩⟩,⟨⟨Z585,(R (R Z5101 u78 78) u126 126),Z585,Z585⟩,⟨(R u26 Z1512 26),(R Z6189 u82 82),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2732 113),Z7118,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3661⟩,⟨⟨Z972,(R Z5323 u112 112),Z972,Z972⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6456,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u113 Z2940 113),(R Z7248 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z4800,Z141,Z141⟩,⟨(R u24 Z1187 24),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2212,Z6782,Z2212,Z2212⟩,⟨(R Z3203 u46 46),Z7585,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z380,(R Z4988 u76 76),Z380,Z380⟩,⟨(R u26 Z1396 26),Z6032,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2551 49),Z6994,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,Z7760,Z3463,Z3463⟩⟩,⟨⟨(R Z694 u46 46),(R (R (R Z5183 u78 78) u109 109) u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2783,Z7157,Z2783,Z2783⟩,Z3739⟩,⟨⟨(R u24 Z988 24),(R Z5371 u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1980,Z6516,Z1980,Z1980⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7270 u82 82),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,Z4262⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4864 u36 36) u100 100) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1203 24),(R (R (R Z5764 u36 36) u100 100) u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6858,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3259 127),Z7641,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5031 u76 76) u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1413,(R Z6102 u82 82),Z1413,Z1413⟩,⟨(R u113 Z2621 113),(R Z7045 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3524⟩,⟨⟨(R u79 Z752 79),(R Z5211 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z6290 u83 83),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2847 127),(R (R Z7187 u82 82) u83 83),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3810⟩,⟨⟨Z1053,Z5415,Z1053,Z1053⟩,⟨Z2039,Z6566,Z2039,Z2039⟩,⟨Z3071,(R Z7299 u83 83),Z3071,Z3071⟩,(R (R (R Z4516 u36 36) u96 96) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26428 ok26428)
