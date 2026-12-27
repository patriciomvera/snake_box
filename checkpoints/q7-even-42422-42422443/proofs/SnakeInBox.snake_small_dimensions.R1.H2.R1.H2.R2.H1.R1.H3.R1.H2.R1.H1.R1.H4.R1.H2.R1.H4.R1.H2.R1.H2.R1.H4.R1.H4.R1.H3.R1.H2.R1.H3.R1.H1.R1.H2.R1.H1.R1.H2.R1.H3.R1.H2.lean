import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s31225 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490139) (lf 9003056050843736145988) (lf 155653)) (node (lf 1053944578863022218) (lf 1116992771199516712) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 860169) (lf 127558314950692) (lf 860169) (lf 860169)) (node (lf 16040943819) (lf 1098959680723779604) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956875) (lf 927837191689322542) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 927840484922605620) (lf 64324987412501) (lf 64324987412501)) (node (lf 794701) (lf 747672307484426248) (lf 794701) (lf 794701)) (node (lf 2023543) (lf 882798990016725028) (lf 2023543) (lf 2023543))) (node (node (lf 12416458889) (lf 7526974222785304559632) (lf 12416458889) (lf 12416458889)) (node (lf 16711622839) (lf 981896874993287244) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 8560136001704948105224) (lf 8120901717) (lf 8120901717)) (node (lf 68727329235005) (lf 801732000385220646) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1826959) (lf 9298140877041540218896) (lf 1826959) (lf 1826959)) (node (lf 516143) (lf 1004411577682149384) (lf 516143) (lf 516143)) (node (lf 843811) (lf 945849385739436044) (lf 843811) (lf 843811)) (node (lf 3293461) (lf 8560136028093227171896) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3342709) (lf 9003002018643323879512) (lf 1089541)) (node (lf 11142328850567594852366) (lf 1135019264605519912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8634058123378647646346) (lf 1004411580500721714) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 801722104780570644) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 837769597188259894) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460787) (lf 1135006070466150452) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089990970954113218) (lf 7231790284410349322248) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077753) (lf 1098976173398310948) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 6641611572038928285712) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393243) (lf 963883575726997582) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855771) (lf 909801898767892488) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609204125884) (lf 7969876236634862157862) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 319523) (lf 810733700471226396) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 122607894986764) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8929278100447367282850) (lf 101162317971468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424553) (lf 8560262128882793775160) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 95668450910254) (lf 4764803079) (lf 4764803079)) (node (lf 16107552912) (lf 1117024657037197352) (lf 16107552912) (lf 16107552912)) (node (lf 7315628109) (lf 1004418178241675324) (lf 7315628109) (lf 7315628109)) (node (lf 16443662547) (lf 7969876226739257507860) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645553156114) (lf 918839888039215168) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93696104730989123407757334) (lf 9298276005921082507318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672078421) (lf 972852292208590856) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303956283625) (lf 103361341259812) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506572230805) (lf 9150404794865009737744) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 981902372551442516) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398229021) (lf 882786895388639244) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 7969840210036866383914) (lf 2056383) (lf 2056383))) (node (node (lf 88859811120682653817520134) (lf 9298077833243826683932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125357547602052) (lf 127558314950668) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 1098986069003108364) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 891816087560699964) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79174032212100) (lf 1134996726765027356) (lf 79174032212100) (lf 79174032212100)) (node (lf 133603213631667) (lf 9297978767246163886132) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 1004421477716131914) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434528969722038816768052) (lf 9003056024455457079316) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 113260637192270) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 963875879145603136) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 7231889363602151653384) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 990910671452045348) (lf 8389615707) (lf 8389615707))) (node (node (lf 188431) (lf 9298077826646756917264) (lf 188431) (lf 188431)) (node (lf 103916399665309) (lf 1117010363385905238) (lf 103916399665309) (lf 103916399665309)) (node (lf 138553297944780) (lf 120952453365772) (lf 138553297944780) (lf 138553297944780)) (node (lf 17249050873) (lf 9002839868166017318962) (lf 17249050873) (lf 17249050873))) (node (node (lf 57728185999397) (lf 9298275991627431346204) (lf 57728185999397) (lf 57728185999397)) (node (lf 7047012421) (lf 105014500835364) (lf 7047012421) (lf 7047012421)) (node (lf 8121098345) (lf 120953527566348) (lf 8121098345) (lf 8121098345)) (node (lf 3522881) (lf 9002902928456405270596) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 972886378411655238) (lf 1204357)) (node (lf 7315218469) (lf 918839882200645672) (lf 7315218469) (lf 7315218469)) (node (lf 99740291179273090748661770) (lf 1004403883113906214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772246187) (lf 8560036929110215540756) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 95668451147822) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 963869282075836468) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510190609) (lf 882780298318807048) (lf 6510190609) (lf 6510190609)) (node (lf 16712130803) (lf 972870983906312228) (lf 16712130803) (lf 16712130803))) (node (node (lf 828750302433935496) (lf 810727101253877776) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16711688377) (lf 1135019264605585484) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 7453367386077380771848) (lf 1794139) (lf 1794139)) (node (lf 114852565098911132447113276) (lf 8117396146029278461990) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 4362346525) (lf 9150666003643397701648) (lf 4362346525) (lf 4362346525)) (node (lf 1564847) (lf 122604674187272) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 93465736462348) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 7748515317645549535288) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1044956067077619804) (lf 1409392645)) (node (lf 16040452267) (lf 1080977167783411752) (lf 16040452267) (lf 16040452267)) (node (lf 6241755211) (lf 1099000916571226162) (lf 6241755211) (lf 6241755211)) (node (lf 1974385) (lf 7748461254658811691028) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 981884785264377910) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 837769592691966006) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929206034056095482002) (lf 8559955857719852957704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943320) (lf 972878680487821348) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 7084360451406527102992) (lf 12550627467) (lf 12550627467)) (node (lf 7010609527555859234970) (lf 1117005965339295822) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675162) (lf 8560262102494514708488) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 945847188461338662) (lf 1007735) (lf 1007735))) (node (node (lf 1466531) (lf 819740900531290140) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 122608700391436) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 945859281344233484) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 990893080339775544) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 819744752043212816) (lf 11208302727) (lf 11208302727)) (node (lf 32439284441139) (lf 9150395804158429397038) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132458639373) (lf 1004411581708681284) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315731) (lf 9002893894868871446548) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312403) (lf 105564055797824) (lf 10537312403) (lf 10537312403)) (node (lf 101717107859607) (lf 9150449853951027707962) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610133) (lf 1098953083654012936) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641238713) (lf 972885277557686308) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719763613) (lf 7527136352371890192400) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362575925) (lf 119853210615892) (lf 4362575925) (lf 4362575925)) (node (lf 53332555767837) (lf 1044916484389896204) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 8560172049193664806954) (lf 1958111) (lf 1958111))) (node (node (lf 819750800901554310) (lf 963856087936303132) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839052807) (lf 134155384815628) (lf 5839052807) (lf 5839052807)) (node (lf 16040927463) (lf 108858899480588) (lf 16040927463) (lf 16040927463)) (node (lf 3309881) (lf 8560262131081817030716) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13624270987) (lf 102265520603176) (lf 13624270987) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 9150422829054728552500) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998018190) (lf 1004421478253002834) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641320629) (lf 846767993437601828) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659209) (lf 117658683621460) (lf 10134659209) (lf 10134659209)) (node (lf 35737953542185) (lf 9150548936441364922432) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 7231925392399170682888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 1044956066809085988) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319063) (lf 8855364976076177129488) (lf 1319063) (lf 1319063)) (node (lf 139101174472885) (lf 1135026961187078234) (lf 139101174472885) (lf 139101174472885)) (node (lf 138553297830044) (lf 765703198936973324) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249018049) (lf 9002857882564526833714) (lf 17249018049) (lf 17249018049))) (node (node (lf 10920940896786378424328) (lf 918833285130780712) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 581641) (lf 122607492284452) (lf 581641) (lf 581641)) (node (lf 108807751488355205487820840) (lf 747678904554389524) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342661) (lf 9002920942854914785348) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1044946171472969802) (lf 1204359)) (node (lf 4093943821) (lf 1116998268757737512) (lf 4093943821) (lf 4093943821)) (node (lf 113813212455051) (lf 1004403883382341674) (lf 113813212455051) (lf 113813212455051)) (node (lf 1957999) (lf 765693307761541140) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 819754099167117364) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299813) (lf 1116991671688134708) (lf 64325524299813) (lf 64325524299813)) (node (lf 925713) (lf 990866690986311688) (lf 925713) (lf 925713)) (node (lf 16577880279) (lf 1098971775351734308) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878685320429704) (lf 918813493921382416) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 94905178124558541550665770) (lf 981896875395989580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733439179) (lf 8560172030501967134728) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 7231970444888118886438) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092321) (lf 85767544438812) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 14965571596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 1044932977064558604) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 882806689282687032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 136347495596072) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 1004413779926663224) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952553) (lf 9002839851673342902292) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 1135007172595253302) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 9150449851752004452406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369429) (lf 765686706262540296) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445145505848) (lf 1098979471933243428) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 7896017190651223769104) (lf 1286173) (lf 1286173)) (node (lf 9224227823600260169882) (lf 9150548944137946316878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555817045) (lf 9003056017858387312648) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105595) (lf 8560280133385698639910) (lf 2105595) (lf 2105595))) (node (node (lf 88255274414891845003001860) (lf 7527136358968959959068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728707) (lf 122609103093772) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 103361341259788) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 1098979471933669432) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 1080953530431176720) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 918829987938271278) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 13758972100) (lf 122608700719172) (lf 13758972100) (lf 13758972100)) (node (lf 2007157) (lf 8117513229723985657876) (lf 2007157) (lf 2007157))) (node (node (lf 12147925125) (lf 927853686511222860) (lf 12147925125) (lf 12147925125)) (node (lf 7010591510958326464662) (lf 1116994970223116346) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 7231871349203642138632) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956054201) (lf 1098986069003108388) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8117414157133615939732) (lf 9150449830861283524624) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311901) (lf 131948912312404) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 93461307228172) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105473) (lf 945849387484594218) (lf 2105473) (lf 2105473))) (node (node (lf 8486322024707295297670) (lf 1134992876326518812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486173319) (lf 1004406080929234964) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911047) (lf 1098989367538040844) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 990895279363031100) (lf 3506491) (lf 3506491)))) (node (node (node (lf 909820593553129611) (lf 131952334995496) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 31339638579237) (lf 864790090944610356) (lf 31339638579237) (lf 31339638579237)) (node (lf 7583948877) (lf 118760074477656) (lf 7583948877) (lf 7583948877)) (node (lf 136905641205941) (lf 972868784883023908) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14563860617) (lf 117658683703382) (lf 14563860617) (lf 14563860617)) (node (lf 11511056563710617616424) (lf 1135012667535917120) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 53332287348821) (lf 7969822176946659196936) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315707) (lf 1099005860212703268) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269911) (lf 981863889644453904) (lf 1269911) (lf 1269911)) (node (lf 1135012671898730676) (lf 122604673400840) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1827035) (lf 945847186716147724) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 9002902918560800620594) (lf 3227907) (lf 3227907))) (node (node (lf 7181131819) (lf 98962489376808) (lf 7181131819) (lf 7181131819)) (node (lf 729157) (lf 122608700391460) (lf 729157) (lf 729157)) (node (lf 1117024664621465828) (lf 846758097832935444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195211) (lf 8117540277710028996676) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335435) (lf 3482023) (lf 9003002015344788996178) (lf 1335435)) (node (lf 1351112876378849292) (lf 981896874993221672) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 120410416439435) (lf 1099000916034355242) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 7231925398996240449556) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 98966986031156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 103916265447603) (lf 9150566944242804670516) (lf 103916265447603) (lf 103916265447603)) (node (lf 63228026216531) (lf 666607514057605128) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577650871) (lf 891810587452260388) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 79171279978512) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 1117004865827766348) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733373595) (lf 7969885227341442498568) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 8560136018197622521894) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319057) (lf 1116978477548240924) (lf 1319057) (lf 1319057)) (node (lf 12953559201) (lf 122606955347980) (lf 12953559201) (lf 12953559201)) (node (lf 1990891) (lf 891813885987192844) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 891813888537444408) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 16174669969) (lf 119853210615848) (lf 16174669969) (lf 16174669969)) (node (lf 59928551710733) (lf 105015709368376) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679219) (lf 846758101054357524) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 102265520816186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 927841585239539766) (lf 1499191) (lf 1499191)) (node (lf 64327135158341) (lf 882780298319003656) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554745) (lf 945859281344233508) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736280084) (lf 6863008529720864587792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 1080977167783559246) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294605) (lf 765693303332175884) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105535) (lf 9002812842170206535722) (lf 2105535) (lf 2105535))) (node (node (lf 56628540153895) (lf 918820091528314908) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840311429) (lf 122610042732556) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443580645) (lf 972885277557686284) (lf 16443580645) (lf 16443580645)) (node (lf 3375413) (lf 8560172059089269456956) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 819744752848519196) (lf 1122313) (lf 1122313)) (node (lf 133602945179827) (lf 7527091336166825705524) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 1004421477447696454) (lf 1695823) (lf 1695823)) (node (lf 66528305913909) (lf 972858890620960788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237127) (lf 112163273048140) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 918839883542921280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 747672312182259720) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 1098987168514752548) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270363) (lf 8043699229632225706000) (lf 270363) (lf 270363)) (node (lf 8389107741) (lf 1135043453861691476) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766861) (lf 107756703219724) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034801) (lf 1098971775352274986) (lf 8658034801) (lf 8658034801))) (node (node (lf 31338833174537) (lf 1080949679992864796) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 1004418175557320724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1044953867785797644) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 1098981670956924988) (lf 3408193) (lf 3408193)))) (node (node (node (lf 3154255887) (lf 819750800632234030) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834773) (lf 8043699249423435006004) (lf 33538661834773) (lf 33538661834773)) (node (lf 647185) (lf 127558314983528) (lf 647185) (lf 647185)) (node (lf 1135043461982863540) (lf 1098969576328445988) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14563942549) (lf 136352529055840) (lf 14563942549) (lf 14563942549)) (node (lf 12416639157) (lf 8855365009061525962828) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769431) (lf 9002839845076273135624) (lf 66526963769431) (lf 66526963769431)) (node (lf 9298289549712696230074) (lf 7231889380094826070054) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237135) (lf 1134986279256752144) (lf 1237135) (lf 1237135)) (node (lf 1135012671898681500) (lf 1004400582565707784) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 106390194929471084095537184) (lf 828755793682972684) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3457297) (lf 9003056040948131495986) (lf 3457297) (lf 3457297))) (node (node (lf 129204361715851) (lf 864791188308672552) (lf 129204361715851) (lf 129204361715851)) (node (lf 5973254153) (lf 122609640030244) (lf 5973254153) (lf 5973254153)) (node (lf 136355549880548) (lf 972858889278357524) (lf 136355549880548) (lf 136355549880548)) (node (lf 3277139) (lf 8560280149878373056580) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 1098986069003436100) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 1135007169977434152) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7047159817) (lf 12818677796) (lf 7047159817) (lf 7047159817)) (node (lf 16040943787) (lf 7231871355800711905300) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 95668451049518) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286629) (lf 927840485727911988) (lf 33538930286629) (lf 33538930286629)) (node (lf 925773) (lf 765686706262343688) (lf 925773) (lf 925773)) (node (lf 8121147479) (lf 891806189405683748) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942537) (lf 8043483056850111528976) (lf 14563942537) (lf 14563942537)) (node (lf 12953526453) (lf 112156629172300) (lf 12953526453) (lf 12953526453)) (node (lf 8120967257) (lf 846751503984590856) (lf 8120967257) (lf 8120967257)) (node (lf 114852675792889672658419772) (lf 6936804525309719674918) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627507527822) (lf 1080943082923098128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1581247) (lf 1004413776705437704) (lf 1581247) (lf 1581247)) (node (lf 942187) (lf 972870983906312204) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 846777892263657528) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3252619) (lf 1044953868054364248) (lf 872488965)) (node (lf 11142328850567594819598) (lf 113255335444520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8634058124478159274122) (lf 1004413779524010034) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 9002812830075578630164) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 864791194952532022) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573461) (lf 9150666023434607001652) (lf 134702322573461) (lf 134702322573461)) (node (lf 981902380672499858) (lf 7305577260705321746440) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528305946681) (lf 846777889042399268) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 6715398548333900709904) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 981897974504915022) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 8560235080896750436360) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 8560172046994641551398) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 9150395794262824747036) (lf 417827) (lf 417827)) (node (lf 565315) (lf 105015977410572) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1098979471933243404) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 972878681830260792) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 89619861667856) (lf 4765048839) (lf 4765048839)) (node (lf 131954281660560) (lf 1135043453861691432) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241755149) (lf 1004421476776607804) (lf 6241755149) (lf 6241755149)) (node (lf 16443662515) (lf 8117450179329202356244) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645083369476) (lf 927847087293972544) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107957927) (lf 7527136375461634375738) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076821) (lf 990866690986508296) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956283609) (lf 1098981670956531748) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121508719730843) (lf 7084387473004291375120) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124061) (lf 117654187327572) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605853) (lf 909808493555515404) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 8560136020396645777450) (lf 2023663) (lf 2023663))) (node (node (lf 100617059360903) (lf 7896134290838605381660) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 12818677772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 972886377069330444) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 7969939299124273365052) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 95668450738216) (lf 1138699) (lf 1138699)) (node (lf 6863008549520194945170) (lf 7084387492795500675124) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978770998051014) (lf 1004423676739420234) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676543674628493180980) (lf 1098959680724369428) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159239) (lf 113262784675918) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 105559559405632) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 8560054936911655288840) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 1044953867785797668) (lf 8389615675) (lf 8389615675))) (node (node (lf 778263) (lf 927820693713305616) (lf 778263) (lf 778263)) (node (lf 139100906021045) (lf 1135024762163822678) (lf 139100906021045) (lf 139100906021045)) (node (lf 121510666272924) (lf 127550328438796) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050865) (lf 7231970451485188653106) (lf 17249050865) (lf 17249050865))) (node (node (lf 57727112224777) (lf 95663954444328) (lf 57727112224777) (lf 57727112224777)) (node (lf 4765294601) (lf 122606686879780) (lf 4765294601) (lf 4765294601)) (node (lf 66528037642281) (lf 127550597431308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 8117477227315245695044) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1044943972449714246) (lf 1335429)) (node (lf 4093992973) (lf 927847081589604392) (lf 4093992973) (lf 4093992973)) (node (lf 99740291233317385788735498) (lf 1044957720237375526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498567338) (lf 747678909252026388) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892706443) (lf 1080959579020197934) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864357) (lf 981883680853753908) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583932433) (lf 891787497707765768) (lf 7583932433) (lf 7583932433)) (node (lf 16712130791) (lf 990885382684229668) (lf 16712130791) (lf 16712130791))) (node (node (lf 972865490509791368) (lf 819734300642836496) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1116998273120780468) (lf 963882476886474828) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398278219) (lf 7748515291257270468616) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245789) (lf 8560118003799113007142) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830173) (lf 819740897712603164) (lf 6509830173) (lf 6509830173)) (node (lf 1581121) (lf 1099000913752653832) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1098971775351734284) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 7969876246530466807864) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3473785) (lf 1099005860212736104) (lf 2483134469)) (node (lf 11745419407) (lf 119852807913512) (lf 11745419407) (lf 11745419407)) (node (lf 7315497035) (lf 1004406083345154104) (lf 7315497035) (lf 7315497035)) (node (lf 62129856946281) (lf 7969822183543728963604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 100066497658934) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 7527136373262611120182) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133264076883) (lf 666607518889443336) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943288) (lf 990893079265738788) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111115) (lf 7527082309176361648144) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029098) (lf 1135020364117213262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029609626) (lf 9002983960264349253640) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 9002956955159259398182) (lf 1007727) (lf 1007727))) (node (node (lf 3557105701) (lf 7084387479601361141788) (lf 3557105701) (lf 3557105701)) (node (lf 1614019) (lf 108864469516300) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 972880879511109644) (lf 7047258149) (lf 7047258149)) (node (lf 3522861) (lf 9003002001051137835064) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13355786375) (lf 837759150552727568) (lf 13355786375) (lf 13355786375)) (node (lf 32439284424723) (lf 819750795330633774) (lf 32439284424723) (lf 32439284424723)) (node (lf 59928551661581) (lf 1004418178778546244) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315699) (lf 9002902902068126203924) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147925139) (lf 1116998271643877440) (lf 12147925139) (lf 12147925139)) (node (lf 135802102669479) (lf 9298023806540972556346) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045637) (lf 6272640657369000624136) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641107641) (lf 990899676335603748) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 121508719730837) (lf 7600923328666862616592) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311925) (lf 1080983764853276756) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057741) (lf 81371108376588) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958079) (lf 882798992701292586) (lf 1958079) (lf 1958079))) (node (node (lf 1035927981531652258) (lf 981870486714220572) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821735768159698950) (lf 122605478903828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 990902974870536204) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 972880880853516348) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476885643) (lf 105564055535656) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 9297996781644673400884) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 1004423677276291154) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 882796790993436708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416376981) (lf 119857706909780) (lf 12416376981) (lf 12416376981)) (node (lf 66524816023605) (lf 981890278326222912) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798002144061472918) (lf 9002812823478508863496) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 120953527566372) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319055) (lf 9150512881256066826256) (lf 1319055) (lf 1319055)) (node (lf 139101174472861) (lf 1117024657037197408) (lf 139101174472861) (lf 139101174472861)) (node (lf 794719) (lf 801731996492808204) (lf 794719) (lf 794719)) (node (lf 17248952513) (lf 882803390747803698) (lf 17248952513) (lf 17248952513))) (node (node (lf 1400875) (lf 927840484519739432) (lf 1400875) (lf 1400875)) (node (lf 7047159879) (lf 122607894986788) (lf 7047159879) (lf 7047159879)) (node (lf 136905372803303) (lf 765693303332306964) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211591) (lf 7969939303522319876164) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1098989367538319434) (lf 1335431)) (node (lf 7315365925) (lf 1135012667535654952) (lf 7315365925) (lf 7315365925)) (node (lf 129207314784459) (lf 1004418177033715754) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449731119) (lf 9002776801278559600660) (lf 7449731119) (lf 7449731119))) (node (node (lf 7600842263877932630150) (lf 837768497676632116) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 1135006070466052148) (lf 64325524299797) (lf 64325524299797)) (node (lf 7584096273) (lf 1044909887320064008) (lf 7584096273) (lf 7584096273)) (node (lf 16577880247) (lf 828760191729549348) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878685320413320) (lf 927820693310341136) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 94905178124558541550665754) (lf 8855419052257054507084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139091) (lf 882780301003620360) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 7305757421183091310630) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319069) (lf 981870486713860124) (lf 1319069) (lf 1319069)) (node (lf 11806492703664705601568) (lf 105014500835340) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 1098976173398310924) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 9002893914660080746552) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 138546787287080) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 1004418177973239864) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663541480) (lf 7231970434992514236436) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013756563) (lf 864793393975787578) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 918834385179476022) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51132995625029) (lf 801715503818375176) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955257345633878072) (lf 882808885621522468) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537050976269) (lf 810727104206766096) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 981897974907617358) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 1098953083654602760) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105591) (lf 1044926380263669798) (lf 2105591) (lf 2105591))) (node (node (lf 1368103) (lf 864776896805077020) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 115461539381260) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1098981670956531724) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 7305793462074738245692) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13355901063) (lf 89620666974236) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 95663954755630) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14765629642) (lf 1099000917779185732) (lf 14765629642) (lf 14765629642)) (node (lf 68727597867123) (lf 9002956945263654748180) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 810733704834072708) (lf 112155823800355) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 1135009369001033786) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 7969741112153366380552) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 972886377069330468) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 990895282853224602) (lf 9298023783451228373008) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4094074909) (lf 136347495694420) (lf 4094074909) (lf 4094074909)) (node (lf 51132995575837) (lf 97859890610188) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067577) (lf 972870985248866346) (lf 8658067577) (lf 8658067577))) (node (node (lf 31338833174565) (lf 8855401011470265925660) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575865442498) (lf 1004410478975811604) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 1044950569250865164) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 9003002003250161090620) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1946296333) (lf 136350381572136) (lf 1946296333) (lf 1946296333)) (node (lf 31339638579221) (lf 9150449850652492824628) (lf 31339638579221) (lf 31339638579221)) (node (lf 5302231057) (lf 122610042896472) (lf 5302231057) (lf 5302231057)) (node (lf 139104664461493) (lf 990883183660941348) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14564139159) (lf 117660831187030) (lf 14564139159) (lf 14564139159)) (node (lf 11511308765289750364200) (lf 9298276011418640646208) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 5973401685) (lf 8117396129536604045320) (lf 5973401685) (lf 5973401685)) (node (lf 16846250203) (lf 134148204101668) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269903) (lf 79171280338960) (lf 1269903) (lf 1269903)) (node (lf 9298023808194401697948) (lf 1004384089891045384) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1827031) (lf 1044926379994693644) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 972875383295377458) (lf 3285391) (lf 3285391))) (node (node (lf 32438747488267) (lf 1080962874132037672) (lf 32438747488267) (lf 32438747488267)) (node (lf 860229) (lf 108864469516324) (lf 860229) (lf 860229)) (node (lf 131957033582820) (lf 882786895388770324) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244363) (lf 8560262135479863541828) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597579) (lf 3178869) (lf 1044950569519480914) (lf 1597579)) (node (lf 1351139265865924644) (lf 112156629106728) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8634058124478226456770) (lf 1004403883919212594) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194287) (lf 7305712375291212873748) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 1116991674574110772) (lf 9731956873) (lf 9731956873)) (node (lf 101716973740181) (lf 9298140896832749518900) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438002440724053245970) (lf 6124985639985762959368) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9150697582724241866934) (lf 972875381952888868) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 1080943082922639376) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 1135019264605683788) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139035) (lf 8560181037701221892104) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975676) (lf 846767996659007526) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1581217) (lf 1134992876326158364) (lf 1581217) (lf 1581217)) (node (lf 17248559293) (lf 105015306240012) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 972878680487821324) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 9002902921859335503928) (lf 3162407) (lf 3162407)))) (node (node (node (lf 107762072748165) (lf 3539325) (lf 107762072748165) (lf 107762072748165)) (node (lf 16174817425) (lf 131948912312360) (lf 16174817425) (lf 16174817425)) (node (lf 6241755205) (lf 122607895412792) (lf 6241755205) (lf 6241755205)) (node (lf 7718199347) (lf 9002857866071852417044) (lf 7718199347) (lf 7718199347))) (node (node (lf 1220629) (lf 102265520914490) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 1116992771199762486) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 891787497707962376) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775456473) (lf 972880879511109668) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663781805736280076) (lf 7084369458605781860368) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 1117005965339394126) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 801722100888010764) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056439) (lf 8560118005998136262698) (lf 2056439) (lf 2056439))) (node (node (lf 30239724199943) (lf 8043699236229295472668) (lf 30239724199943) (lf 30239724199943)) (node (lf 125358017388738) (lf 120959097602060) (lf 125358017388738) (lf 125358017388738)) (node (lf 15638241477) (lf 990899676335603724) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 882808888305942588) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2751602697) (lf 837759151358033948) (lf 2751602697) (lf 2751602697)) (node (lf 102816485367955) (lf 819754093865517108) (lf 102816485367955) (lf 102816485367955)) (node (lf 5302214727) (lf 122608834936902) (lf 5302214727) (lf 5302214727)) (node (lf 68727329169461) (lf 9002983966861419020308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1499287) (lf 1080976071694614604) (lf 1499287) (lf 1499287)) (node (lf 1515577) (lf 9150503900445091135552) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 9002758780282980319240) (lf 119311441748119) (lf 119311441748119)) (node (lf 9187586568371679461560) (lf 1044950569250865188) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 270359) (lf 918813495263854608) (lf 270359) (lf 270359)) (node (lf 106115557187765) (lf 981902372954128470) (lf 106115557187765) (lf 106115557187765)) (node (lf 121510733389981) (lf 108856349065228) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034785) (lf 6936804531906789441586) (lf 8658034785) (lf 8658034785))) (node (node (lf 57728185999399) (lf 1116978477548699676) (lf 57728185999399) (lf 57728185999399)) (node (lf 8486466157489704943750) (lf 1004421474092253204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 118754504278028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 7969885260326791331908) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5301739535) (lf 837765199141748782) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299827) (lf 918833286473154612) (lf 64325524299827) (lf 64325524299827)) (node (lf 7584096335) (lf 134155384815724) (lf 7584096335) (lf 7584096335)) (node (lf 1117027414004498612) (lf 801734195516096548) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12416360585) (lf 138549404860512) (lf 12416360585) (lf 12416360585)) (node (lf 136901614297269) (lf 9150512914241415659596) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901719) (lf 7231970428395444469768) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 8560054953404329705510) (lf 2072701) (lf 2072701))) (node (node (lf 1564823) (lf 963849491537641488) (lf 1564823) (lf 1564823)) (node (lf 532543) (lf 1004403881100640264) (lf 532543) (lf 532543)) (node (lf 843877) (lf 846770192460890124) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 1098976173398786098) (lf 3490065) (lf 3490065))) (node (node (lf 837765199679471754) (lf 918834384642424872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7046995977) (lf 118760074313764) (lf 7046995977) (lf 7046995977)) (node (lf 1925227) (lf 990873288056274964) (lf 1925227) (lf 1925227)) (node (lf 3342675) (lf 990899677409542212) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 8560235114981610897478) (lf 1106053)) (node (lf 4093992997) (lf 102261024309288) (lf 4093992997) (lf 4093992997)) (node (lf 1663051) (lf 14966161444) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 7748380189865518874644) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745239183) (lf 963865988708352046) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286613) (lf 8855364995867386429492) (lf 33538930286613) (lf 33538930286613)) (node (lf 630801) (lf 828737101985054728) (lf 630801) (lf 630801)) (node (lf 8121147447) (lf 909820588183601188) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139169) (lf 702640713149677584) (lf 14564139169) (lf 14564139169)) (node (lf 136902151184565) (lf 1080976068271833164) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885015) (lf 9002857859474782650376) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672658288700) (lf 7231952430489609371686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 1116971880478933008) (lf 1318945) (lf 1318945)) (node (lf 1564859) (lf 1004418174752014344) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 990885382684229644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 9002857885863061717048) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3375481) (lf 9003056061838852423768) (lf 1409359877)) (node (lf 11745452199) (lf 963883575726948392) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 1004418177570586674) (lf 1679437) (lf 1679437)) (node (lf 16040714415) (lf 6936804515414115024916) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570453523) (lf 918834390481076278) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447573) (lf 9298276004821570879540) (lf 103916265447573) (lf 103916265447573)) (node (lf 1089988771729391762) (lf 7748299118475156291592) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926621024313) (lf 882806686598234148) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12550627475) (lf 783705505637187600) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 113256140800078) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 945830695786921992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 882796793678037030) (lf 1056887) (lf 1056887))) (node (node (lf 1368227) (lf 9297969746852769595420) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 122608163454988) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 882808885621522444) (lf 7315726437) (lf 7315726437)) (node (lf 3522857) (lf 9002983986652628320312) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597689991) (lf 783715955024183312) (lf 9597689991) (lf 9597689991)) (node (lf 16107700368) (lf 810743596075876398) (lf 16107700368) (lf 16107700368)) (node (lf 7315496973) (lf 122608163848252) (lf 7315496973) (lf 7315496973)) (node (lf 16577880275) (lf 8560172037099036901396) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371454885892) (lf 105564055699520) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107957911) (lf 864793388674187322) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 1044909887320260616) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956283577) (lf 891820483057057828) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638229) (lf 837748701971038224) (lf 103914654638229) (lf 103914654638229)) (node (lf 8389107771) (lf 1080981565829988436) (lf 8389107771) (lf 8389107771)) (node (lf 53332555767885) (lf 972858889278226444) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023647) (lf 846770195682263082) (lf 2023647) (lf 2023647))) (node (node (lf 127005875364007) (lf 927827291588378652) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 14966161420) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 990900775847247884) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 9002956967253887303740) (lf 3211577) (lf 3211577)))) (node (node (node (lf 5033271307) (lf 98966985670696) (lf 5033271307) (lf 5033271307)) (node (lf 8929061901273753084066) (lf 837768492375031860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999912930287337614) (lf 122609103372362) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187076642734132) (lf 765703198936973348) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642887) (lf 1080977167783411747) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 1116998268757901376) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571270) (lf 765686710691774472) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 118754504278052) (lf 8255135803) (lf 8255135803))) (node (node (lf 86441664369572614215221262) (lf 8043708236831480463376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139100906021021) (lf 9150666042126304673878) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297944732) (lf 7248052236) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 7969840214434912895026) (lf 17249050817) (lf 17249050817))) (node (node (lf 57728185999369) (lf 819754091852234792) (lf 57728185999369) (lf 57728185999369)) (node (lf 729159) (lf 105014769303588) (lf 729159) (lf 729159)) (node (lf 7584161833) (lf 1099005860212703244) (lf 7584161833) (lf 7584161833)) (node (lf 3195205) (lf 8560199085085080240196) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 9003056051943247773766) (lf 1597573)) (node (lf 7315365931) (lf 105558753935400) (lf 7315365931) (lf 7315365931)) (node (lf 120410416455883) (lf 105014501408806) (lf 120410416455883) (lf 120410416455883)) (node (lf 8389501035) (lf 9002758786880050085908) (lf 8389501035) (lf 8389501035))) (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 98962489638964) (lf 64325255864341) (lf 64325255864341)) (node (lf 925793) (lf 909801896485683208) (lf 925793) (lf 925793)) (node (lf 16712130775) (lf 1044928579017981988) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878685320429716) (lf 837748699420753936) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1531963) (lf 8855401037858544992332) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 7969876220142187741192) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 828753598149492774) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4362346513) (lf 864776894657396764) (lf 4362346513) (lf 4362346513)) (node (lf 11806208975238779568160) (lf 105013292728332) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 828760191729549324) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 8117450199120411656248) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 6443139112) (lf 16040452263) (lf 16040452263)) (node (lf 5167996941) (lf 1004410481391730744) (lf 5167996941) (lf 5167996941)) (node (lf 7584194665) (lf 8117396136133673811988) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 1080963977066709046) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 864791189650931766) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48933972369477) (lf 9002677715489687502856) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950812216) (lf 1044936275599491108) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 7600869285471334072336) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 963883576398102606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 8560280116893024223240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 8560262118987189125158) (lf 974959) (lf 974959))) (node (node (lf 2751766533) (lf 7527109337371195686940) (lf 2751766533) (lf 2751766533)) (node (lf 1630403) (lf 122608834625548) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 990895278289027084) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 1044936275868319800) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 927831143100301328) (lf 11208351879) (lf 11208351879)) (node (lf 63225878470707) (lf 819750796135940142) (lf 63225878470707) (lf 63225878470707)) (node (lf 59929625468941) (lf 1004421477313478724) (lf 59929625468941) (lf 59929625468941)) (node (lf 16309182643) (lf 909808495837659156) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312389) (lf 1135012670153392192) (lf 10537312389) (lf 10537312389)) (node (lf 100617327796375) (lf 1135009369000935482) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995510293) (lf 6789149491433807593480) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956185305) (lf 1044942872669356068) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 846764701413228692) (lf 864770298930003984) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 4362575901) (lf 1117012562409111636) (lf 4362575901) (lf 4362575901)) (node (lf 53332555702301) (lf 1098959680723648524) (lf 53332555702301) (lf 53332555702301)) (node (lf 1827007) (lf 8560181056392919564330) (lf 1827007) (lf 1827007))) (node (node (lf 1035923583015338118) (lf 85768350105628) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1004400583371014164) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 1044946171204288524) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 9002983988851651575868) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13624369291) (lf 10939433000) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 7527136372163099492404) (lf 1482805) (lf 1482805)) (node (lf 647245) (lf 122609640243282) (lf 647245) (lf 647245)) (node (lf 139104933028069) (lf 891803990382395428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14563860629) (lf 10939531348) (lf 14563860629) (lf 14563860629)) (node (lf 66524279119913) (lf 1080969471202164800) (lf 66524279119913) (lf 66524279119913)) (node (lf 9076798001593970114710) (lf 6936804508817045258248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 1098999263142838308) (lf 16980598971) (lf 16980598971))) (node (node (lf 1564833) (lf 9298086833846011674640) (lf 1564833) (lf 1564833)) (node (lf 139100905971869) (lf 1135039055815114848) (lf 139100905971869) (lf 139100905971869)) (node (lf 778331) (lf 828753594659684364) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 9002893911361545863218) (lf 3162371) (lf 3162371))) (node (node (lf 3959808043) (lf 98961684070440) (lf 3959808043) (lf 3959808043)) (node (lf 5973270537) (lf 122608163455012) (lf 5973270537) (lf 5973270537)) (node (lf 136905372803301) (lf 801722100888141844) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293511) (lf 8117513256112264724548) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 8117540285406610391122) (lf 1597575)) (node (lf 7315169293) (lf 927853678659469352) (lf 7315169293) (lf 7315169293)) (node (lf 120410282221707) (lf 105014769844266) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194347) (lf 6789203541226405904404) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 864790095440904244) (lf 1187857) (lf 1187857)) (node (lf 64324987297813) (lf 963869282746941492) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 74774038544392) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 846774590507466788) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 79170474672144) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 9298140910026889052236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733439131) (lf 9002893888271801679880) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 7969840207837843128358) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805813393) (lf 85768349745180) (lf 10805813393) (lf 10805813393)) (node (lf 11806492703664705568800) (lf 122606686879756) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 846777889042399244) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 7969885253729721565240) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 12953444497) (lf 117654187327528) (lf 12953444497) (lf 12953444497)) (node (lf 59929625469003) (lf 972882535221231672) (lf 59929625469003) (lf 59929625469003)) (node (lf 1990771) (lf 7969840197942238478356) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 918836589504331834) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574676) (lf 918834385984782390) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327672045651) (lf 828737101985251336) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554793) (lf 891816085010481188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 8855247882485865283600) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738222026805) (lf 8855419053356566134862) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057755) (lf 81366276538380) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 9003056034351061729318) (lf 2105583) (lf 2105583))) (node (node (lf 30239724216359) (lf 9150449837458353291292) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704884293) (lf 122609640030220) (lf 5704884293) (lf 5704884293)) (node (lf 7852564517) (lf 891820483057057804) (lf 7852564517) (lf 7852564517)) (node (lf 3309875) (lf 7748515319844572790844) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13356032135) (lf 783715955829489692) (lf 13356032135) (lf 13356032135)) (node (lf 102816619602099) (lf 1116988373153349678) (lf 102816619602099) (lf 102816619602099)) (node (lf 120960038027460) (lf 1004413780866187334) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727597867093) (lf 8117540251321749930004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 112161125466188) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 9298276008120105762874) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 8117315064743311228936) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360920) (lf 1044943972181000228) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 990895282651873428) (lf 7600977371862391160848) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 138546787385428) (lf 8389107765) (lf 8389107765)) (node (lf 68725718556701) (lf 101158828146700) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067569) (lf 990885383758381098) (lf 8658067569) (lf 8658067569))) (node (node (lf 22542605918217) (lf 981870487116922908) (lf 22542605918217) (lf 22542605918217)) (node (lf 963883583311200390) (lf 1004411578487455764) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 115455969345548) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 1044938474891575356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5167620109) (lf 138549404860456) (lf 5167620109) (lf 5167620109)) (node (lf 64325255864371) (lf 9298023803242437673012) (lf 64325255864371) (lf 64325255864371)) (node (lf 794703) (lf 1099000919121363032) (lf 794703) (lf 794703)) (node (lf 1135043461982863588) (lf 1044926379994693668) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10805747849) (lf 1117010368419266646) (lf 10805747849) (lf 10805747849)) (node (lf 11511308769138242388008) (lf 927853679062138956) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 66526426882133) (lf 8560117987306438590472) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250171) (lf 6789167522324991524902) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564827) (lf 1080943082922999824) (lf 1564827) (lf 1564827)) (node (lf 1135012671898730652) (lf 122604673597448) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827023) (lf 91266713174028) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 9002983983354093436978) (lf 3293443) (lf 3293443))) (node (node (lf 102816082649227) (lf 1116991671687872552) (lf 102816082649227) (lf 102816082649227)) (node (lf 565257) (lf 122608834625572) (lf 565257) (lf 565257)) (node (lf 136355080093924) (lf 891794094777729044) (lf 136355080093924) (lf 136355080093924)) (node (lf 3293515) (lf 972885278900027460) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335443) (lf 3277173) (lf 1098993765584830546) (lf 1335443)) (node (lf 1433647) (lf 1080976068271767592) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 1004406082942500914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 7969795161945964691476) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 1116999922052169780) (lf 10805715081) (lf 10805715081)) (node (lf 134702591025331) (lf 1080962874132398132) (lf 134702591025331) (lf 134702591025331)) (node (lf 102158438020455122562727954) (lf 6567707497755597504520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 1044932977064558628) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 1116971880478474256) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 9150666036628746534988) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855819) (lf 891787500258377736) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606779068) (lf 9002857875967457067046) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12953329809) (lf 6862999529118679597084) (lf 12953329809) (lf 12953329809)) (node (lf 12953526433) (lf 122607492284428) (lf 12953526433) (lf 12953526433)) (node (lf 1990851) (lf 990893079265738764) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 8117513249515194957880) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 12886327440) (lf 136347495694376) (lf 12886327440) (lf 12886327440)) (node (lf 7315497029) (lf 1099000916973879352) (lf 7315497029) (lf 7315497029)) (node (lf 16577896691) (lf 7453367392674450538516) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 1080966176089964602) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 981884780768084022) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327135158293) (lf 909801896485879816) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456441) (lf 990895278289027108) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736230924) (lf 7600878292670588829712) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 1135020364117311566) (lf 4094124085) (lf 4094124085)) (node (lf 51133398294557) (lf 828743699054886924) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056431) (lf 828755797172748330) (lf 2056431) (lf 2056431))) (node (node (lf 56628540203047) (lf 918820092333621276) (lf 56628540203047) (lf 56628540203047)) (node (lf 112163408068740) (lf 122610311200780) (lf 112163408068740) (lf 112163408068740)) (node (lf 16443547845) (lf 1044942872669356044) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 9002893916859104002108) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9731907719) (lf 864780749122306076) (lf 9731907719) (lf 9731907719)) (node (lf 133603213615283) (lf 7896026217641687826484) (lf 133603213615283) (lf 133603213615283)) (node (lf 131405532717255) (lf 1099000917913403462) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389300) (lf 9003001981259928535060) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1761431) (lf 1080976073842098252) (lf 1761431) (lf 1761431)) (node (lf 35737953558581) (lf 927847082797678656) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 6789167505832317108232) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 115455969345572) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 221207) (lf 8855355968876922372112) (lf 221207) (lf 221207)) (node (lf 106115557187741) (lf 9150566962934502342742) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053766813) (lf 115454224138252) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 7969822200036403380274) (lf 8658034753) (lf 8658034753))) (node (node (lf 57727112241161) (lf 1134992876326617116) (lf 57727112241161) (lf 57727112241161)) (node (lf 581701) (lf 1004423673115541524) (lf 581701) (lf 581701)) (node (lf 1908841) (lf 1098997064119549964) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 8560181070686570725444) (lf 3473729) (lf 3473729)))) (node (node (node (lf 3154239495) (lf 864786796906020910) (lf 3154239495) (lf 3154239495)) (node (lf 29140480991253) (lf 9150503893848021368884) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510206993) (lf 666607512983797768) (lf 6510206993) (lf 6510206993)) (node (lf 1135041812513980596) (lf 828755793682972708) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14563844233) (lf 6862891436130552741904) (lf 14563844233) (lf 14563844233)) (node (lf 12953526455) (lf 9298086866831360507980) (lf 12953526455) (lf 12953526455)) (node (lf 6510288981) (lf 7305757404690416893960) (lf 6510288981) (lf 6510288981)) (node (lf 68727329366109) (lf 765703203366191142) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826967) (lf 9150548910053085855760) (lf 1826967) (lf 1826967)) (node (lf 516155) (lf 1004406080123928584) (lf 516155) (lf 516155)) (node (lf 942181) (lf 882798990016725004) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 7231970454783723536440) (lf 3178773) (lf 3178773))) (node (node (lf 1053944579064422562) (lf 100061195714600) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 860249) (lf 122610042732580) (lf 860249) (lf 860249)) (node (lf 7315742795) (lf 1044916484390027284) (lf 7315742795) (lf 7315742795)) (node (lf 3359067) (lf 9003002007648207601732) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 1138821) (lf 3490145) (lf 8560262136579375169606) (lf 1138821)) (node (lf 2885984269) (lf 1116994970222805032) (lf 2885984269) (lf 2885984269)) (node (lf 99740291233317385855918146) (lf 134155384815652) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 7969741118750436147220) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 981880387217866798) (lf 13892722831) (lf 13892722831)) (node (lf 64325524332597) (lf 9150512901047276126260) (lf 64325524332597) (lf 64325524332597)) (node (lf 7584096333) (lf 846751500762972168) (lf 7584096333) (lf 7584096333)) (node (lf 7986667575) (lf 945849385739436068) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139145) (lf 9297861653864642740240) (lf 14564139145) (lf 14564139145)) (node (lf 16711622837) (lf 1117004865827668044) (lf 16711622837) (lf 16711622837)) (node (lf 16644776150) (lf 7305793433487435923464) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672121417788) (lf 7969822193439333613606) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2214830097) (lf 1134986279256850448) (lf 2214830097) (lf 2214830097)) (node (lf 1564855) (lf 1004421473286946824) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 1044928579017981964) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 7305793459875714990136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 1098997064119713880) (lf 2483101701)) (node (lf 11745452175) (lf 113256140750888) (lf 11745452175) (lf 11745452175)) (node (lf 5167996997) (lf 1004421476105519154) (lf 5167996997) (lf 5167996997)) (node (lf 8855513644349823500462) (lf 7231952420594004721684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10134659219) (lf 927841589735833654) (lf 10134659219) (lf 10134659219)) (node (lf 134702859493557) (lf 837769591886659638) (lf 134702859493557) (lf 134702859493557)) (node (lf 1089990970752647314) (lf 7969660047360073564168) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66527500640313) (lf 891813885987192868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 6715425569931664982032) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 1080977167783460942) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 9002956938666584981512) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 9002893904764476096550) (lf 1056879) (lf 1056879))) (node (node (lf 1400995) (lf 7600878299267658596380) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 107764957872140) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 891816085010481164) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 8560280143281303289912) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 810737552788455440) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 810743596881182766) (lf 1466419) (lf 1466419)) (node (lf 59929625468997) (lf 1099000917242314812) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880243) (lf 882786898073387028) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645553156100) (lf 963875884313002048) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802102669491) (lf 864793389479493690) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 74774038741000) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641238745) (lf 945863679390810148) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 121506840682645) (lf 9297996761853464100880) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860061) (lf 1117010363385823316) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 990873288056143884) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 7305793452179133595690) (lf 2023615) (lf 2023615))) (node (node (lf 127005338427527) (lf 8855364982673246896156) (lf 127005338427527) (lf 127005338427527)) (node (lf 5839118407) (lf 134153237331980) (lf 5839118407) (lf 5839118407)) (node (lf 6912794663) (lf 1044943972181000204) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 8117540273311982485564) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476787339) (lf 100066497314856) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 837768493180338228) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770998050958) (lf 1099000918181838922) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 828753594659684388) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 1080977171206242382) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 1135012667535818816) (lf 66524279136297) (lf 66524279136297)) (node (lf 8191327264458147414166) (lf 6936777487219280986120) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 1098997064119549988) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319067) (lf 927820694518611984) (lf 1319067) (lf 1319067)) (node (lf 106115557138589) (lf 1117012562409160794) (lf 106115557138589) (lf 106115557138589)) (node (lf 1135028616763637916) (lf 134148203511820) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249018097) (lf 8560136024794692288562) (lf 17249018097) (lf 17249018097))) (node (node (lf 10920940896786378440712) (lf 864790088797028392) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 860231) (lf 122606955348004) (lf 860231) (lf 860231)) (node (lf 8121032745) (lf 134148204101644) (lf 8121032745) (lf 8121032745)) (node (lf 3260741) (lf 909834884116725828) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1098987168515063878) (lf 1138823)) (node (lf 7315218445) (lf 105559559241768) (lf 7315218445) (lf 7315218445)) (node (lf 129206509478091) (lf 1099000915765919782) (lf 129206509478091) (lf 129206509478091)) (node (lf 8389533805) (lf 6567806583544469602324) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706439) (lf 1135002774548742190) (lf 13892706439) (lf 13892706439)) (node (lf 33538661720085) (lf 1080962874132299828) (lf 33538661720085) (lf 33538661720085)) (node (lf 794641) (lf 945830694041518088) (lf 794641) (lf 794641)) (node (lf 16712130743) (lf 93465736462372) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684649324680) (lf 864770297587630096) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 94902964506261946789871642) (lf 9150548943038434689100) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608357357895706) (lf 8117450172732132589576) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 9002839861568947552294) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6509830161) (lf 918820090991149084) (lf 6509830161) (lf 6509830161)) (node (lf 11806492703664705601592) (lf 12818087948) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 882803388063301644) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 8560172056890246201400) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 131948912214056) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132458688581) (lf 1004411580903374904) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194345) (lf 828743702544842772) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 1116992774085738550) (lf 12013723795) (lf 12013723795)) (node (lf 1098981675520925874) (lf 864791190456238134) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327403610195) (lf 747672307484622856) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643491687329514818043960) (lf 101162317971492) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8043618171440365453450) (lf 810727103401459728) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150619963546) (lf 8855401038958056620110) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810525) (lf 1044909887589253128) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 9002983976757023670310) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6778331173) (lf 9297996768450533867548) (lf 6778331173) (lf 6778331173)) (node (lf 1663171) (lf 111063492804620) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1044938474622779404) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 9003056044246666379320) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 89619862126608) (lf 13355835527) (lf 13355835527)) (node (lf 92484965266054652776169490) (lf 837765193840148526) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121509793849541) (lf 107764958199876) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056519836713138) (lf 7969939277134040809492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147990677) (lf 927853684363739212) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418983) (lf 981886979791339578) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045589) (lf 6936723444023752441864) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956185273) (lf 107759387836452) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990879889489084564) (lf 864770299735310352) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389140541) (lf 1135026961187029076) (lf 8389140541) (lf 8389140541)) (node (lf 68725987057693) (lf 91262015537164) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 891806191956049962) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1035927981061849222) (lf 1116978477548601372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118211393151111) (lf 1004403881905946644) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 111057922768908) (lf 15638257831) (lf 15638257831)) (node (lf 3440955) (lf 8560280145480326545468) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13624500363) (lf 10939531304) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 864790090139303988) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510207053) (lf 1099000918718709842) (lf 6510207053) (lf 6510207053)) (node (lf 139104933028021) (lf 945847186716147748) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416376969) (lf 136350381572180) (lf 12416376969) (lf 12416376969)) (node (lf 66524816023593) (lf 1116998268757999680) (lf 66524816023593) (lf 66524816023593)) (node (lf 1777753) (lf 7231952413996934955016) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 127550597431332) (lf 16846315739) (lf 16846315739))) (node (node (lf 1826977) (lf 963849490866536464) (lf 1826977) (lf 1826977)) (node (lf 864795044787683484) (lf 1135043453861691488) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 778327) (lf 882796790993436684) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 891810590002561074) (lf 3219847) (lf 3219847))) (node (node (lf 3959775243) (lf 981883680853491752) (lf 3959775243) (lf 3959775243)) (node (lf 7047012361) (lf 107764957872164) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621465828) (lf 828743699055018004) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162443) (lf 9002956971651933814852) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 9002984000946279481426) (lf 1204363)) (node (lf 7315365901) (lf 112155823800360) (lf 7315365901) (lf 7315365901)) (node (lf 129207314800843) (lf 122606955888682) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 6936777493816350752788) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140957193) (lf 927840490224205876) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593337380) (lf 981883681256456244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 50033618231379) (lf 1098953083653816328) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577781943) (lf 882803388063301668) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 963849490866176016) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 1080976068271931468) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139083) (lf 7748524298456525225992) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 8117414160427787976742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12953329821) (lf 1080949679992406044) (lf 12953329821) (lf 12953329821)) (node (lf 12953559225) (lf 105014769303564) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 882806686598234124) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 8560181064089500958776) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (node (lf 16174817455) (lf 1117010363385823272) (lf 16174817455) (lf 16174817455)) (node (lf 51132458688525) (lf 1004421476508172344) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 8560136008302017871892) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 927843788759089210) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675520925844) (lf 9150503894947532996662) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 51132995624981) (lf 846751500763168776) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554777) (lf 909830483788398628) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85835946946058649289785356) (lf 9150395787665754980368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575931) (lf 9298140911126400680014) (lf 4362575931) (lf 4362575931)) (node (lf 53332555816989) (lf 747678904554258444) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 1098969576329019430) (lf 2105567) (lf 2105567))) (node (node (lf 30239321546759) (lf 9298023790048298139676) (lf 30239321546759) (lf 30239321546759)) (node (lf 97926681115943859833552900) (lf 118760074313740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 909834881834975244) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 7969876248729490063420) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7305658333200028598407) (lf 810737553593761820) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617462112403) (lf 7084369478396991160372) (lf 100617462112403) (lf 100617462112403)) (node (lf 14765629636) (lf 1004418178912763974) (lf 14765629636) (lf 14765629636)) (node (lf 68727597867061) (lf 8560262109091584475156) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237139) (lf 112161125564492) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 7600977398250670227520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 8560036922513145774088) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360888) (lf 108858899480612) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282853224596) (lf 918813494458548240) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723570810909) (lf 1117024657037197396) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718491165) (lf 103358119837708) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 1044928579286925354) (lf 8658067521) (lf 8658067521))) (node (node (lf 57727112241189) (lf 9298140883638609985564) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035941177349128326) (lf 1004413777510744084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 990910671452045324) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 9003056046445689634876) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171471) (lf 810743601377476654) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 918833285667848244) (lf 33538661834789) (lf 33538661834789)) (node (lf 925775) (lf 122610311331932) (lf 925775) (lf 925775)) (node (lf 9298276040563618513076) (lf 91266713174052) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416458901) (lf 131952334995552) (lf 12416458901) (lf 12416458901)) (node (lf 106115288719541) (lf 927853679867445324) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288983) (lf 828737105475076104) (lf 6510288983) (lf 6510288983)) (node (lf 16846119099) (lf 6936741474914936373286) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826971) (lf 1116971880478834704) (lf 1826971) (lf 1826971)) (node (lf 1135011022429913244) (lf 1004393985495842824) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6510321753) (lf 1098969576328445964) (lf 6510321753) (lf 6510321753)) (node (lf 3318163) (lf 1044932977333436466) (lf 3318163) (lf 3318163))) (node (node (lf 129205167055019) (lf 1135006070465789992) (lf 129205167055019) (lf 129205167055019)) (node (lf 7047159877) (lf 122609103093796) (lf 7047159877) (lf 7047159877)) (node (lf 136355549880550) (lf 945837291111481364) (lf 136355549880550) (lf 136355549880550)) (node (lf 3162451) (lf 9002983993249698086980) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 990910672525819992) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 1117004865827602472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8634004080183119200394) (lf 1004410480989077554) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 8560090972305744085012) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 1135006073083625524) (lf 87970662170760) (lf 87970662170760)) (node (lf 103915996995733) (lf 1116991671688233012) (lf 103915996995733) (lf 103915996995733)) (node (lf 120410953375891) (lf 6789068426640514777096) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528306077785) (lf 97863783039012) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 1134986279256391696) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 9298276018015710412876) (lf 138001394393259) (lf 138001394393259)) (node (lf 120410684874907) (lf 9002902895471056437256) (lf 120410684874907) (lf 120410684874907)) (node (lf 1139548161054572732) (lf 7748515307749944885286) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 303139) (lf 7084360458003596869660) (lf 303139) (lf 303139)) (node (lf 17248559289) (lf 105015708942348) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 1044936275599491084) (lf 1990819) (lf 1990819)) (node (lf 3375401) (lf 9002956965054864048184) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 16107700398) (lf 138546787385384) (lf 16107700398) (lf 16107700398)) (node (lf 5167947789) (lf 1004411581171810364) (lf 5167947789) (lf 5167947789)) (node (lf 16846332147) (lf 7748515297854340235284) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836931262867980292) (lf 1135009371618508858) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407855638) (lf 1116992771199860790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133264076869) (lf 945830694041714696) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775325369) (lf 1044938474622779428) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 103914386186389) (lf 819734303461523472) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 9150666037728258162766) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605901) (lf 846758097832804364) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056415) (lf 7231970447087142141994) (lf 2056415) (lf 2056415))) (node (node (lf 88859811120685952419553314) (lf 8855355975473992138780) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026932878448541828) (lf 127556167467020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134155989721284) (lf 107759387836428) (lf 134155989721284) (lf 134155989721284)) (node (lf 3408183) (lf 8560181066288524214332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9731907717) (lf 918823944650850332) (lf 9731907717) (lf 9731907717)) (node (lf 102816619585683) (lf 819754094670823476) (lf 102816619585683) (lf 102816619585683)) (node (lf 113813078204559) (lf 1004418179181199434) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582258228) (lf 1044916484659019796) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12282159251) (lf 981897979403911246) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 8855365002464456196160) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441649815) (lf 6936741458422261956616) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854496202495295672) (lf 1098993765584617508) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 221199) (lf 9150503874056812068880) (lf 221199) (lf 221199)) (node (lf 139101174472891) (lf 1080981565830070358) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053652125) (lf 118753161674764) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657838145) (lf 828760195219259442) (lf 8657838145) (lf 8657838145))) (node (node (lf 31338833158153) (lf 9150666010240467468316) (lf 31338833158153) (lf 31338833158153)) (node (lf 5973270597) (lf 1099000914557960212) (lf 5973270597) (lf 5973270597)) (node (lf 66527500754985) (lf 1044956066809085964) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506497) (lf 891820485607211076) (lf 3506497) (lf 3506497)))) (node (node (node (lf 5301985295) (lf 918829992434565166) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412517) (lf 9298077846437966217268) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583948817) (lf 74769206706184) (lf 7583948817) (lf 7583948817)) (node (lf 1135043461982748852) (lf 846770192460890148) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14564139157) (lf 7084252365015470014480) (lf 14564139157) (lf 14564139157)) (node (lf 136902151184567) (lf 963882476215369804) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 7969840191345168711688) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727329366077) (lf 6936777503711955402790) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1564815) (lf 981863890047156240) (lf 1564815) (lf 1564815)) (node (lf 516151) (lf 1004410478170505224) (lf 516151) (lf 516151)) (node (lf 942183) (lf 891806189405683724) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 7969840217733447778360) (lf 3277077) (lf 3277077))) (node (node (lf 1053937981793255562) (lf 100062001020968) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 729097) (lf 122610311200804) (lf 729097) (lf 729097)) (node (lf 7315742763) (lf 81371108507668) (lf 7315742763) (lf 7315742763)) (node (lf 3391835) (lf 1044942872938086468) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p31225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a41344203834e080a1edc3ad07b50f5e1d683d687a70eb41e943d5875a0f5220fc3af083d10861d78420894f0ec425344e58ae61392273c57309cd0e861c183a0a2871864558452d8ae214b2294c5710a51149e2b885268a5715c4295503f875e40fa897c3ad225d44ae180912aa1e70ec487950d5834e4352834c57320d142160d49084a0ef0e1c83b51418072204a89fc5b90ced44f675284d11d613cbe5488547153d07362ec81cc8f1f046454c41658f1e0592703ce071c1a3cbc2638f26a27704fc0c1478190061e0406151398b7217c42c986768f4320a43d0510981ba442408547c190521f02795c121029938167028f2aa26f089c03381fea26b431440f5133809a44b484951318bae173c36b42318e9e08c40c1512f80aa17641ed46e783521bb4373826aa25b0234044801ea2570e1c34780db05a915e62b5875f0af1428624390a09e3f3c7c25784c9098a38fa894c33922493c7e78f84bd0972390278fce4f09a23faa252c3b10949381e78f8f2109a2381a78fc4c9098a380a702d1291c0a134478f5129897a12e47015127869a44962a49104a22b12f47f6480b825602040c1478d8eb613fc2a491150316202c09c87e30f1944160c89104a247046c37284970a1944860cc8108a23f1bb419543c1806e0f0288ec5730a0d446e2e785f4a233185c30a85a0a22f0e1c06d82d0900b2014413c829104d44562b5818b0a9215e2889c22503f94446116862f047d3746218844b1ba1443e7248ff709623fba886ce5d1ffa12ec80c510b8e661cec38c44a58c9a1292884c573208e43d434a84ea9e57383479584bb1e4d441e71d8fc509763ef2252c0b7094944162b5875f0af2201c1c95103875e18242d0432d870a0cb2880c16702e2042287fc16f02fa042287ec0ad094d43ee87890f4a1f32ffc5fc84ab17f943de39a871ca1eb01240e750f38ae215cc25050f18bae174c3a7425183460942877c193021143b61d880ad094943ae376832ca1131d8c84450e98eca0e82873c3b1094943960cc8110a1c7036c16b50e1875a17341eb50df834a173c0e550dd8706066c1b483a0a1b701e4111432f870a0cba86cc3850dda0cba86bc12102a54356304806f0401434e311861f0b41372e6e58ff307de3f6a6e5c3fb07c6401a21acdcb086a36ec2188de0886b372c21a842f1b7d10d621a8dcb9b9e372c2238db69fc7110c21f842d1fc5434639d87310db9433e06e84e8a19b0e1431f86430661432e0b38171021543260b381710221431e83380c2a18b200c3c050c38c6218bc3a750c18e2e19e23c1c7d50f0542fe2c885930df142f62c4858b0df1411e2ec9046a17702f409c41c78e821cf40e38232a17313fc2bc50b78eae0e4285ac7b10ef942ce84b87610e9d42c61d685750ae60f6a857c6bd0d9e1d3a3d8c82f0f6142b60cc90ab810e027a854d0a903be076473550a99e0a07547524113822616d42d8900282273b3c2d68ed0821f043c0b48112a14f02dc25442bf86fe0afa847c37b211d07360d28055045a0732852c2c3208d428e091811f0839413e2b9904f003e04740c150a1892611ec4aa509f8fae1eb641e87aca13b05b40bf809e8f0f20dc3c3509b8336426606e8110a12f1ba437385a0a12b18043135093834a0732823c1a5208d42462dc86c90be1119e2ba809108cd201e3ef8809100d423e0c88394a11b036c0cd82fd0221422e1c286f5211318543a750878ae20e1437b874e877f00e41df50858c9a02dc13341578c7a1684345867a82ab05540b38156a10716ac0d850818332027a36fc6ed0e9d1b6e36f87330db541fe3b18718a0fb1bf42678662a0f70c740c146ff8dfe198a83cc3f31f1541de34c80e705a941d61f98fa0a0e73e8c75482151b3541c6007800700c1006e00d8007078141be07a80e9030541b62d9803109a20eda835c4bd01460312834c69901ce13a2833c7950eff205c3bf50658d6a1b043a750638dd614a2830c1a71961417e35d86cd0e9d41661d79058a0bb03dc82dc0eb03054166304806f083d02a637a832a814f02a4053818288cf189423347218aea189423543bd87560ef238fc71f0e621c82821c1a90546410a82bc57508cd1fb640187eca0a7089412047ef905e1fba1e1c3ab0785204e1d590528ff303740c147738ee61fe23b7c76f10251fae3b787ea8f670eac1e0479d8f3a20c43d9505590621e72829c5bd07851fd605580d28eef1ddc3fa47a98f5220643c450519ab216ec6b1479b905e1e6a3bcc8190ef1413e07080e5003d413607180df003d412e06c80d7003d412637581230a51411e02a81ce956315c4206846687270dec1c94a11853602ac133467f80e6026233cc67f0b1619e24fcc9f905d60b741748a0093f327e455882df142127e617082ed13f141164bb897309f225ba821c0ab0c86099a820c19301b6044281fc11f0246108281ec16b02e6054a81dc4cb09663e7a81cc3e107f60fdc68c5037a07240dc81d8ec304e23da281cd039050e09bc1418ea0a07709d41458e94a06f40dc81cd03904f60a4474950399d6209dc7b050379d463d6c13f8f84a06b123423b8af696cf1204242846d12cd2d76026805103052d6e5ae84ff09ea2d6a5aecb6709e22d72819c4ad097e3942818d02f2062008c0138d34a06340bc64c802b18f940be0128029005e31fa816c1910721) (ReplayFast.packedGroup 6 0x1f540ca914302a620ec54c81150a1d2a8e23a8a9e952345244d1855f153e2a94548915d091a2a8c11d834f14e5443e01a8047003d2a4654f8a910a5e443c53984fd220946467e68e3509a23eda4d1c9a3153d463e01b83bc93472a448878a73134613f4893518d8c12415a8c5c5d507b1462606d810ca30f16242cc867aa30b1ba410051838ec61c728c0c5b90cf545fe1c9813b0f161f7a8bec0dd09d9097e0e1825f003d453e08b914ea2f7047408f801ea29f0d1c8a751798c8243b28bbc183059a08ca86cc12121b145d62de867aa2e71ccc39d871ca2e31a443a7516f8c8e1d3a8b6c613044145ae0cb90d6a2d31dbc3c951678eee1dd241dc0990a5e14d441d8152a2cb045c19c813aa2a30d448a8514f8dc60c52891c5bd0f651fe62b987f8a2270e4c3838f2f90221f62524c0cd22c927d60f68314907f1e643f4478982f204223bdc6f70a591de606d82d48cff1ff43c2409986661eac54f883f229202641b5836514e606443d487d70f96444c5348239149207b48a78a990437046c3728314827b360c10a8f528133268c54f9123126e3cbc54f87ab229211f4543818b0666026453987a9220a1f7c277877b0f1604f433f4099953e062c3d5883f0ec6086c4fa833306be08dc5348a4900e6045c03c81ed02761e143c487ad0ef2087c0ea8098a247268c54f8f2f2245452654f8a7d890229f241fd10f154a2a7c41f833322914596064801e827b016404b813b027a046405d8a992286458e0b58179021545862e7915f8092424a8aec93722b7123c54f515982f204328abc1590629455630d8632a2a7173c84951518eae0e4a85bd0b701314426091852aa09f17641ec489d829e04841b8489b82e6027a287c6e10a1d1eae8848a9e8f1f04b437b852a84372a7c88987ab0f1e086c53e855f153e0d94534889d11360654884845308ae435411c8a4903da2f9423a8a87010e18648558469082218cc01b85cd0096413c1ec47a783da088210dc7ab0f1e0dac539836514d20ccc54f821903da292410d8489126d086e11c9150843306443af83930fb21e9c10c8445043545462438aa28f1f268c54f8f2f0f1d1ea63af83928f1f1eac4d18a9f224624dc2448a7d03160ccc23e8493150e2a8c3d48a730ebe0e4c3ef878b047a01cc048813b22861e3a3d4c33306be08dc5348a4900e6045c0f6813b0f520862891ca9f06661234551823b224629ca8a7c48d08ea2a8c543914d810e450a8a5c5b90be93cbe2a48a908f572a9479783330f5645265398a9f2247441427e8a908f57448c552833306ba29a454f87ab222544ce0238060a2470de4887ca9f221e444e2478936a21f08ec884c48d154543ee1fe83ff03d1438e3098222a1b7173c87a50b98b7617342fa50b78ef21e22844c7730fcd1436370850ca10705e4088507d88ae114420685649077048c54c4047808a011c0c1400380061dd23d5c23b0f561d5455147ab8dc608d411d8a49154607b4307821b0e0e1eac41d502d8c3211a233fc0730cfe057c09d483f8a8e2a4241ec6190c6520de64c84bd199120d605b864d04d120c6002801101a508c61c48230905f06948844829870e438a411c1a521f520760d2913290333c7c88748178eb642e2405c5ad20f919fe0c3867e901315c4405456d8ada448a401c6e9211120060d2911287030e0486d437b86f642da205c19f2105093e0d1824e872b0dec1ca4221870208821bfc3a708150b061bf82c0838306840e041bf834206fa111c3810445087e1c0821e88130e9c20442bd86fe0af2188c37d062106c60cf81b084a7068c12947e386f640b21c8c37b07210e3e1bd838e871b0dec1c643b787460eda24dc3a909350f2e1d283ca8a1f15b428747e18fc61f823e9c7e30fa51f0e3f187c28f571f8c3d547a58fc61e923c5c8090f151f5640488008ef720243bd47998faa1e623dbc7d50f6d000e40180028f4720643d147bb90521eea408c83710691ffe41b87fe8f9b20dc3e647a7906e1e9a3fec83d0ff91f2e41e87ca8f7b20f43de480d902e20723e3c8170f8d1fce41187f28f8b20c43e2476d905e1db23fbc82f0fed1cbe41f872e8b0b20342c2480f902216123bac80f0b09000e3ba80028ee31dc4001476d8eda000a8a3c45708410c3e1be830e86270df4189431586fa0c52286c56d0a1940d62419034880f0e9c203449d87521272819c4c7206544de0d391368af306442bc511f870a447a1e0c3ab0781418e2b89062a1d30e0c87450f78e7a43da87ac1a521e9433e2b990cea207069c88150eb870a43aa87ec3b121f9437618190dca14b1764852508f8ebe423a0e3c08d038d428e1d790a2a14f1934853506d874641b21dfc3ab077d45162dd87b281530e1405450498aba4122119c389046511ae2ba846a83f7069c0fd41ff834e07fa0fec1a703f914962b8852487770eac1dd4423875e108a20ec3af0839106e1d7841a942306a450844658aea1192231c57508c511a62ba846885a70e1c16942d7870e0b5a16cc38705b112861d884a086630e14198432b870a0caa194c3850651073e0d281ce839706940e541d1834a0742100c1a70401098e0d4826284cf06a413344a9876212a2251c3b1094507260d281c887b30eb41ec44ed8ae613b2275c57309d513a62b984e885a30e1c16842d5870e0b52135c1a904d509960d4826484d3)) (q (ReplayFast.packedGroup 6 0x101424d87fb0fee1e0c40d906b0cc6202c09886fb0ad23ba2202c21509a60f641f48ed4874747443fd42519cbe37f410a8d4883e7037427341bf8ce61c6a0dec699234906ee1518aa2814b1d040ba8b9b014a09dc1388ba3173e06f407f8bbb176e06ec5d991c70a5610149078209178506ee25f85b700662f0c0dd8447101e42241db41bb9786142c104920e814b487c5d181bd17760aac2db8033172606fc90780a5176619040dd84bf176e03fc8eb8b9f17560aec0e985c7008606c40e090550f2506ee1c2838714b6299412581ba814b12cc05281ba837f2eec3a08175080a14ac8e38bb3096648520dec2ab070a0e0c0a592208373144487e403d807a2e9a031c0630f2206c42be857b04a21e740df40638f361ec4901403d8eda2e3c4108b9302f605b401985b717362e3413e80a103e62e5c0318b9f0576074c0d887910f361ec4128857f0c6a18ec0e08bb3007a010c5d5810d070a0e2426b83d921ce164400b820280c7018c26684c709a22eec5db837f178d0316153867880c720845cd81f3172e028413e85b700660e8c5c98385070e0e240318bc7054e296c5328a45049a06d40d887910f3206f2031c821173607cc5cb91f5241e028413e85b700660e8c5c98385070e0e2431c80c5036207ec0fe80630bf62f0c0db843108a22aca0dbc1a1036e06e400141f3814209f40f981bb0b062e7c1538a4f178d160e5c982bb149506ee5c98385070e0e2452d8a65037629120f9c0a104fa16dc01984bb099a131c2688bb317762edc5e3864103e62e7c1bfc2a70d9643020f9cb930576074c0d887910f361ec43f78251049e160c2bf81bf038207cc01e80431756135c1ea84a108b21424288837f175d2a9e0c4917e818b0e141c187970f2a431440680c523ba198a527c0a10b6e00cc1d18b9303420e141c48639218e06c452581b7037206d452781ef03e2000a0ddc1f30b6e00cc1d181a1036a06ec8f94a4b870a0e1c1c48aa703da292a863c0a1218d203e052880ea4431c5c1b9480f8c7612723b6cba3243e2e3a0decb9303420e141c481bd0376203c3b685fb00c6080a05fc0a1017d487e1098bc2a43b0aec179521b8d9619e23f0c7e110591ede12987b7101d2fce1ee8bf2a4331d74356882d0fc20e5290bc75d072948562858a8aa42716242cc8674a42342d41285203837e15fc128482190422e3a8f1c7e923a31e0c0614821904216dc2d88c4e977f164c2c585f4904320845c68bbf174e2e4c01981d3051206c43cb90c523c62ecc05184bb01852efe5cf8385070e0e245e1821304122e8c5cb829903f6005c13146ff897a18dc37f4821a3a22e9c1c38385150e0a6c1368b9300662efc41087990362074c5cf4bbf870e0e14543826d2406162c31a85932086478c5df8bb3178e12e4330869d0be947461f98ba697271d2c39c8b9323a1483e5cb91f5175d48360e585870392482e00287b2a413190487352078146030a902c28b0361480e1c28387240302ac13551ff85c62aea8fec511094147ee3508098a3f3166433b5169a2d217a28fbc385070e0e240e4801104d6164c0e551f5870a0e248f7c60900de080a5c9d1ef172547ce3b687910361419e050827d20cd47c62ec805503a147be1c3838921bd47b601c83bc877f16ec1df51eb89ae47a602583d8a3bb04c48ee51d187120e0c8e8465d8f2a203432e51e782f605b408451e58b760eea8f1c385070e478605b864d04d5477e01b83c2a3bb1bec1ba5135818644d433051db8c860992833c0c320ce102a8ecc02f0186419c0d851d789ae43b2606c4d717c317341ec4b9397c2303410a8b92a3ab13bc08551d38b7a0f028e8c633047d473e2dd91cd80721eca8e5c9ed05c629ba8e4c5bb0781471e32090fca38b1b5c07f86d4a3870e1c1c491c1809207228dfc34b06f545be325916e8e0f1b8c38346a98d0613ec354477d8eda1df406151bd81ba042a8ddc06908a146e60ca8152a36f04b437b8528a36b0204041801ea367047c08e91b180be017400f51af822e1b8c18946878d0e035416051ad8a9e04ea8d5c54f146546a62a1853d16a92cfe2468b3e938f123423a89c6a34f469c7d686a32055469e34f86a71f61469607384eca34704740a640b1816a02c40c151a18a96153429989d6a33f1de406d829f021946762a5854d0a8a27428cdc303021146660908361029925ae8cc898508de25aa8ccc48908e62cea8cbc3850242060a8cac121065d2ca6594847d12ed2cfe23a8b3ea31b07fc30e918c8f531894048846884370cdc0f6821a8dcb025c8224315832207b419b86e502361ea418a87cd0fb1464e84f8220a1b30d9486c515d83221ea28add149130a11e459d5149891e11d44b550bb824243aa552c2dd12812a8e321867a8bf3046429e90ba8bef17dc2c385f895332a6409382629533421454c8264953f181c1004a998c9614a2548c2d10d2609a2543c0ab04c529f607384ea94e703742754a69882a04ac2954937881a24da4d1c127030524de39887350f5714ac0b990568a1f1e2c3e840998132268c54887ab0a1e456c49b8195047629cc19b90d714d1143e4d18a910f562a7c04c915d15462a1c2878aa514fa1d8c30c81952156055438f863308ae00d441dc5b90f65143e54f8a7d22ba2a8c54380870f56186482b840513462a4454f8099047629cc0c887a90fbe) (ReplayFast.packedGroup 6 0x2c9e5938b5108fa25d2827d1cb14b540462b9857121e6128c2c580090f6537961cb830a901f0f9c4074bd7812e116c316896896ef15cc2ba8bd6901f203c5bb4d33a4160f5265ec2c3061532ce0b7817d23a9203e4078bbb17ea085462d4c7d814612c40614c79897a198263bc0fb0aed31ae25c8c5696ef10045bb4c678ae615d41e94b778ae615d45c0912f16ed203e2b98575101d31160eb81e316ed305e07d8b74966f2cdc138828318392cde6158277183510be5918547166d0ea6259842f07512f8e1f583e118992ec65cc8bad17611dde13383308dcb31942858c6c87731ddc37283b9175a2cd61078be6965f150c472c54f16911dde3728c048df7125c59246e587722eb432ec215040e305a2e1cbbb17e912661fe8bb287730ee42bb84990b8631141088c048b87226c6368bb318ce060439b857302de1d142b8814b0eea31ec31b85650df63014103865d0b8603fc07d86d518e62e2404f84af0dc919762d3833304da0a9461d8be30d4219723bac14b0ae22e6a2e1cc3b17661cdc3a28c7b0dae1a841458098893308545fb82150aee226c5d987490e6e18cc24c8bb317ea2eec2008b74893318b42fe83a70b4a15cc2b885750b86116c1e48b2f11ca2cd43bb877509322fe2633c02300562dd45dd83e717e9318e07f8bea981303fc6214be382fa1d14136840b03c2075c0f18c11185630245bd829f0092089416a81c897af2f8c8978bf4970706443af8395100e15e2586c3e717650ee61dc857797660f9c5ea8bbb08022dca1dcc3b9161a2e0c5eb857718631cdc3a28c788aef226c39b87450ae21b5461885770a1612ac5a6457798de13042bb8b52986315c463a8c69096a318a5ebcb0d07722e0c44d8c310ae615c45eb8c7518de12ac6354bd797661a7c63484b517ad30c634e911c97072ecc6338c7717061a8434f8c3101fe318263bc7370e8a47125c1cc671136317c25a818102de15d45c18c6116a603f404f8b289707226c2778b8298d7142c5a484f91681303e2b98575181e44bc62e4c638a162d325eec0ab04d12c366318453113631ac5d987490e6e15cc2b88c77087218cc3168b13161a125c58243b997660ee45ee8c7c9957085463b4c7d87e631f264bc5710a7a15245884c7d98a2315610a8bf097bb114c8a04bd78a1606040b785710aea2c8c5a4857708b611f462c8c7d12e12e0e0c0857302de317c6308c63095615dc5a184d518aa2eec04f8c9717050ee641b818102de05dc2b88bdd17ae053c5ec850b0772272c2598bd323a62dcc04f809712050ee65eb8bdd106e2f64285873f00e632ac22983b8995720dc5ec818102de15c4259854917a625fc2de83c1013d327632180ab054609a264bc09712e5323626a8577168531f65dd809e98f303fc36b911c98031bf45a74bc7978243fc5e1c6cb22392f062de91cc977715cc2ba880a969711ec5a54bb397662f024e8c57113a22d3c29b8b54976731e410a8c00975f052c2b14bad8ae215d45d5c06f0c12108a5d1c64304d12e7e2278b9697371c5c2b24b978ae215d420e841b000e16241e14b958ae615c440d4b8d862e0dba559c71d054e1c62551c6430cf9293e03f916c949701fc30991928007028c31b8002948b1d2439b863291a73cbc382489b8ae615c440f48378c8243ca40fc0ad0945206e1d890a6902f0a540d8480f975a44bc5ca480b80960f52402c9d10ff714d44e547f78dee04b419747ef8eae1b84889479d80aa413a2b5c56b0a8e195440b88050d591e661b190ea8eff1d9c36e46df8ec61b7a3bec0a10c720a0406190b504a51dce0b3889a8dff1f341894663840e339231dc63b04fe0a0464c463b993a0a54659460d8b3208022fdc45b12c5177e18b90d48b0b067c1dd45838ece1b5421bc7430c650ee624a852f0a4a142c21b8b008753142c58042518c1210820cfc03700720ecc2de83b90b76067c12884bd075234cc41b8215192d12761f38d1e880b089484943a984a212f4200840484a30ea4128449b820a03cc0c144098ac2048c2b443a3885a10220cfc3a3033e0ea620083a8879301942fe85fa875332ac64c821518f9067e2c585890b46161c0108009000e0014051863b0c6e10040cf8cc718fe1bfc65b83a90ff61fdc3c1881b079209b41408cb304d20c5c1078cb08793331c31b906b0cc6202c09886fb0ad2330a1d4c3a909361274269850907b2108465d8cbd0b8601942fe843911a60f24001419f8c6e028c1d4819f052a160c64a85df09361274269850907b210846458c8d0b8617f42858585192220343bf866320d61bec09885668bbf0a540cf87fb0ee61fdc3cc881b0816198c33085df0c1a16122c1c2950c6e160c3fd87f70f32206c20585e70cc1160e10a86370146126c24e84d30a120f642108d1d1a4201941e485828dff0a4c37f8133103e4314835476d8dda1c6a31dc63b0802325a31dc63b080234ca31dc401042a33222fdc43908110e8e12883a3080b40ac77882151bc90e8e05185890b0e00840048005080a3bbc6978de3052a0e8c31b80a30042001c002849b093a134c28483d90842402c808804100ca160a202c6370146162c2d18587080a414464985fb0936134c1ec863587d2371a2fdc2950745160e14a819f01460ea43be4405842a1014136828105263a7475f8269062e15ee1078e8c880b085466286370146))) (q (q (ReplayFast.packedGroup 6 0x253a981ccc107d23b4a471c8e308ea12044684f959bf200ac6a24f8b9f2a3e841f08f8aa52f1d2c3a480af252d4c0603592f0a5ff1d741c852fd8cf61c6297dc5d107b510ce2198e46a5f337fc1408e9ea5ef190c13352f5810e1192979c27f1c4149ae3ae926aa5e3180c10152dd8ba20f4a7b0c58725e123e613c8f6091eb3e1471282811eb523ce47988f511f123ce28188f295c32b8427d92dc91eb13dc47a48f389f623ca978c5890c4d238e46c846d11c54bbe2ab854316214bb63418a5ca5b71d2c39e87490e6a4b6a730c601083d244e73092ed122541ee3a5874925ae4ac483d52ed88de2442975c005000e024a974c91908ea244a973c0b30632098a972c04f07ad4b8e30181fea5c328f427b8a36a4c7494c93152df80d6060a96ec4f315c92b86574850115c14b6e87881d096cb140c27b8b64a58f412c963801e8a1f167c253430f8a1e0c3a56ec17105a92b5e56e848108ea2b5a56ecadd08da2b6296cc00f07ad15ae0c7856aa5af180c0fe52d58e7a1cd438d52d383520b62968c1b50d0d4b3e2e485f2a59b004c1eb52cb8212032c06891b4a59318ec1f48df4a58f032c08452b585f24ad2962c5930b32189a961c2d505a6038c84952c18656480c19652bf825207fa95ec1a503520b4a95dc73d0e6a0db438d51d58c42475295cc2a50e354ade39a874301ba141436a864109d1496e172925aa56b09643bc4e9b85263b9a392c2811d351ace320867a8d5f1acc39286aea2cb01d48b252b38246053a519c18b11fd196632c8657146540e6275903909c94ac603381fe963f2c7c32c8a7e95fb120423a8afca55f196c04c52ad8cae19544f652ab862e07f2954c0170022024a951c25520ed48ee07382d89cc3122491d4e1b85fe1b5a4c1ce611c364a8c778463b8c76260a953c35b04d60aca952c04b08c94a8e14082951d394a861ee8ecca53f0d7c1b482688af3153c1a88578a07303842534e1b9cc237f26face1b1be9372e6e59038a53b408c1f2900aa53700cc1db529988ee2b7294bc0b3030546962c7858d23494a560968125094d4a4e07382d6a52316f422a528f806606c2946cf571e960f847a7528b9bc636fc1f08dc8a5130d9438e526581664992943c18906a20dea3ffc7ff0fb14a1605884a699d71b4c2fb463b8c7632b413e8cea8a57499c2955283862e0aca0dfc73d0e6a06fa940c0bd0f1949fe18b8374a4fb24ec1708928a4f7246c489927988f6246293bc051039d49d61fa8cb4a48f0c242fb4ed9850237aa74cd2471dc537d676c8df505023a62939c83505b149c692383e51da949be2ac8718a4db04b41984aed80aa424a56fcadf08ea2bb2164c0510591260e31d8cc892d325a44c1846f12b949ae1c892698fc21ac22b5c6850ad540e669490391a19499e096812306ed137e02984df07b1499618c82688d5b1d4c32b86ac85930b240e7525fa4be499465c83df197549961f683f91d89498e08380ef09d5498666483e31db1497e6608ec907c63b4a403c31d04011d7e05582668af315e4403875ea4bb1a84813525b8d0a1ac292cc04b21c1404e80190130866379a92bc0af04cd49560ca814ca4a7012c1eb5251a1aa1142129c6390142094a509ca1306b22632927c00f03fd480e03581fe9043047405c425f8352097a052c821014915ae3a9856aa0cf00bc83351ad831646b28cfc2f9233d208e8e18822a35f02cc901506b805e41aa36fc3850dbd46a629b91a8a337066c8cd4c978aa6325a8a8c347235d1f8e0c491508ebf1d7c3f1524d810e40b286ec76521b941262b890489817203c605524b912e11d444c524987ce0fcc762524787fa0f9c76952458352069c921c37106f249060908330a47f39e46f484d11cd548f6005800d223148ee50a847d143548e62888420a46f029c06952358822022c2324a7d8d3229f2919c5b90d8e446a918c5c90b961d3a917c643053a19ea90ec1d304e24872202c5cf080948b62dd91de8ad713fc2b550058d0a0afa4bfc1230a5125964b2848f08f22cca4b2c97f08ea2592691c289051a332268bcd2308020f9c68b4d23a00a0fa4691522b80a60f5268ccd1907ea0fa47ed4d199a320f74686522982e205a40a75225a44a48a423c8491167148a6912896708ee260a913c60108454896247848d08ea25a2911c55b094d48862e883d696cf013c0c1495596ce25544ad847915ed2556247847512a9487e90f848f091a12044ae521fa43e260c241895aa43f12442428b16a42b11e456e4ab988f22ae27bccf791c3a09dc6fc4f79851e09e474d4f71832a020c0c14e4b9ee2392c90a83e71a21392e7258f7187ea487a725d2151a0d386e70d827f04fa392a70dce1b052a3dc2730ce611ef20a5470f4e6184fe09f4730521f88020fa47ee521587e60f7468d40a5814a2e9a907d0f116ba073a901c17702ea47ce8b78268a3bb15d40438182a3af295403c8984a3ab18742d051d180da146421049a38ec21b52404c199101246c42b889a2a397065485551c5832e0e828d2d04b0211274e183810c9387270c23d89d2a2ff062c09c5165831245928b6c29505022fa2889c29d04cd43ce13e8bfca18f0bf408650b58c8619da853cbc10aed2e665d682091731201640289cca113089418b915f0b2207f2835c2890361415682a8be9051e307282ac27d04f22fb2828c3971979) (ReplayFast.packedGroup 6 0x3a026becd7d041235629a1c1e70f421f6a6bdd35b1af54cfe99f820f042a3a3299fd3430412361a7f3ceef267e378a6e7cdcf085a10fc7f34dcf9b7e109c6e753818ab211441d792270032434a9adc217041a084c6a84d7ba6b6355c1048d7aa6b708549c050359e363b040eb8fd496734d6c81a8b3908ea2be29b9c04b24414dbe40c8f1f098e12b472953619f923c540eb8ebaa6b740d459c8b168907120c51d534f87ba0fcc7df4b39a06a12042368b38a683174422e9252a64b01247cf52cb8a8215345a4523d80da147c0974d81a47a36049b7820b1aba12e46b34d81842208146c084b91b154ae66a7820b1cc948f69b98205042235f28b2d16526b638028b2c4b909a237da7a9cfd71e3a075c7614a0ba002075c793498d9ade35640eb8dbc837f06fc980898d21c904f609e8f5293c74e2479e498da60206fc10d81990215086e39e873505524ae20dfd3610c5e06fc98a819d0c36186430b874326020664984809f264a020c972917d1f3e0ec4657934f259506fe07f877313c64d8430d81990c5e0b6c559852f05f24e3c875932521ba13bc30c873d0e6a263410d8333037e1c6c9a0866b247a1eca10dd3390a5e282c0c48b83071a45943eb85590f96086a505ca0f08ea282a4f1c36d24a9086e50289e3043628e28b2d105071a1f7c3c5933914364594502498d931a4ce699c8f0a931b26545c1898ca7230b944fe4b458a0213ec5a2537da6fa4d8e17182ef157d335666a936303c60754798538f8ba6072a9c6cf0319da0754751527d8e961d0c8be850724fa14543fc538b8d4e28c29c4ce7d041e35529a0c09f21564e24725533999064d0499c9346a713020c9105387842236224fdca1f14120b944fd5385845208fa66cccd91d5e4e146634cd9a70e4e140e98cd8a70f33dc0ea8f0ca70b077c0ec8e769e7b3abc6d082071e794d0610a9340a70734a466981d7198143ae39e873521d54e0610782171cfd4ce61079364a1d7180c96b8363267243aa641d38119054d060ea9340827b04f4744820f1abd4e061078215196136de2158445087a36da7a9cf531bb6081c7724f0b9e163ccc77781d51a5d3c2e7858cc703ae3362785c1e31e154dfe98090e4a6fb2bbc1738aaea6f7283c4ff82e514794de62f385e516ad4dde25884c32031394626484c1095e39429bac4c919414dce740820b1ab14dc610882051ad13d066d58ebb040e3d029b7ce911d0212e47434cd599aa330c0eb8d2ca6c343749b0536d9ac607546b949938a62264a0cec19d06d243a29b5c1df03aa3c3a9b4c1d91cf14d869b0823ea6cf32040eb8c92a6cb358c0ee8d4ea6c73ba40ee8e72a6c302148404f0b9cee07747774e29807e01047364cd79c4e38c425c8e28999b0adc16182b4995f3c2c6668cc5195e076c65a4ccd999a07840e98cd6999b333467a4f0b9e1607940ec81df1ce93c2e7858e6703ba3ab2785c1e303aa3c2a690c427087a34829afc5af0b523bba9aec5ab0b6216dc7ff4f9f8ba6424a693c5d3045a424a666c1d71999342e68584d109763e7a685cf93097a3e22656cf0d04123bd2652cd0b1942329425c8cac9a17342c26884bb1a4d342e68a84bd1a154d6e25d8ede99c7338c0eb8ccaa6b34d646808cb703ae333a9acd3591d7e0774734535983aa078c78c53579d8e37cc25e8ed0a6ab19bc2fa4cf199e23aa40ea8f06a2fb45f4283534b8c4a4d2a9a8c67326a14d4e39e87350e3606fc9a8c66b22314cae19c932aa69f21b4437887309fe21b4437886b10a644a443452e1a5c24d3627d850314694d2e86e823e963b179c2f28b1ca69339141fa8ca8a68f4d1c0ee81e31cc94d1e74681d51df54c6698c8ce107e6338a98cc40126314d169a28d0107e633ea9a2c40107ea3ee2641cc83041231fa9a1c62d1ac54d061048d68a67f081c7ab4663992a198c66353178c0607f498b85a0827b082409e52bf8e6a1d0c95f533d9d9e3d2c1028fbaa677412c08848ef91de23b427c88e8a66712b42628d26a61706a4985527da1fa49f49995339853a1c6a99bc64d24f94cd62d881b0a6670ab438b82b2a66316bc089532f8ce616fa559c73d0e6a2aca996c53716014b2e0cc809f26024b2a992c73d013e1dcc04092e326494cae08b8aa6a653141c86453278212043c06e8506a64b0d8c19753239f5a08547564f8787e60f9c7c353219b5e085475f4f459b623d141038ec0a61f1d74987839495870d0c561531f8e961d2498ec0b109454a163a5874925094a6672884b91c852b7e56f848d25314c6e33782b6a6330fd47a4531786c6097487553158e6a1d0c989c66f0dad4afe33786d8a1d7447c95f90eaa60305a40bc809ea52f4a5c1354b3f84d60ad256ac33515a9254e59f8b6b08ee2cea3e9c7bf12a51f0e0b8817900e2412a37fc6ff2009080e3a587490c06080c980806703051cbe1be868505c2092439787c30fa60c4e802815d82ba0c4a7f1c2b30b1609aa21acfe308694c4623a892ca61f1f8435749438fc21ab247fc835037923f602181c08f7f23f447f834712851bfe37f87be95930d2c1a08ac891fb0cec1a888fca61b11cc59c4f5b9c4a3d6c13e8ea2a6174a5c00f527d816e129a552caa524fa2542552caa505d60b944934aa5954a0262984c0cf21dd2b7612a8add06594c1e34282e524d54c161e7805692db11d44b65215a42a)) (q (ReplayFast.packedGroup 6 0xc4a33fc78101224e222fcc53d0bf219fc2b646238712188c3a753df85560a9c08653dd8b9a0f4a9e4c12b27914f6e0c9810aa5ff12444b94f2f8e0a3cbc97f53bfa77e11a29ecc12d0dee0cb29ebc30903360e829eac5cd23d14f4e2dc8632a7a3163c2cf8674a79f16f41dd53cd8b7a1ecc00585a0a79716e433a53c9824e007a9e3c619259d4f160b9845f0a594f0e27384e502f21d0c23453c186da158a9dfc17909d94ef60b9852c8ef704b43bd53bb8dde1bcc2d053b98c32415a9dbc08708d14ed61128780a76718649d8c7670c654ebe30c8f96a75b00dc37f53ab88be4b92902c1e124094ea610e8240a74f004487353a5806e01829d1c1e120d502b6056801ea743145425384a30d2229ca9cfc505262d4e7696b91ef20ad4e6e333866d23a94e661c3868f0e9d09460378250a71301549c4539786da1c7a9cac5ed0bd616829c9c68d0dad2d765ae81d09d2f3a5c14a827f1c314e262ec83d6a70b1a542754a9f863e2a7a74bcdf305023a5a9afc5910b1217d29add16f04c94abe32a92aea6ab1924322874e960f1a443a7864909d92bfe26584d11bf52bd65848a770cae2c1a1e3caf5078e2bfa9a8c5cf039d4d2e31f863d0e9d4d0615386c9218104ee0c3835900e604ea871c6ed066130de03f90e2986b30dc61a8182a67f1a2c34485a0a4ab1da418291c6a45b0c1c2fb51cb860220a28e3c36723893b663b08718814b1d8c30c91cb014a157c31991c908ad305669a82811aa52e3e76c8e7a814b18643b18633032a021c92691cb075a186482b85750ec617348f480a5182a2e3c2dc85f50d1a419440190b30dd600642104c15a0de46cc2cd903e971f06548e38b8f029e305438c51c7a4aa1c6c60ac6e9207d2e3e38781430e9e138c0c140a5a45a1d048fa8b8f014a1c6438d814b007a471c10a8c14a38f081c01e40a5a3ea05ec0ba87470b7217d436386c909d2471c2ae80a5029d471e8e3810c971f2f945c7820f180502960528215265f081c60a4fa58cce268a7aecf5d1f4a09fc75453178d1a13aa98ac36123294c2e1e992dd257717543a752b58b12166495d46598cb24ad297ed0cb029d4b3682486eb22f21c6295fc0cd01920e248968183023e292295dc6e925f94ad604c8a310cb6290a4f9c5e113e54a760d28232a527435411952858b0e1eca027c04f07a92b161a0834b158949f606d8108a4e7161c934cf4508c5467e32084a0a2ef0d2419b8a64a177165c96650798466090a7cbc061008a012c2344f8787a63d161ec804f20ad1bfe0258060857f49a41ca415b86ce0c0c8e2415982b6056437f415d8fb61f5c3e087cb02ba0afa5a2c73d0e6218ca576c0e714fa41a43c0927295c317b42f590969497003c210480f94964572063c80f176503062db84bb01464762000c0c70002030255bc5cd0be52aae51c8a3f0a8626524c9c549132527ee7c38f8f07ba3e5a479c5b726bd230634992b48f6f1a6494947818bb22bb2335c365217511b60d187b68763028c3c0421b871245da0dfc73d0e6a1724985871a833b086c3a5873d0e921d0c1d892bf033a430c2fb419d88da0eac0df874904360ec40cc88c1033a1d2c04d89fb26e60f042c7935b014e41bc8d8806b1e8911b60df821b0762066446092bf033a1d0c23689fb08ae11449b9855914e6489c037866b11e604f2460c73d0e6a1d0c3bc80db233e0434151871a88db06fc02e821b07624afc0ce87431a4e20a44fd937308da2302479d2e115c24d8c17182ef09fa2aea236c59d08da120456b9363144d23063a18a7311822aac00c92bf11e64cbc59c86170c364c5c5a24aab9672186c9718b4493f7189430c823e918341e47d0459d93f623042ce8ada91830b8c1778ab68cd719ac9a5485f83124c3a1d8c1bf013a026c10d874301fa0174693882907621724317935b0be516761738aaa87631d0c10d81bf013a0174693882901fa026c9ad83c1043606fc04d809d0e860174693882901fa1d2c3a480f10306017c0ce873d0e6a0ec495d87190b3a01b409584510ac519ae7c3933e87634c5433583b108ae11449a0927c87634c54283866b0e961d24078818309de1cf439a874326aa186494e93731b6e13b493e83b1250a1c749a881230666217c46b88c1224a23529aac23f0c4a2ce22cec73d0e6a1672985c67326a9167638d82b306c64a5c2ce930aa7033e1c1f88f8e9e0f3e8475481d71e0d4d6e2c58673056e0acc1b192969b9f373c0f081db1ce1373e77181d31e5936de6db8dcea6973e647d683e11f214cfe6cf820f1e754c7e98f843d088a365a98fcf91087e368294ec619075e398400c9350a1d7085473e4f4d824646e2739c1db03c239ca787cf0f03ae3ac2784cf091f4e075c755421b8e7a086c30d90eb0c2e06fc30c92530e961d243a1810721863d1609e8b4587fa0f9494e8ed504123d32559cd7b1e89086e9a58ab3037e086c339866b21ba0f0411f93811671086e0df93730e7a1cd43a1871b06d2086c083830714e606fc4779373270a04f44a983e507fa2d1499f900a91df17242dd85f284371cf439a871b06d208fc39e87350e360a641b492bb037e2acc10d87430c4602749c2810701de0c1c93185f7265e04f43a58749010a060c98f88f311dd4c7e39e87430ac64c7c327938091df202428a936f11dd121e243847111c135f66be8215041e) (q (ReplayFast.packedGroup 6 0x6a40d38363223d52a62aa88828c3f187c11954a7801a066406691b5013d52963468a7301ba066c11d83092136043401a86fea947003457090c2a8cb1cec399835b28ca0cb2a50c6251cc1527e26b879ca93b1cfc8cb549b844a08faa4cc6b70d861d3aa4bc79d28e35114414546d8c364f8aa30c7430e6a1b522edc68b0bb54dbe247892e90333c7c40c936f28e14dc60b5817306e20542469c75711a60e3a478c8e911e213cc47648e989fa13dc47453139a320fc49895361801a1bc437a9394a6270ffc1f28d069fdb13142578feca5eb130425f84ab1fdd459e29e85550a922da27dcc4f726c1253e0c58189030e253a471c1a9034e1bdc19848d181220c24043823c8b2b14b429386eb0ad1163600681790116023c08880ad0219101e2038cfb07de3ee2203c3e307c234021d7c309047d0eb61848244875732b47334015a2ce101a006c8e3002a00341d683af0756018497a88d08757163447185950be60eac1d68e4a91c751b4a3088e291a30eac1d78db708a22342809c7612625198e64186628f8b1f143c94fe98ed21d9c1214dd18d1e0b5a6e0c35d238923768098dd11fd210e46e048d986720e4a468c8d911ba2342709d3712571237623d88dc9c1f37ac707827f1c2552561ae947aa9270e5c5595491a53e43a2968c2df25a1523e2588feca91b12ac71f548b86a22a9aa44c193029a521e0b8810ca90b4344198548387fa3f72382c6e10eae1c12a40c23900c151fe0bb874ea8fb085475d528f8b6e4a3a169c68f05a551ee0908328a00f0f741f99006a8f30f74769547785220a3c72d4f2d9e5a0754771547583c6077473854738e761cc436c48fd8b8e23f2a38ce5b0976405aa37c73b0e354dbe277936ea8db0eb41d7945ca8d74ffc9fe54698596073aa33c6571d854db61b5939ca6cb4d940f1936c8e0f183c383546582ce0e82a31c19706d643a2a30c3ab075e1142a2fd0151fe212e4810545d8c32118a390c0910e41435e0c980cf02a1418e0c990d69a4f2e8c41a80b320c5038e17f868f070e0b54169817d01c6349c3a7545b86024622941d283056d51660c99196a567064c95954578aaa26f2a2ad453147a140451654538a0613f45185223a446053a4e9c0dd0a0a274aa28c009000e050c097544fa82a20d48954aab95560a449fe4aab9556380413d8dec955709e41498ea09327264c555544d8e9e1474a02544b8ce21b6aa24c5031519499e9338321217d511e16b94458baa1a648f4544385fa445aa20d06f029d272e299854d0a8a272aa1fc06d084550f62ea868d23d14dce23a8a9c9d2f18649b94d7d9d2e35f270ece5b1bf209fc70e543b8ec21b72a1cc5110ac947e62c491f8a86f28a423e8a3aa86b02dc83454338ec219f2320c641094d4d7603380690c153b3e3a187350db923ce9ae88f31d9e169476654318cce19b42d0542f9dc61a84773525da4ba408a9f3c76927cd46468c8942da85a38cc2628e3aa85b131c2648fbc81130e24044806d030528de27f84f1146d1db63b2876ca85739242608e42a85350a472c84c51cc550a626384d1204d509e303832ca84b175434683daa7cb4f946f193e5087a36f2a11c68d09d1508672284c92001507e6fe82791d3950762398a26a8373ab434f8eb0a833243c172890aa5f7186497d45858b0a0ef2a0bc0872771505606e868d0a0a13a2a09c5cf281d50462af845694af0b9c52b540f81b649da91dc699247535f66be8ed0a81b066c93e540b8a3204baa04c5ed267d501e037860903fd50169aa84a68bdf164c2c585eea80716f433e54018a22129a9ffc27f05220a5470b53fda7fa09f41478f68a7fb38ec13b8e228cb309b432c51cb8d1e472a9ebc4f50d610f3e30c83cf08d14e763b493d691ff23fc83b4c7183f6022c9ce4bfb8b12166433e4bb7976e31c410a8bfa94d729ac19b8a74a7f700c48f153f99b860f746dc51718ae645c29fbd16f04d54fd681b8098a26b18dc0519134a7e708ac849513b814e034c076913aa7e30c6413540ad806a02b2553c7570232150c55353ef979645b460353ed8b0e164c33e53eb839607242c8924e82b30d040ac53978abe4e5a96fc1fb00ce4b7a9f3c2ff0d1e1b72685c5130941335e6858cd6a55b4ab44fb4b1fa7ce379c21e8dc095eb2bd49578b1ea7d34cdc0de4dbf8bc6079a221c443088236fa9f3c43f088a400a9f2c43f088a3ffa9f1c743264a0b5a94ecfb907ce3eca802cd65040a36227b6d3d1055d10ee21e843a9e97085c6aa450f816a143c8bd4d7d9d2e3db413e8e488b5f16bc2d485b320552c7658e8a1f0bc22872655c445087a36e2627c5970b1e17c25ffc5910b1217ba5f7c1a725392ef634782d4974f45ec0a647cf9afa3d2c76782071b7d1f065f78ba7042a313a3dcc385070e0a6c131443b887e10ec6f0472f8d8e452a356c035246e0504837462b81b60e1c3a7882905b20be419391ae8c2326e4584854f1605058e0b18bfe86f71b1c28343138ae615d49ee43118b9e17ca15ec493144d058e6558bbc824f049c05c415d872e3a520acc2e104921b8c3a9865706261ee441982970e0605643e782090621056632b86e30ea60924170831310661c0c34288250d5617743dc86ad052e05740ac837b0f820af480281d702c61cbc308862b0a0628ec50793e18ed618ca0acc2e104920562189c7bd0f96) (ReplayFast.packedGroup 6 0x163c2cb878b03ae3d0c9ce85f08f170e4c43343478352069c0ae911f036e0d1c42e81650f0f43741be4785834e4e1c7474347834e0d0c55941b78352069c0ae911f036e2aca0aec1650f0a0d1c0d481a7069e0d640ae947b10b91e161a381a9034e23340b28337069a22fca3d88608eab01dc384c21d04791c1e06d82d88e0b152c2a388d48adb06a40d2838f22ba0b6c2b6886e8e073bf41098e648c1f3bdc73482091e3505a60b483a0868f069c1a38ab2872706a40d29442868f183c1c983468c1f01dc0d481a5034e525419583290e7605c470982d90c1e21d40da88b08c1f01dc3078359036a21621c9d39d07251b8e42d80731095183e0d481a706b20d14434949510a515be0cd90e88adb0b8c88b88aa890f373c78343b583b239c21c9c1a9060643747b6437d86fa0cf41a9885a86fb224c1a18856868f0d1c4498345113d0d1e1aa833d117d04e606e939e817b37fc1398e9e80ef01dc09c8239017a0d1c427847510990d5e1b690d6868f01dc05e848f08f22382126d0e306dd092e07e813c83df1d8c3194139827201dc05e81ef11ae233c23d88da83df01dc05e81ef11ce11bc47b41ef80ee02f424341398272092c03b80bd049a07bc427424d80ee02f4249847f11c1092e03b8139017a2144473847d11ed07be23d884c827301dc1c48235010a2fbc3a481ef11c6093409c824b034e0dd45594139866604e42ad8f4c849706542ad824a860b3c347d681d71d5d09360f7855900ee02145f7819d11c61cf43a48735046a0e2438e836f032a092e0919441013d07c60d481a7248107be00c859b00ee02f421184510b1e002c3d94139866604e40db885d068622ca0dbc337069a216a0d7c1a70cc505764668345116504e60d481a706520cac0b9873d17dd04c69b2936718fd046e6b68d5503aa321206ac1d31e7902f6048862517dd01de03b887f0b1e069c00583c30f9e0ed444140778b1e069c005807707e21ecc3e74077911202f442a813100ee21f48828537091a123c23a8887111621148a68880817b02f444481b7091e11d442280a5110102f605e815d00ee035444388e30ab60dc406792b281ab223c06a853b11050356447807710fa1d5c09881ef07261f6440887df0faa02f40ae87051112441408d887b06c2035443b411b911e046c28684af110502f6447815d00ee21541ba88e300ee21f409888870232150c0f7859f003a069c44184a70fc606bc3f787df0fb2083c10a878b10223a1c09c84bd017907be03b887d032222220dbc077047d06be098807710fa1d5c553888711c621eca54932a82cb069c559415d834e2acc098c07710fa0cdc1a7834910f6223ca55887681ab196c44140bd8a861c1203bc1a9034a01dca21887880ef066c06a8077017a21ec0d281310612059443b90dd035a223c42a86e3022e07bc8a8914f03e2211403981af0f1620e40db888b10c6057415d8d4f041252a438441f1817a21ec0b2887721ba223c0988309035a21540f791510b1e06942cb81a70476218c445860f1e7a17cc15d85e51e6507be05e887b02620c240b28877035a215408b90dd111e1b8c06a80770fa21f2c3c58833035e211411d888b036f1d543078702835f01cc8d6888882cb04c418480bd060a21ea098c19b0262059443141ad8352033c1b382ac82cb22340d382e702ba222c62785e31d5a3cec1048fac82bb02f443d8841035206940d3876b04760e84422815d10ee0d9c42a80731ada35e46c68d5503e207bc126824b035e06b40db415d84920592098c0d5017a21ec0d4830310ee218c12481ab02b9035605e887b01aa0cf443b40d586060ccc05e887b0352035443b82af21ba223c1a3885524aa4f4206ac0bd10f60cfc1a0885528c6223a03bc1a90ca201dc19980d5206e0abc43b40d581aa0c0c43b40d580ee02f419e887a80ef035443b8077111e195c446813101aa21dc03b888f0cae223405e887b035206941698879060b0924431816583520b7c0d58e928263218c0d580bd10f606a417f88790492057203bc07710aa518c1b580d510ee06a40d28863026209fc9ff8eff03aa03ec6734131817a21ec0d48e9504920bf443c40d580ee215432881a906ce0c0c157407781aa223403b888f017a21ec0d481a521ba21dc098911710f20b841248e930356218a098c077111e437443b80bd10f60bf443c8863049206ac0d4815c81ab01dc44786510352035443b8131052a0a0414683091d2504c63288077111e035443b8131017a21ec0d4801d034a002c0698309239621e41248ded0516385206ac1a9060a0da4157407786ae02f443d81170ca206a418488830aaa196c43b82b3017638343c287870f161ff441c8707111608ec4228077110a01ee28294a480ef061c2aa81a5239621e408b837d0ade03542b6888702ca01dc03d888122862224244887e8e0f1d543834e0da2fe22221abc88d0caa220a05ec1a9034e02f41ad832902ce0cac3988303074102f60d481a7292a21542cf858f10ee02f488f83290656223c0b3873106ae0e847068e230cfa06a49fe8ec29c47223c706885510ee0d5c2cf858f034a03ec9ce867710c6341678e8ec303aa3412706c8770cae0c2444640bd86be223c43b81a9034e525442a859f003a163c00588830cfa034c05e865b072e06a471181a51c1a445c43c82bb1c61238e09688e2a957))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c09dc1a5034e1ff40d281a701aa01fe10482151ad1002e03b821d035206940d3807f222e057411e813b036a002c0d7949503d2211c42b80731a9e35a41048d7483d306ac0f441af912606ac10c400b8026002c186821900c21f5209dc0770026002c44881ab027622840f68061102104ee03b884900f2056c0d481a711c652541af88a910b222c40d7818700e604642a18059216e04ea0f4c077034a06d416f8e6682bb05740d581a9034a01fc88b81e905d20b7c451823b115a1234455415d8352069403f911700ee069c44881b502ba225411d88330fa21ff66a787fd1ced20ce2c785970be501fe0d381a902b60e5c03b821d047a08fc03f836f06f2438c0bb86ed070a163c2cb88330c5e42bc2fa483382b60e5c03b821d047a08fc03f837906de069c0d490e30ec6165c41e86330ee61d0c083926311e204f210cc077036a06940d38e671cca0b7c10c4811834a069c3ee8e64835f069466c87d5034e06bc0f481d9101f353c3fec20f1cc91fbe0ad88a106c622c23efc8a310b2522c454446d814218e423647dd834e39f40ec90608fab06940d38cd904121f540ea81df19591f560d281a719ba074c66540d5834e03543aac1a5034e0eae77e82071ae90b4e9a38ce31961088e0c485432916083c3f741f1834a069c73281db1d1907a60d389e282cb1cec198415d80ee06940d381b505c60eaa052c15d08a101fe0b2823b044601fc05281ab03d20b4c3e841e9832a056c077830706e2492c1c2812123b902960b2823b035244ac1118059032a01fc0ad833300ee165c0f885dd014a0b4c16d80ef060e1af40f483710f3e1e8c1c281210f7a1f748ee915d2496498c45192d1118d0b4e111809b02ca08ec0ca807f02b60b4c3ea8371293a1d523eac1a9019e0acc363810c85a7029411181a701e20374474813c83e308ec0d4912b00ee069c3ea81f101363ab474687fd03da05c4078948505a51f5611d815b01de0c1c1b887550e7e026ca2c41f1832a165c04d81f103b61f541f3850523d23a9a0f8c077034a069c7338e65181607b416981f1232e03c486842d385a622ca0b2c22300ee06a42c781a50b2e17d411d8165222e026c3ef80f10fa21ff42f388cb115e06d41718e668ffb01dc0d281a717663a3473a945903da06d445047d1834a069c3e887e383c21f8a3efc1a5034e1f546e783fd0fbe1f8e0e98d73040e3bea3efc1a70fb3358c746820f1ddd1f563e88ead07fa3aa23e8c1a5034e1f341038ef503ae3cea3e6cd6d03ae367a0b2c58f0446069c083816523be06de3e783f1027905960ad807f0476088c077816506c20a9c08380fb032a1f3400681230026163c00583c10a1e06da3e6c59f003a163c911814f0782156c0dbc819036e22e23d7c17528fd05960d481a5061605943aa42238476088c3d787b98b1e165c2fa47af834a069c99c4223a15a01fc0ad859f003a06941118caf060e0dc447184a70f5d088e03f822301491ebe2cb8013282a0f6c2c7800b0f171ecc725478789823fb23c2c3331555038e3b480e28eaf16ac902456d845215b23aad24502b506b618181ac8e47192468543cf811e0f3a384c0b327e11c1617e940c8e0716ac9d146e38d123e92309c0ab0f71166e006821d00ee44b22b6c60320f511be2a992ca86fb13249bb43158eba496a111c223034e04f41ff81ae844708ec0ca815b0026163c2cb800b09de1b4c28287b307b2493411193010212052c22b422382b60ccc56b8afd0e0a44120b2c73b05b1057622b855b084502962ee819500fe056c03b81a9034a23ec11d88c9014a1f6c3eb87a10f5a05744708a4f186e07b40da88bb115607c41b0873b11320b6417481ab260201640f4415d8bba01dc2c781a50b2e42ac02c85f5239622ac0da82e303cd02960ad83330eae15b203fc07702ca07b418a80a5035219ac0ad836b066601dc0d288b3117622dc309807f044606d4450923b035219ac052859f003a00642cd837d0abe0574229431582b60dac3aa421980ee07b4449416582b60dac03b821d047a056c1b581a90cd602941b68165062a01dc0d281a7035639940da8218862b056c19980771176232447082e9149e1ebc3d687cd0fae15b41c6872322ad086605281950ec6056c1b5859f0352007400980190b3606942cb81a70432228c461923b07b63a0c22d8e8502bb05742114219835219ac0ad833300ee167c00e81a522ba08643eb87ad149e22dc46788a7062a157c91d88df2092048c966922282cb056c199807711322254407889682b7056c0b243478846114a0dbc07711d6231418a88ec82bb439c824415b868e06dc0ae815b0352069c88f88bb091a11d445e80a5116d0d1e03b81ed068d0df645d88b708de22d21a3c1a71af61e12043c08720ad056e03b870902ba06dc1a3876306fa1b8c19e815b10c91b8e0db815d068e1d8c1be8077034a069c37181b503da1c0a371c33d02b60e4c44842d38352069416d82e305a622821bec75502ba0d1c3b181b70352069c88f8077034a056c1c98869112622840da81ab2571088e8ae909f04450d1e9d48076836f06dc0b281a9034e057488f807703da216c1a6837d21ba22ca0dbc1a9034e057488f83470dc606dc45946e38352069c0ae911f0f0e1b8c6bd8d888f0f06a40d3815d223e08ec434878700ee06940d38ef7036a069c73f81a51dee) (ReplayFast.packedGroup 6 0x25c224bc89b01760ee45da8b91176615c429884ab096a12cc5dc8bc91752031c2de80ff0366075c5d0887513de09c45ce415182a2226c2b8850b1691054644d8151017615c4067849706ca13041dc8bb5095612d45dc80ff0a162e8442b8a9689830d5c29791cf08ad125e067889b01761bec24b8aa1176a0ee42608c330e0231bc26591cf18951c0644d888d17f2190c1388c24898315cc5b184c1119631a43698b6e8df7033c44d8151017615c429d8a970cb61c041ae8acf11861bec46682ff150e2af451c824903562fa2461c89b10ae230c63784b3239e314a461c89b0a5e19e464e86c721f209c461284ab184d215e05d83b917222f241388c9d17391c062b880cf0a762a5c57588c30ae214ec54b865b113602ec37d88cd0e0212ac42b4701817603fc5dc870118e923360c0817d02de05dc6198ba1187a12ac1dc86c71869232e27a80ff18d113062b98b6309ea13045b786c918dd230e1748a3890af2ed463787018d920ee237dc5730ae22d6c33c8c3d01fe31d2372c19109f21a0c42b465d984a1354610442f979209fc5ce41518cba14bc0b7817702a2226c8dc8737085e1b9462088cb0df62d541aa834f0e022a344618ae291971cdc2b88b6906aa0d3c3808a9715d6230e63782a9238d1bee2ba853b167a261c23f8b6d0df6317c22d8c570e921cdc18986328df72eb4609820d18d91b960bb852f2372197421785730ae215d43728b330df62cb2372c65d02ee14bc8dc842f0dca11e44b946e5885e125c2b885750a76259224bc5730ae22d8c5b4849716a910be2ba842f0a6214d4595847d12f110be2b885750dca11f421746e592e2151c4c0465d8a5e1cfc39b871c885315c42ba8b4b16450d5e297873f0e6e0d5c38c88cc86af15c42b9919f0ae210a41ab8b110a17142c3728bad0cba2cd460246e58dca085445c450b978a2e445da82090a162ec245ccbf70a162fe2226cbfd18c62f2a1d4cc610a1631a21abc4290a5e05dc2b8844d11860d5c2b88429119e230c46588b911aa0ea45d688d7980a2f9c1078b9091ab15cc2b8889b172a467c9f748b9885214bc39f87370ae22e5c5fb8719106e45045fc88b91795232e465853103562862467ca790a6229da466c4290ae2232646188c916210ea62b88bf917e20ea45fb48cb8356285a464cb1b0a762c0a463cb130a622c12461c8c30a8e14c458a48c5917e270429a89ba91872c2429a8b00917f14dc2a78b14917b43cc61348bb98de0a545fc48b98a1612dc58048b7916a2f7c5e5827f179922d68b68c2904fa301a226c4290ae222d4224c4490a924cb2224c9bb0a6226e2220c6370c72312c5ca8c1e88531124220842918c911265cb844918a211345d44449888e11245e248b58ae222d44e689bd0a72275245ac571192e11bc58148b386021a3c8e586dd0b9e457c849810f208220c2458c2d705b20be4134460f914a1b6217bce130c1d05a617b946515ba0b543988168915f4be414a92f2915b352c14a8d649157379c454c2071eb1229e23e847f16a12296338866902b9228e3c08a7c8b9317242dd920b07ad21d60dd91cb20851fde146913481c321d407084e68e5704b437b87f7065a501c842877a8443088439589f4914335546d1827f1b19227e14a8e1491331bac93748978d1a1b6244ace7b041e3a7a449c20f1de5150e72a90331c8504662a181189087002c437848f108521b6005886c91231b248c0488f8ab6048c0ca488d8b7219f2445c05316cd22262ba8a2508ea28d2443c84b029d2216398873d26c218ca0cac195029d220e0c9910102992206134903690ff06cc87885cf018d21f676182811d2921ee047801e8fff0be48c4450d832605c40a64119823214343ff928690f31e04233938890ef11fc93c487589ca29f4348826690d7002c43548698bda4d84428812e90cb1bac38d486391fe4e243db48618e861cd436b485d8192529a42dc5cf034a16e436090652696181c0ae48598ba24aea42bc2eb128646fa006c00d2861215600694088a1f003428740ad801a02b2429c00d2799214600693ba909f00349e4484d801a2e9a425c00d22f521260068ae0908f003499f4845801a4afa420c00d273520e60069394903b003499d4811801a4d4a3e1c00d0f85202600692c68fdf00348ea47df801a20223eec00d23611f5600691b28fa300348da4755801a29222d0c00d21a5097e006825e872700348874223801a207210cc00d223107c600690b282af00340ab41e9801a425a0d7c00d209906b6006904a803f003400f415d801a168209dcc151acd035632485130951007634689d30a0a0aac36c400b80ee056c00e839702ba002c0d281a701aa06d43fe81a5034e01fc3aa40d585f20c1c16d819902b60ccc03b81a7035a22bc451875d071e1f5c3d68a4f114e42ac083813d0a0622aa00ec077003a06d409d401d8352069488b815d0016167c00e858f0b2e069c06a81ad1cca1f7473e81f11aa217d42f98e8f1156111423a88a5114e49348a691e9094e50520d6c15b066601dc0f688a10fde0d84471835b10b222a411188a281ab06a40d291170016056c03b80d503da081c45087ef06c2238c1ad87de81ab04ec0d381d301aa08546bc415d801601dc10e815b034e08f41ad8397035a0e4c0ae81b51092228442c81ed00e635440e98d7882bb01dc10e823d02b6)) (q (ReplayFast.packedGroup 6 0x4447487171546161c2de83db0a6e30b2154c5fb02fa05bc15445fb8b7222242178c1b0c8606a4136815102c61d3439f817d0e6e05dc3a287752086327445982d6885f2224217827904ee2fac2fd80ff179517ee42b8bcb17fa03ec5ba831307da2fd2217c247085e4154217827d11122fac217827d0176091c0a881630bf62ecc45b837f117a0fac2e1840316e917ee05d824702a217ec0b1442f848e22240a88163107e10bc5e785770bf74d0445b442f9112239c5f5815102c61dd421788e7180e237c44d8bf9095e03ec5ba83bf07f22fc21dfcb75172205440b1818102de15d41df844f0626027c5fb8bf5012e17ea473c27f02a2058c3ba8889187a091c07d88d502a2058c3ba80ff07fe31d2217c3b902a2058c3ba8247085e215a46fc889089920fe46f883f17d9237e46f88e387722e9246fc8891856235e13686c9177e46021a3c573068e4d3451b8a3c91972e2c62983e318b9222644488cb1766076c06348cb9196238c28588d711bd238e46585b905b609b40a881630e9a1cfc0be873702ee1d1447b8775257a0b5416b8643193a22ce0dd887f02ba0cbc36381f71165235e27788cb05b605f40b7874511ae06cc16b897091af232c16d817d02de031c2dc810d11960b6c136815102c61d3439f817d0e6e05dc3a288f70eea4af416a82d70c8606ec64e887f02ba22cc0fb832e9197222417682e905b609b439b87451286238c05588cb006a03f447886d902a2058c39b857302de034c0a583a115ca2ba42788aee9197250c47180ab111209b40a8816311ae301c5ba828703b22fb40a588ca91af0a2c0ef8b8a911309b40a8816311ae22244a188e30156239c603828717da052c47d80fd1197034c01c88ca91f722244a1815102c6239c603828717da052c47180ab05b609b447d48e79112250c47180ab02a2058c46b82db04da0a2c1418c0f188e052c47388fb82fa05bc47d48e782a2058c0a580fd01a62e2c01c83e318a5238e47188e71851222646b80c70a1605440b182db04da05f43a2898105aa190c44480bb11d21c5c4bc488982a2058c4448bcb0eea2fb46028217172122262b9857505b61d140be898105ae44bc16a864304da0a0c4bc815102c620dc2b98717188630fc62084d51111260616d817d02de25c647b810c91af0b6c136815102c6235c47489430e2e25c414482710aee2f342dc8aa292e30b6c3a2817d03660b5c46b897111d205440b189430e2e09b45e5827317d2190c4bcc7370e8a19e444686dc92e30b6c474815102c6250c13690c10d8e15dc144827317222fa43218265180a0c5c59a49439286301c1468bca92870a241458bde91af0b6c3a2817d03660b5c13688f711c6235c14582831852311c543831718f6082460c48d791ee238c1368c0717d20a1c5438bed062e235a481c03501a523ee0698035022123de16d815102c6410c3ba8b3717d209bc5f648f198ea0a2c5fe48ed87aa2e02475c0a10e0123a647488eb179e0a0c5e848eb85120a3c61548e997d62f2c1428bec91c315cc2ba88e091cf0a2c5f448e384ea09c460348e18b9a0f6a467c8cf170e0f8c62648df97fa0a245ed48db87ca0fa45c3483f907e311c13b8c2891ab2e2c13f8b78919f0fb41ef8b7e91972ddc5ba88b987c62fc2453c40107ce10a45c3487597c615cc2ba8c4d1892100c4058b7e90af0ee45c8483f84fe0a4460e47fb87ba0fa45bf45e18ae215cc45b881b11762f622d4c5e10bca26621dbc5a900620eda380d3fb20d914de1f08c2e88532eec62c43a9a51e16dc41f929a86f70bbc8ff42a98a1604320a8c8cb02fa05bc46782a9021647245d980c70752075c1bd81510ae221d21d4c857119e0dec41b857317f2170c6468bfc86af229c59243478ae64d3451842a9919e215c2de87fb02a20d5c297873f0e6e1d142b8857500720aa48e480fb0dba1c7415580d30cf6005c2cc8346855300e446788570b7a0dec41b815102fa15cc0b785710aea044415480d3002e10a446a867b0b32108c1d48537139a272427c89ce8a6f233c42b8837085215d42b88151007205f40b781110552034c00b85bd11aa19ec2cc842307520dec38085730a6e2d4c45c81ab269923561bd885702a21b245d980c711aa264429b8a2c91ab06cc62281dd16e910a60a8803910ae233c0be816f02220aa40698011002e16f41bd8571169223543648a45085123562b88575164615cc5a08b490cf62d342c9859909f242c42118c5908b63182467c4ab10ad21d64c88a2d0a6e28aa255d1d3178d0dee42b857310ea12dc25588cb119e0dec8e78bda919f215c4658875096e429a466cc2308b63082465c3570a5e115a43ac857106e21d462584cd097e2f6463480fd170a142c461c3fb176521d642b883710ea2f045ec487590ae054441b91d3170a2ed40c0816f0ae204d404b809f120a14c448148578ff614bc39f87370e311fee0a888570ff6274242bc57122ce215c298853b13b9215e2b8916713ae151c4ea47fb82a215c442b87fb1399215e2b88b2e8e0305442b88a8d151614dc4d041518a5e05bc0bb8151029d1bee1f98bb28a171b1c88e44c1a39218ca24bc4fb168505460678151113602ec297873f0e6e15c426083b91722125c380850b0df616f438c8bc918022f12380c3570a5e11545cc8bc48df715c42ba8b23030205bc1e0809f08fa) (ReplayFast.packedGroup 6 0x21d63478e1a90b7065c090835d029921664fc89e501320b944f34027804e222a42bc02710b521160138858907f009ca514837804e5262411c02726b5022601380889007009ca2047fb804e51323f4c02728091e6601394588f07009c89d4775804e417a24dc02709351d3e01392de8e9b009c9fb4623804e188a315c0270c551ab601386ac8e93009c98e4745804e2c1a39fc02723e51cde01388448df7009c9aa46df804e4d2a32ec027261517ee0138b5c8bc3009c89945c3804e4e622bbc027246d15d6013906e8ae7009c9074571804e3dc229bc0272461142e01390c289ab009c36f44ab804e45ba24cc027232d02c601380b08727009c1c9421b804e086a023c027008d08c60138230889b009c4014441804e208a217c027215d07c601381f08853009c83243db804e422a1e2c02720b90efe013905a814f009c05343b9804e1d3a0c1c02703050dfe17784ff17050d1e42386d88627119c8c64181804e222c1eb417da34223120a8c67b0f3219d2063c5cd23d5009e0a886fb018e0544013857524b20f741f880fd18b1031e0a880c7004e15d42bb925907ba2f52063c1510062009c06385730ae215d41ee83f307e205f44058c591766142c62e84d120da23ac3f48c210f06206c9038c5682fb15d42b98027101605441ee843d18b505de4b58afb12be11f458c415182a205dc0c08bfc82ef05dc01391c9093105460bb8151004e1cdc2b987450a0e472408386d682ef314462a8ba882df164c2c585f282c713dc5a3415182a22ea40a88c5118aa05468e98027804e15cc0a8842f0a0e12ac36386fb16fd05460a882db02fa05bc088815105b61cdc3a28163077240448be86d7239e43fa0b1c02702ee30c4189844c804f10bc1a3815102c6077c01382db018e1cdc2b987450a0e1a7436b90ff0626226c8e788cb0b6a06c43ca880d06fe198426a83e318d50dfe220863707c6315a1a3c3bf07b605dc5e0850b1766230c29b4181885231ca0bbc16f02fa054416d810882c7054416d817d02de0dfc5ba8bcb02c62ecc18991cf11722fd20b1c5dd0176215a0a8c15102c61d240c0873702de15d40bb842f078a2dd45c885c317e20d1c1dc8b9f17662fd45fb8c05013e18cc5eb45c3878a2dd42e18bb306260f8c5fa45c38766170a1e2c42f02ee0f141a3840117650f161e28b708b870fec5f8453788022dfa26ac7fb189111363fd8b80885f0efc1ed4429842a2ee21edc3db114e2eca1edc31311b631621dfc3ff077e12621e2c21517110efe18983e5170105de0be816f02ee0dfe05d810882ef2dec5e783db0626473c61783e3185904ce2c9867a818f031c09980ff0266031c0bb837f0da62c321bfc177078a04cc29b874522f90d1e2b986d30a0d05de1df817706262eec5d9837f07720fec1a343b98ae615d41dc43bf8ae615d45fa831317762ecc5ba83fb17e20ee663385871a6505de0bb8bd5052a31721bfc17717160a545b9434782ee314c14a8bd2826704cc0a8816302fa05bc1a3810b029602ec1bf826d077e10a421780ab01a600141dc85730aea0fe447643b99752312447083b8885f0dfc1a38177085e2fa446a83f9183d10a6099815102c6052c05d842f04da00e406980ab173a308418983b8877f04cc0a8816302fa05bc1a3810b02960dfc29b8177085e09b42b98575078a233c5cf803901a602ac6148c250cba23342578b2086ff0d1c099842f04da05440b18c27077e2f6c0a580ab01a62ee40028039077223844678c58868f031c1a3837f01f62f6a1bfc429068e05dc22685e117be12bc1bf444d81f6031a214c0c701f60d1c5ed81770aea17842bb84d524b22f521a3c53702ee15d445d83bf068e496421484d518ba0a545fa442982ee14dc45d84b106ff15cc5a1857508ea2c821a3c3bf02ee1cdc3a286d506fe0d1a1dfc17718ea0a545fe437f8e6e05dc3a286d5116a04cc063826d06fe4144605437f9766075c5fe83eb0b8505de09980c702a2058c1bf844d176605dc1df887507ee0fec5c343bf82ee04cc0a881630e2e1dd4063837f085e09b42de867d0c8632cc6134177889a2ecc09980c702a2058c1bf817723a621d20bbc44d176604cc063815102c60dfc1d98be307ee10a2099c0c7077e17ec0998177051e31da0bbc5fb17660efc5dd83e7187d04ce06383bf020e2ff42fd88570a6e2fe425880bb17da1d2439b857302de05dc2ba814d0b862e4426a86330266270c5a143bf877e031c217826d0e7e2df45ba8b79051e190c5b8889107711cfe2fd873f018e1d3441b83b90aee03fc5dc4837877e031c1478bc318851d361df80c717862ff239fc5fb08062eca2fdc3bf089b235c06343bf877e301c623821318f50efe06383bf17da0a545e88c09077e2fb414a8bd1018e03ec2fd84af077e11340c0857302de2df41898c3f174a027c26a809712dd11365f6829511c50efe2fd8291077e2fc41498bcb11be031c1fc8c16877f0a441498bcb018e22245c880fb089a0ee425783be8bf714dc5fc8c6f0522310229bc495106e226c2f040c79112031c61e853718560a445f54537911214dc6088c3b041e2e8229bc889018e30f45f58295179e10bc60d826d02fa1d1418b8a8717ba0b5c2cc880087b70ee45d042a9802e0802063c889085e306c136815102c605f42b987450aea190c1548bb3018e06cc16b904304ce))) (q (q (ReplayFast.packedGroup 6 0x3682610c213183f08546ca4c1d842a3e425f6c23926be4ac4840823926be07f40ff8129070a4ac45df94070c6218bc11d809d2392060c2288db714521fe42ba80ef0b3a41cc60883b909aa2eec19282ad17da40dc4754c1b834e03ac05380390306015c035801e9833085477147d983ca077c3ec457b8af6358a50aca1b08ea285252bcaab272619723a2c56310ca15a2290c0db070e1a640de8745077202d40b884ed0a42129a42cc85901320bbc52b4c179e7a305c10790ea982f35541048d78982b4d647858213042e4d9463f4c1381ba1a6a608c5cb0d3526be19b834f135d303e1a6835906862b2a605c1fd03f6164496c4c098ec61c6a603c34906a60d544db4c058c960aba600d449013118ee3928d7d07f218ea5fed05727112fe65a382d497ef2d1c3bc408d82d605e40468111021a00d4030480780d6201a5f4d10124fa2fa25fac19b070642348648be88e0313443804bf1802e07ea5f7c60b02b92f4e1bc8bd306e91d6603582008d6314dc84845b78eb21ac22d9c5b30b6e4cc477946f586621bc437a4bed8b721b7c33b4beb969a39725f4c5cf0bf52026068880897cf09541ba4be38e861cd436c4bdfa86a41da4e8c38507720f6c4e84bcd8e762f325edd4791d912c36586874e97b303c4514831d0e9d2f5e42386d497ab0c8428d945097a70a641984bd187ce370a5e7d1310dae1a3c0e84bbb8c0e2eea5e6c60b168d2f2e057898097931bdc9364bc7a4924a8476a4bc5972a170a5e1d10106612eee18f81fc97731bec8734bb58822415a5d9c05308be060a5d8cdd9175b1a846ee488f911e1be243ac76910e92ea63b49130974f009c1ec4ba5802e024a5d0c05103912e7e39d831b05b12e7643f85fa973305fc3a747158e1e1c525cbcb4707712e5639d831b05a92e4602681ce97170dd40ce836e97133ac474982811bdd2e1e01383d496673abc5998e2e970b1a3c17d901297031d842e14b7f85f21de20c5c87f039d061e0c5818712312df616583b881c342140704b7b96f63b2c2678ed096f713342688eec96f313344484b779122134488649d18de2057234ad1710d2a0572471c9d115dd1c9670e88e30e4a3b9a5bac98307e635f25b9cb731d8a0fac7664b7387ee0f7c76a4b7189a23772595c00d10c11bd637a815c92c71644595447b92c611ec4b94b6da34e49725b3c6fb16c702c487347158e2a0ee2219c4331c9910c66a08d4b0862350a5aec569287211425accb59099a133c7c94b599f1a13447d549cf899638b22a7cb5316b2153c4e749db93c2151c4ed4b5b89a2133c7f84b4d898e13242618ffc969721141eb4b478d2e1a4c0ae4b41843a01dc1c481f5063a06b40c14b3d8e1a0ee259bc201166b16641354489a1421222302c605077112262448968966709f47af4b2fa8523fd2595c5990d352c9635c86c50771200e0c9880296473b8c76483e11da52c562558a1096270c741b74b0d863a060a35fc6bf0da20ee2584c64b0df12c1e5838cfd07ba33ea583c3e907ea3eca465c389035a2312271c16b02f2232c08443e3990a365c1f18d9880a7014c2714ae180ce024a351cae1160e3f5c3518fc8960f1a843538fcc960b064c0a64b0187e63df257ed0331f8e133471a4afba69e4a72575cf81080233b2574c8470dad2a5607680f90305101e2038a951f652b867c28f810d3e3dfa56ed0591b6d2b3e2eb94688b2b16542b14abda6be0802557ccc708023bba4a5d21508ea252a555c73b0e621b5a553caa7197210047664aa787e60fd46624a1394260d341a7899a87473adc522806507452a8e14491d8952b3efc1fd8cfc950b064c3fc4a799f0a0a547124a4f908e07c2524c3e71dad291675b845b1d6928de08080ef030528ae2478a70945303c40818182944f0a347614a259ac61a846b34a199096060a4f7c0ab003d279e02292a48b6316c46b285a51ac516c62d585b11bc5278e0b98179017107a60f4871893a721444b649d185c22aba4e4c37924fe0aca4e2c84f0a51205e2da802f102d270e3a387390db123ae475809893770be443449b9a62224ca456c8ad1bcd268614a8fcc930312ac13348699052472c2e585f480270044009800f0bd621a223bc477138925e64bc847726e525e6542848d150525c6291896c91bf237c4b88dc9040e3d3a4b8c209042a35fa4b7c62f259d25b6302842292d714843d7462ba39623342fa85cb0c550e569a183949287250c59e8479130d250e247896c91f71bac09748f7870a4d841dc48f1842623b61088dda91d7140c27d8a94882b213c20a807091d30c243b486d891cf04a400f48e39c3a0a5413e8f7491c30dbc26a837891bf356c76b820f1d05236e7458d61041e3baa46bc129024a007a46ac6d90d12099a329d2e908f2123c513457f8afe194c2f444e389c6462a287c1230a1d15ae4f889ed0ad62792467c7d1013d1e260b58788919b0e1c06d81829197032c068859a918b0664042818290fb51ac43e8df091874edc7cb48bd917a123423b8919276e289a45eca3b123611d49db8a288de7105c37993bd08d522ee17c930882d309541ad81689173440c22848b7862e20d245ac59b046522ce112940680a301440268182914f445c3db84a491371a3428286d89123224444d8e53099638fa44dc4b3096a3922448d2991cb9222e30c905708ce4ac2444c06b0305) (ReplayFast.packedGroup 6 0x32ce3768c089963199c3368cad843218ca64bd38328ea3cb23f0c6830eba0e3c3f093d6992733fc2008fc8991b32340ef81d91cd1323665b81d3199d322e36382b6990b26dc0e98f151e260f7c7884c8393a6170a63dcc7b19063afc0ef8d00990707840f28cb698f73e0475181e319d931166228ea31cd2076c75f4c45988a07840e98f1898ef134425e8fb498eb0344065801e887b10f42228da498e702c42534c478ece311a092c1250fb931be21b882898db2334932911698d7463c5f9424d849a0de2634cd9b088a3e8a633cf9f0c6531961f48ec498c7233403687dc91af0e1446b4c61a15233ba62fc77317412bee4258afa98bb202c1f24c5b83be074c6694c598d32141a62bce4b0b0a345a62ad1b7094a2f22629c1b3039621fe5c9887e98a316442cc869b07b5313e32b86e111a531364228ba6989718cc41e922698931d9c31786bd11ed311e74b86329147228c91d4c459e06075c7c048d791ae28a24d2c15b02a6055401a884a932346ac4c8407182e201c40d7499f980e267c1a789a486870d0c4cf49ad866e0d344d64c43864e02cc135499d866e0d344ce420b870e06bc00f818301660b62102cf410416360c1028d5e8417082c1088e88884f109c6e64c41a602448261fccf31f4e078c755440ba2d2102a4d1c6d7020e268a5bfc37906ea272e12a8b7e933715242a3899a8a7b11245888b030a7a26f2224c9cb089130ee3ae932a985713bc84c92e0911f223c1ba43e587ca401c7ed83e71fe50f961f883e5290500c60188d3498170fc483a4bf39e0a3a940eb8f8e9567076c0f08e6a955f074c79a47cd8f9a3552509c61b264927e642388f693af0e140c1485993f22162433c15b001a1c6a11cc8670471027604e8cc68e971ce43a5863290cf2a9c10493188c6b14c44eb423b988210041fa8f8e84732abc04e84011eae08147ea409d9856339201ec635007a02743b386331d2e00f404e87670c6620f461d82390c6a08ec43343ab875639da11dd2e3001e488204ec03d1876027411d88679fce0bde2008662847700f461d809d1fce10dc11c86350f0208ec04d804b1d2e18cc39c876310ce0bdc1fe8a290279219e01e8c3b013a3f9c08383fd02790bde02f8c1710ce2fcc4258ab305ee076c509409d833218d411c9407282e027484e8c3e813b08e4a0394170c6a02741c28c0a886f1ccc21b4c4199de0fcc67a4c3b98761d2c30b861918821dcc31a81990301310661d8e970c6930ee01e86331876310464184010af5310601e86330e7208e431a9407282e066461fc773013e06042c8913698771d9c3b187390e6600f411d809b013a35ec2bd8c3f07fa00dc09e81071452305c4338bf2813b18d4025809b013a08e4a03941724a60f542c88c3a987f15ec61ec3f30f9d30ee0ff806b0ff130d6970813c8c6b00f411c8c350c661d2c31a457b8af6082410a8d8690e7474c36b486b90d632c41068cb690d708241098cde90cf21ac0058873257a0b944334c398646233261ac739007a08e431a4c339566401410582111d1d23c66af88f11b552fce02e87d515f7235c1ba46758b0e164c33a4a498846146422b46358c6a2bec5248eee97a301b4427842295f72bec5e88ed5080232ea5e8c3e707d2331257dc09b178e2bec46f83e70af52bee5f992711d311fde2c487b28c6b18d446f83e71fce082410a87f68c6b18d404d8bd115f518d631a8c319862402c2008d1c98630f9c1f48d2e8c6b085431a8c9307ce322a31ac4010c692f465e88bf31862402c1fe900898630f9c1f2902297a3082410a87f717a22fce5ec81ff17db16241e04bd980d628a25e8cbd11b8e0f946ec4bd187fa2f4257dce4b013a026c5f6928b0422081c57d928d17b22fca5f6ce4b17da0824109821515f62f643fbc8df07ce361a012c0250fed30ae1028d0297cb0de41ba829917911f063868374807b1f04980803d17ca198c1fa83ff0f9e04f48e786d32241300e4d78ab2976f06b400f80a702191f0601e8be50c621f045db86d318552ede2f591e90a0a50f409e86d907e227468e987ce8f8300f446f91c907ba1f3a01ec2390c5e18c45f281a70bda17ac01e86d30d7a27440fe8607077242748e48bb707e21f0201ec2390c5e18c45f29407282e00f4980909d18064392607d30307fe0f9465d4c03834e17b42f586bb0eea274450ac60703f900f6318862f239200f4a038db708a217ac92981a70bda2fcc35d89d103fa181c3ba8b931872300c0e98a1497e72fcc7ef83e51fe92fce1f883dd201100f62f59253034e17b42f58bed0d7603f44e881fd0c0e1dd43e0803d042a2fca5f6c9b7042a2f6e9fc83e507e236d24dbcbdb07ca0fc476249af981e26bc4d58345136d2f965f68be50cc642b40cc809f010643841f488de985b305c33181df03b2203c66c4be597da08e48b091c90f9e30b408380f117ca511c617c3dd11bd2f9661680f10f72026c5f691c901fa2f943ef8107182e1f3c9af809d0c6218bc11d89f907ba237c92c85cd23d213748f594170e5e1fe41dc87d500da451c2b286ed0e1e2acc15b8d8122ee29ba5f2c03d17ca4cbc6014be5841e08545f24c2d97da30ae8e481b697db2fb40cc809f26be44da614ca7b170629b2476cfcb11da3b925f6cbed0472027404d88cd26be480a613cd9d042a3aaa612cc85196a085467b4c238422)) (q (ReplayFast.packedGroup 6 0x25ac0c14ea988d2023c8a94e6b9cd6389c2648f9299e314dc0ae43b5876a33c22eac7b707a648ac2ea82d6976350bc10a8bb09d2318947484e9f8d1a0f62694ce9f1a520fcc6864e9f88020fd47f94e99807a20f43294e91812208ca68ec2251d1208f40b481fd1a3a07ea3ecc7d9182d3a3e119823c9d1b08942028e89047a003c0b481fa9d17473422845e3847a07dc2f14e89844a4faa742c3b9108a1a6a741c00f025e014273fc405044a493a73eccd9191a320410b8c7f03b2353a73ac23d048a02141194e71a586437a640c1d303be085464048939ace224c7484e6b898a131c7184ddb8c06181c2144c2388c6119c9c74c219842376c6118eae9ccf02bc1354e65864604ba730c225182d39761ad81fa9843376c6108f4a8ccb49dc275465f8cca15f432f4e53846e1e02726d463048939267d88eaf052a09fc717875f1ebd390e2a389ec8c3f434476786dd0b861a2c423927703ee187a71fc1f7047938f6138828b1ee9316e11492e2876b316c1da4e2d99f238969b58eb08fb31f643314e2381be374270fd04724ee4c5a706c6c10d6a383270ec13f00a1386e3ce8e13a0d2411c27284e70bae49da706c1f10dbe223211fc383047d33063b48e0c876b0ed46604e0f81660cba706c767048929e653c8ea29bef1dac8e24df5815e09a26edcd951d4608547c14dcd8fde118a6e4c493123918d68b385470c69299e533833b154110fe21f8fba847f0e2411ec23f04792e3e7078b8f04fa0a5479c45db8d1e176a2a1d0330a86130ca464543a066523c2a14afd95fa3eda25fc4bf1699371e7908ec903ae3fca6ddd0d508cd35ee1088de29833376460c9022979b4c847ea45db8b42176a28bc45708a2145c4b64ac787fa0fc46de8ecd042a3ffa478c3fd07e23fe2476cbcd07b10d06563834115e1110e4768d7b11e110ee21d84428917122c986444388863fec2228dba9b8718cc41e8e609b7f45949ab49cd895e13246fb45e38b36187a237c46f139916de6df85e30f4620ac2db4d7b842e51f2619cd7b1865368e2c890f50c3d36860eb8fce8bb7176c0f84d9da5f618ca6cdc23d22aa091211fc03d047d21f67688ec9095e3b1a3c2c78510f9109e21f8426989709dc75f4bcda17e21125bcc25108cd2dde6258450829305240a1818289071204241484f909e14b25b9c70d0a6d0cae3a18bcc815f02bc195489196ee22442678b7896472dcc5914ce58b0e164ca1947398e8e1ce436b4b8f971e3a4221ccce50e4910ce9c08f8a886310c42198439089638f22edc1c50bb53636386867c9a2f345c0de4d89a4721664a00496b92d633ca6c3d2f70c86275e05980af13ae09924f9c0990bce27ca6c1c6010841360629b9094932f1d8436b4605a58a1b7a300c6010c0925764ae8996945f28bc2468a2c9aff28742468a1a9afb1bb433e4d7992da489c2e14af9951a2e0c53740b98e4602e24aed0a112ba11f457c4d41901647a4310808694eb170c0c549df86b20d3453a420388ca118c3d4816b02f2080a4e3c9df280d00ce01989c6972f0e1c5cb4add8f522b725f3d0e710312c5e2c885890b3222e234bc69722bd2bde2c885890be5277e3d4905893b30adc5f382b280633fcc72b84d1204900b60168030938f00ac0178d40932f256c57b847f162d1b5639d87310da9258ea038450929b258c1dc44b38966405a23bc9c708ee276243bc94d170625ca2d4c5a913be179c4cb42bda4f650dc93d8877057935d63f784689abf287448884931435337e85f887e97eb3f3471a84cf1f8d09de5fa828f04ee387a5facf6704fa38da5e5cf950052357a47bd16117e915fe2d3857e91631d9c47b4025897a0092426c0db11610076183801c8b1b05ac2c6473782b621322abc1930e6d15362a68556933b0d244ce4b5b89922d6a45fc17b17951bc62a688be84bb1bc412e46f38c96337a30ec61d0de535b63219112918b0e2446248bb81b622ea621c64b188535a6288844f0b12108400b858b094d21fe0d9887e9acb175c1dc45f9897a44d219fc33f0bf1356e05a93a095db1a645764d5583264bf2408c15b102135464898a1a9a8715444ee4cab9382155c4e64bef851e0a447184add884a2b725f5ccab1fea10fc6ed44bf897e2faa5a6cbef169a50aa5f7cff11fee133c7204ae5807a210c5f7437b86f62ab41738ae49a670be44144beb898a2faa697d36f151929265248450998b0acc38482b6835f0b5495e81ae97f3056c3aa8b0495b72fe40d282d0943f34bc56d82eb198a287a56dca0905da2b6a697c9e9198a29b25bcc4b716f23fba68ec591001e424a68bc64d252a20d23a9c7531e5d342e876852c96032c047c04cff94624e4450649c3949e00344e1432b8166060a12ec25d0655183e2f5876710aa183a24bc49716a50e468c9839099fb056c3e84777802e04a43bb4cfb8ece1b5a2abc5530aae2d520acc9ff147e27c451e8159140933de7bc8e351d7609f47b24bef84322fba67ac84918112dde8868b77222a22424e0d19d1381058e27e850302c533ce05887e8938318442a3854913811a5634a83b899df21242174ceda81e066402888c52125339e30d938e99cb37d41ef8d7c99c70acc1b1826a99bf0c6c132441d80da1072645cc8b021933760289092885710ac6844cd386360a6439f4ccf8a261582665c6df2301331617482ef0131) (q (ReplayFast.packedGroup 6 0x13525b8c70d106d2cc601e88430c2a185c5954b298ece00f44218cb0921b247c487833b121915ce192857290d74f642b0409d90d6027251ac767007a210c458873e81cb039451a4b2187ba347a157cc05055d290e65384d11a5528e65b88d44946b023c98249cf96b2389c4e78e30946312142408918943b1f3c1fa866280e305e40384a0f8dda0dba506c27b05263852503ca0d170628b2311c6231aa1281667182b6940305cc02b497d99f20a5464f494d8df61282390d0450e4225ec27a898489fb13f4a2a42af855e480415b466594fa1992489c00507b11f167a293dc89f328f450782eb13e113c623e84f909fe13c4598472189fe13c44be44f9965211f427c8b208c47244ca0e89188c3f004474145d5855643020d8c2f50f8a06c22b9c6070df115ae43f8cdc8a4f4c8c6cf43b5a7121752187c0af04cd09267378e8d186507e64fb856b121104de01c8576823727fc51e82e113e102361da8249026e064c672809f026e518c08780cf19ca05ec8648a8520820ed4046811b061e052c1ae85270db63b3c868876903f21b7c12082330cfa43542de843508aa357a293c67925c2056431181511462151c521430f826e33940bd90c9150a046c9ce92e10885061e4fe8a0d05ba27b209bcce521020ed41228241011a04dc7678ce502f6432484690d10ed2066c2b982330db61b7c087939d0556029c84d83b502360c3c1af871721aa342c0698187007210d422a8a1d09262442187c843011a04dc672817b219243443b4819b0222043c36d939d0556426c1bb861f0b7a066c6269312857b100c6834137826e0ed4124d37f048904de09b909b023630d209bcce50336043c08d817b011a0ed4293908d2136027c0f5839b066602ec1208229057a253486e835f21aa1c845028a35147a2664500891d0132281c0c78073022e09241878136946b4b843114a058e1a1b7c742494d929a4b843118a3d1b9229024a6c2ab0cf1188e8398bb116d9149e1da8ce50a4e046c0cd8c2b0885149e8408244876b023429393b3076a33940bd90c9150a046c970862302790ed6293808d27660ed408d9455027921763b5883c90ab066c3b583a0876b149c04693b30a4e215411e8225021e21741da911719b121760468c6f0236217242ac61902f633940cd82370ed60e8447b8111280e014c2354623821e033c08d8ce502f6432454292e12082188c42c90728c4708dc6fb876b1b822eec0fe92d71299149e08d83e3807a194a189d08706ed054680f8ee1042a375a046d37f0626023442a8ce5048a09040cd908d022203649a8815104650c4e672908106250cfe0d38ddb114a3832189c313011a2154087817b21920914120819b19020cfc2dd9312867f05bc57b8769273a069c2f988470c4623a418f870d22f20aac86a8526830f27c451a8a2d132a281451c8187067d0c4e04680dd21364394122417b82da05ec088408d807a210c42a810f047e18bc04691cb211a0c4c0e1823c811b043c08d8ce510aa0f8c317803d21922f7c6ae808d208e33b26aec62f047e00f40cd8c8119db11a43294bdf8bd6426c70f808c87c718bc11f803d108617b41f186091d1647346db90571aa1215642a85f691ef0e6c5dd83b890ab3394317885511ee08f4119911b0b7633b45ef879d26252f7e3178631047e2f7c34c906914fa1fec43c4ceda23616ec823931291ef426c08d92e1027a215642a822511ee08f2672c16b2105215611f810f02362efc42a8ce520821edc88b92e1076a110a672c23f177e215466cc03d0236515483989c3a6f6123c45cd419123921762218c2128a64dea42ac6310336423484d8237074230445dd850a87c7183c1f141f9821e43248208193019e04442b98ce524ed046e66c823d02363574657411b821e3364005811b047e43240fc85cf222233b412285ed0626001402a87b326250c4e3b3935114ea44aca399361193907e60878cd9047a002c08d823f011a089c1148313032603340678111035a07e41f1885d04890f8e3b385ed0bd6215470686d8811b023401e81511ce9023611e8245011a39f2189c10f239e432411f8e6f185a0c4c87280dd033232041f1431399b208f41148227021e046c00582450bda17ac4e180d10c1e1ecc2cc81f90c1222e418989549cfb18bc1194e6f9cfa308266cc11b047e43240cd908d0ed233648688573195d336608791cf219208fc0cd909b1902423408880d926a20f8e1f18cd8990317345d343e3a4be320410a83e2895f1ea4912415197c616e4967411b895e08f40a8811b1abb08943ec44fd86f613f4280936315dd12be08d908d02a206de74487d882a332bc08dc5f7047e2efc6ae823d0236089488d85bb036d046e2fb803d047e043c5df8d5d047a0234317823319b205444349041222e16ec08d8e7d076b0a7c5c64151821e473c2fb8cd9047e2efc6ae815110b2046a0a8c10f0bee18bc01e823f177e1ee46ae823d011a08cc31880d1019605444aa846700de4354128801f210e0f3c6084151821e33641da90c908a2115c86a81b9095e16e482181509abb18c40cd908d213608dc1d08c1111ee142c5dd8c2c93870dbc1bc81f7138521f67438d5d041e3b72257c11b19020dec43e84af03b24cca257ce79095e39ba08dcc610236085493a41f983f208ca293c6f906ee052c2934ec58c4a1c8404892929d57) (ReplayFast.packedGroup 6 0xd5e593835708f5197e406865e8ebf23d43af9036933b2d1c038435789260d5a1a9c84b02a50cf61a9899d067a26aa565cc5b07710d561a4833d06aa2b2a53cc2671c1e0992519c0ab146529c681d8f9294671d7c538826280e301c416a4a2785520ee24b4cb791d211896312809112d10d0e4ce834314c508be11792b093432f743af80db0f31251e2c98693258523d64a388f51342289c6f849a1850e0a14700494794f22fbc75882931bdd0a461488fae92771ccc5cc418f831e28ca47ac28905060a2c71d459d8b3a23d23e1c2ef05ce24ea088c7c302211f4e05782628f7f2684a3b8e9b1bf11506977854086731f4c3df89470672241a649cce319252cfe0048039167d338e1fe83ff1a01268671a89a11d75338682b84650c420f6266fc0492749308e8238c2299b30ff44c14b9d8de64b9c5ce448988ce1e042444cbb896213247e24a679caa408425e9014828b051409f80468b5f299c2d78ed10b4e3b3226dc4db09b23aaa658c17308d22f4254ec08b08d124d66588935091e2a72658c491091a24ca5dac38504c52e1e00f808b176917462e891e896df1ab40a649dba3ba2e1a4c9c9930a79266e34292ec90f721ec1f983f51a61150658d854116d1080e8f78202865f098c325832e8aab266c29e454f8a9e276c2a4855516dd2e96250881892bb070c1854553906215dc5d280d284b7096c185446f8c0a19ea224c4490aa611ba244c46508c6023c7cf447192ba12242384b9382e605ac0a64b61836607245c98e1d10612b365668d2895fb0b141638969864e1ebc0c149679a62075479a491b83c6075c66d487b9a2a1004800448b891e123448d44718916259c23889688117022c43d4af1809a11a2573c0af0e99150e2a18afc8e0f1c1c18544f38a0213cc5b04ad3958a042a566c3ff07e20ff46884ac5828e05040c14a9b8f0a25e2545c1d519c110b67f2842d1b7929c63259194864f060c1938df494cf16bc2da85ab2001264666f9092812f025c6ab44b38df643b2256c4b3095914d6549853515150cd65628ae7066a2b32259d2f50966132c57844b3a5ea12cc7fb47878a62151c54d43418f0e0d041a5833515a514f64c88a2c88df1124237853c8d2b5054834830a89d3037427487330d291e1e5338a70895b517c3c38ffd095a40622a9c53d0a72154c4ea4cab93ba14ec4ea4c39a3ee30e2308ccab0c21329e7688d1503aa3c9a34ac73b0e861a52632c78103962e849c785d702e205cc4b584ec9887284413380d7021530e60e58ba1188621fa05ac0b5247930466648ef103ba39e25ccc73b0e861d1c34a49d793ae099a5b9c7a9208e3a4224bc163092d2bc625a8fea95bb3af46f881351aad28563aa90ee8cbb072c43f86ed0cb923ee2c385910b262f745fb465d83662e4c0e581c9174221fc007801111f507960ef81e51dd105b650a816d0ece0234282865c95870d6c9ce42a98c0e0c94154874c942b05b401e8843011a1aec31788b1142a08f46588a1c942b05b404686bb0706142c01e884326c208dc50a8a1c944318bc45846598cb24ab404c4a1b8b3608f250bc193264d28263b5823c86f70dec67f49c3a3a24ee24d8c507011926b64d68ac3136126562aa899492232444518848f1435263e2b2889092b7247448582e112110d465048a1b1442263c50b83512249238e4ad8073137908ee11d8af106b226ca11dc34f069a27720b6c8e3047605b421b8829123e00f44e1491f8ed63a6248bc9c128ae2c6a487c4d90a0d238e0b68cae901308fc54a47c18ec63012172ccaf0ca508ee0b6823a85bb0b7404c8a7105ca297a372cb1909f62c2a2cec59d051a09d470b459d9c7609cc7b442eb96e61cba16ec8e305ba0bac55f43898b9a1cba124c421011611a20bdc23710b105b60468507007a18bc653816d049205ec372808d01da18c450e859d12aa415c2338463226e13741ed8b9882f705b412487c1007a05ec0768507143a20241c4838518e22552404c03d1086243c1e788091113019c444490f807a25523e0c62f007a1b9608491010f12479c06e86e482f718bc01e817b2192339484c86e5990211a44aa4249849205b46538451143a16768fa94070c124354113808d0dca308442c8c39222d09260468451143a05b46538631007a210c8fa94070c1201bc86a82270dca0924610859d0ca6141c1e788088dcb201c5a08a95007513e627c8c65197113e61ee83f5197505b60c9816d02d6329c318862f011a08f45df84ef01f208cc56e84f906de0de45c687c1063e135483f9117182214bc42c84dd09b2335c9648af889f32b743178ca70c6200f466c8c2110b220a439d8c0910b21edc73784f9091e247c487891d122e1b944844cd982da332a56ec62f02d6329c11e8233011a03e40c9816d0c622b743e0823d007a4a0c658d0d508ce11444aa47c18e5e14dc18f87c095bb05ac11e823301f205b4610859d856e0ab42dc872f10d2173429b8add064a49442ce4ca7811a329c9af808d033608dc42a83830c5e00f466c80ed1962287266ccbbf03360e0c08491010f1203746408c1108d223dc616865299634ac45864abb85da0b7c55d4ca78f6e141a651c0ab0e7d1d2e5e494070ef519765a2883d0e9619747254c9f89b21fea61ac3dd1945258e4b18c1698571d9c602c03d1b352f7e3458e9e97631cac2b24b319662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f647a8891145e1794547433d830208fc51481a501fa041c01e84772636041c19e8c332936435421e8c4508a235fa23bc761047e06646258b8b0cde0acc5c28ae686f706040d2850501fa041c02f805d23a60ef43d98aab10c2161c2c4858b23d232c422985650ec22e0438d8cc5189506e65b28db6834b060408380f10a0e06e404d91c3034a01743ef837b039e411c2c985d70bf613b21bdd1c3034a066483b85b3015e2de443c41b986f6002e00581b886f706041bd8235013608fc514810718be00f42fb80fd01e2017c02e819911ae1d3c23b85a923a61ff661e857a8b53066411a874f007a17dc2d4862d982e15ec0ed81e10ff916a601e8199046a1d3c3ef85f70b52217c316857a90bf0acc86e9337131d18b62fb87d316ea27ca2d4c115007a17dc02f87b3182e30cc2bd858b0666331408d8bd90b5212349408a4088ef060411f80f1033208d402f805d0136235c3a7803d0bee28bc9bc857a86f7060404d810718be017c02e84ef007a08f410e807711ae21bc316865106f6254c56f84770312449c593930f2432179c34289fe86f70dec517895315be11dc9bc885e8c5b060411e805f00ba026c10e807711ae21bc11f8a290a0e03f4083803d0c5a164c348925322fa19341598c4b19fd21be6dd8b728c5b026c0cc803d198a312c4eb8cfe8bf706643ef8c728b674fa483b44fb88023eba237d2a7056d044e2d98112837321c4246886e830311bc98091210302473c0cc809f010a0204855909d007a06e436684fb0a2e11446c087748373347c0c0c46f260244840cc809f010a060495894070b12066474584fa83030664980846f030214143168e4b03324c04282862d013e02140418081224242ac84e8773007a02548e681b91ec232bc45e41b9807247344f78587225617ea0c0c19909f6066404f8085010602042379301224242ac84e8773047a06042c385910b26165c74591cd0a2e115c0dc8d01073630ca0c0c19903022ed268fc03d0bed345e7b092ce91cf03b40d380a7152a239c3a74d0b842e32da61fc6c70bed07960f28c3e8a47148c21043fb8cc61f3c1fd857a98bf1edc8e58506833b00f486e819d1ce904d609a86348267161c0994bb190822dc25a5cd1720ed29e601e8a7888df0664237872b86062da2358c06b015e0c8c59b446f847e342c1cf803d17621cac18486790e161ac411a8199013e42ac041846f1696392a5d8c72b1a160e5c11a82fd047e03cc0cc8d1f0e9e180c5d8472b9a1608d417e823f0332317c685839f072e08d418482fd047e03cc0cc803d012a347ca03874f0e56027c958822f0b2216643038bff08a60ee4224869b09ba335445e4d1f9a160e5c6194d0b83322da25bec22d16f9183603583230c1a37d2237c5bd0cf21c442374d018a0e2d2c49dc93b09d931b66e78c0b1b8d2fae6bf8beb07fa4f92603cc1b0fa9082e969820a84bb0bf488b88290e66191c63683a0815302a412e499f980e267a5f0cacd17c24c4a67fc85919fe0cf47ad4cff8bee27cc1a18f8099db237c09e83df0f9d338e2bd8c17027a1a9c4a94cd9813628a2669c9d906f1330e670806f16e513ee01e84fa99570a348fd4c8b87ce0fcc6da8fdf041e3d1a631c1d31e45312e1b7823d024a306e10e807684ef09dca0f8c4a96cb146420e49db8f3a08cc74892dc8c5b1dcc84e89da89f742ac59c433d867a0d0a094c6db0b16043406b80dd01b6099c42c9073025239244c1862d16ca13ea5f7d10b06f12fa636d8be925c223ac0d5898312a61a9ca0d4be992f21b6c4a98f5d1c7a50ba500ca011e112f664f9857a976b15ec5d9c66313c30fbc46f434d869e0d344f04b35862e2cd495548ad872e08f22d3c207041222b22d2c5a51dde16b477845a58b56169c2d28ef296f701ac7324b6d96da377a072ce1301c92db677482152051097612e815c96d3027c042823c865f0cbc6214b55842e358a5a4cc331d1230522bdc57b1fcd1df66fe877d1d3929e63c289f317990c3e18792b114f12a8666c872494033ba40e98f30825327cc4758fa0824b04a4092484f842a36ba27dd2e10bca2d7c27d8b6a8a5b14b4500884e952f501c6194a7f8412362a53bd087058e4f624efcfbd1ec60a04719443f84123cfa21ec43d087d0b4e78582d3041a4d62215c42b1a2510fe21f8db081c329f4070499f93be267a51fcb7b1be526065da89808a7f2d5429f8b4893d7086412049dd921227ac23e89f0925324a45c1893293ab0c0c12249959d2208f20d7c1af0e76213a2aac555132a28fa2a0c68f00e105f62a0817d137a277429f89d48aa3072c9c790bf1ac9152e2a58a8d1542154453d454b8a9629dc2a38a7e8a9715142a58a9293c73c5c6d08ebc885b3f347e184bd1c69109e213842c83cb079469681e119851e1e11989e3116914ee0348d748a6b14d43c38aa10a762a5a299c5330a962d3a29cc5450a7215445b449f98bda27e2378d16116d912fe27784be8a831bc42a04b478e622d1a3b6c35d22d5180e1af876c845f180c117497180da25c24f7c1a913dd21c6421803d10e12e6607d8c1a94af0c1c64549f98ece27e239cc73914ad2de60cc8c6296db479c5f4446d850211b25a3c73d19a5219e3b08866964f4df49bd49ab80ce2f624d1c76113451d1e3a38bb2900b0b6c5b64635900a18d465545358a6a2a3223dcc5b144d) (ReplayFast.packedGroup 6 0x8d41e387d5110e28a43fc871727da06721e3c58f0b3e01dc33e821d28c608f211ac0b5013601740cc805300be1cdc1bd803d078e043436d80d701ba036c21a885b046a098c5f48c7115422f6221ac10d01b6037411e821d00ee2edc661922b07c90f1e05a805f00ba014c0788a2902921f54287889110d90dee05a80ef00a606641bd8303013608f4603818286f702d402e819900a603ec02f873701de041c04d839703061f5428785970b1e1a541e0819da3d20f9205ac0530332067405a837b188102d60ce8053033202d41bdc0cd019242ac85d88ce865f257411e419d80a6066404f93010102020c0ce8789142a03342c7878a833b014c0cc809f01021dcc041899117f104d62808098824b19ac43540b9829633f456240b580a6066404f89911725021637980b880a708fc0ce8085065e017c02e8135043a01dc05a857500a600f42fb816f12f24f543d48af723920f1a05ac19d00a60cbc09a8085043a01dc01e85f702de25e49ea87a903322d8c8e4805f00ba516c86d8125176e02d42dc92cf046601bc1bd40b5802e516c3d48be3103208cc0fa826b056602d2092c053065e04d401e85f70332516c0ce8085043a01dc0b7897927aa1ea40779247245a1b2446289d7024a0dbc54d419d80a604d40cc803d065e017402f91c922c205bc41985f70e5610d4074823d273a026c58689790fbe060c2bb8bb7033a1594036845719c22ce221ac053065e1cac09a8199021a03749ea803d1066017c0d680d702f245842fb91cb15ee05bc8e4805d047a4e7409490dd158607f413585fb0566115c2dc85e482534f540b78b630bee47244eb88bd17c6206446180b588722a3423a8a8080a704d40cc803d065e017402f80b500a608740428077176e10d48e986db025203a42ba808900d6119c671412980a602140cc832f00ba017c09a80b5043a01dc5db8435046a474c36d83c10b16005c01e810d01ba036c6618129056e28144e48ce2825304d40cc803d025110d60cc832f00ba014c042805f026a02d410e8077176e10d4074808908ce13a41f2443580a611240cc832f00ba021402f8135016a087403b8bb7021a1ffc06e843488930664197805d00a6021402f8135016a087403b8bb70aee043406e80db086b330c62e4053865e017c029844901d2032c21a918f0782161c2c7915f0fa21f743ef857500da01ac229819d0ac910d62248053016a04d411e84350db60aac9ce443580a60cbc11e90dd0892026c2ba80cb01d200f400587dd0fbe01b42b28453086a11da224c053016a0cbc09a8199021a1ffc06b84490782474c2c582b7056609ac1ad823c88930cbc0298199026a1ffc8e080b5021a037406b817900be017401e83e5047a0f646a0880b0ba243742cb9407170e2edc2fd8419089223c46368bea80a70cbc02f819913de0cbc05a805f00ba04d40cc803d021a05c40bc80dd01b627cc05a81350332043406d80dd02f20cbc02e803d07ca0f646a080530b0e164ca0389d711ae04cc5ba8bd893e7463c1e091d30b0e162c2c78ba713ae2edc91a8be893df026c2bb469787fa149a2fdc565082a15a21a1c2d10d2e1de205ac32f026a066407d80ef016a0be41818343043a02144628077024a21bc27483e50782161c2c4858b0b7a43d43ac8233252e2e2c15a43438bf602d619780ef026a1cac10e8085118a01dc092834306020c2405a83e50782161c2c485bd21ea51844d1c75904650d0e197872b043a01dc07788c5024a021407d8135033208d405a83e50782162c6fa85bd06de2a841a18a78816b087403b80ef118a0494042813509d2119c86a80b50d2a276a395c32f01de066404d8183115a056c092874f186517ee181823c89d3494c2c3880b24a642ec2c885930bf613a2197c135011a066439589a3026a06645b4809f26021dcc17e8235065e263c61949a3833226461cb8b68931f4ac4a13874e92f303742fd942291af1b6ca1d867c917b17dc0b786b50b721b0444692cf167921c6a2a844290bf21141ec46e38dc6310a3a4c5ef23010cbe8b18c4301561664958832e8907120c6bf4669a39221ca291c06d0a461eba174d04f05d20b7c55645a98b0e4732276c3d507a60014942447788922c745b6433d801221320d2ccd7030338140e98dbe826b060404d8181047e069428280f1033204d411a939d161a0cf48e493d5087b30bc3e743c797a20dee2288b38867b069409a939d0332060411f80f1046a2c34005843d0af504d60cc8181047e069428280f100161f7c3a4805f00ba235c51480fd020e00f411e813523921b1c35d8af727aa1ea45e8837b067a2bea1bdca5711ea25e219ecb8b0e2a201c448843508aa0f1c46f41358302002c21e80f1047e1f7c02f805d11ae28a407e837b067a159457d89af1f9e36bc09a8e36887b17740c0823f034a141407e80f1020e017c02e8199007a235c3ef843d046a4e743b48b0d08ee13b42b28377132223b48e585a90cd219c422b85e59aea2ce22d4c86115ce0aca276c18100ba041c0d285dd046a1da423b939d047e00f427687171762115c59c44ed8bba268ca1e8c8a88ef00f404a91d310e621845e7943d0c5a22f221ec199030208fc0d2850501e21f7c3a4805f00ba235c2ee8a2901fa041c01e837b067a159457d843d055a02bc5bd8c02887b08fc07e8107087a2fec60189ab0401)) (q (ReplayFast.packedGroup 6 0x8bc0ca842e816b0334064812502420e140c98053108607d400783c70bf602d48e5868f22c23fa436e40b5870a04841e38575029a064c09280c9019a07d481e876d00a6210c045800f0bf6090c86c80cf06521064a399361016910663bb92430c86191c7f486d8878f049404643298db6434486687768487064c1c28121024a032406681f5029a019c401808c83eb014c42183931039053606780c9024a0484029884302964e741e3814d0652090c0a580cd019e032409083850326014c421859b03ea2dbc40e424380a6090a194c12114660ca21e3c0cd0192049409083850326014c42191cb20822334028859b01162b848b090d1232905363b3814d065a410c46a414da6c24342092c3c700a6210c09280c902420e1454a80cd01162552092c3c70a0a04841c2819300a62a645658adf15e2053433581250ac20d7437b877b0e961064a5087a9106e1afc3a3846199f609120a6c05315962bdc3d48fe9078e2bc40c98acb15ee05342b086f700a6141456f877b0c3a1ea454c8121070a118457d830101b649f49f185c288c3014c421858b0c8612ac574846109352bee1c283c715e2064c5658af7029a158437b80530a0a2b7c3bd89c7262a187454c884313ae099c2308009106e1afc1de85bf15d10536090836502992bde57883c70a0a04841c2819315ee15843b086ed18992bde56585050242064c1c28ba70c42164c3ce91cb00a60f1c56f86f7278a20dc35f89d706c20ada578c1930242053a56fc121070a12943358adf111e128c87386f7179244242c98ba7138d2b7e2528385199e1584288833108ce2b6c5d380270b224ac46704adb88c608bc2324acb878e2ace02989549533014c3668a991086288412243c7878e0d7402988430a7a1d9c6028a218d7628821e3c1931e5604841c28053108603240668a9501162b6c2ad83c715b6157c28280cd02420e1454a80c90b36014c421808b1596033c07f8193232a51ec3988a3323962acc66e43c797560f1c2c48e8a95b714140668121070a2a54064859b00a6210c04590631597052c2298069280e315421184570b124732559d3ed22612ab60ed81e11cd92a865598bf295370c2402991cb22561c1402486f1179e190c1df826895330c246e04a8b82e205d45864a79872e023253aca8b1df1179625585e484b309644a3434d8e761ccc43f834c94831ccc1638980945f215412046378c6e31e215fc75d05de0afa50ac15b0cde33d2506d0d11d9e29d2500c76722a91e2e0b581790f1527ce1f29253159907463ce87a903a127c60b591588cbf41b4146865f0fcd27be2fb911b02d926d617c90f4934b014c37f49a3a26e2d0410049918b7617d24bccf7b1d4208546c9496d8d1e265a4aec053048101860298060922701b451449098e661dac38348f980a24d42478cd83002e1fa20abc3b9106e461c0ab48e7941a23e471848cf8f6e1e0447f48cb8b424bc2410c0c910410ba6399946e830f0ba40c347118e221c2c36f8cf0918b2b6c0e7816c918740e45d24043879601040218cd0917b32946df81d51c0922964ab848f1605223e42180090022221a436c6ed251121ae1dd83bd0b0e244a419c4dd1899202e2dd831083d316442c4918703d11f7e8c3805c8fbb168412147d595561c623e8ca9f045e0ee2365c6cb245d1e2e01a810c8ee73c247398a008eab0d6c097472ba1ce12b2302c1730242268a2fdc0e90aad179657e89d68ba338ac72d8e570db647ea2cfd085236e2a622b9c03d10861af467788b106e1020e24c80828ae31e1447545558a2633ca29ec0530489143e0068ed889e701bc61944e9832a0ee224ecea5183a365a24bca9f159511de11e88ad28c5112669c8d4b041234d2016c0330059111e2aa853c887327c42478908886b133422383a887bf0a7c3fa4163892e058c2794281834e06b414043c781da03340648193034e0a0400780670aae239a140c20103fe166c3cc42538502094a0e8d1f115e207421dfc009002201821bdc04501250d661fc83df1a350d3616581ca846b347464b41c18c0e1d620cecc911bbe0fbc6e241998abe1c7a0cac60703fd04a61a68af306b226d204fc09f0802127204fd00d07d234c204dc2c313ad0216162860d0305020e6fa82d8810312ac2b983b880bf17140e0405d913225b438c4053847e026c0298199007a20cc0b78af70bee020c02e87d5013e021404085750ff2060c4668b0527aa035c02f919906ce0db4135823d05661ea445286c10a6e223c59c405f80a6020c04d803d10661f5402e809f010a02042ba8b05033223343fc805f02510206029819902f202043aa810c810b014c01e809b1066020c3ea805f0bee066407d80ef245a0c045828195030623148ee87d11a2e496421781390109027e029803d013620cc04187d519b1020e01e809b1066014c0cc9301013e1dcc2b88081010633ac50a40b9827e0efa041c0530102020c3aa9162816b44e444686c10c09026e05a805f00ba014c0cc819d01d2032405c89a5027e026c2ba419d86f602d402f805d00a6066439b819d23320d9c04d823d043a01dc3ea88cb145223343fc8017198608d48e98c5c846b31747f183c0833b02d402e819900a6017c1bd803d033a0f048e9918f0b16163c3ea8887089e026c51488cd0ff233844eb8be8833b02d402e819900a6017c39b837b0136) (ReplayFast.packedGroup 6 0x7406d912b06021a3c02986cd078e02ac2c182ff045a09022c1c23f178a328a1e3c6cd003a472c12b9111047e0074895868f00a6170c18d837106de1cfc38a834d8326223a12bd1cb0b9e036c895830103361bc447b822d064e170a00ec0db239644ac02982570ed2066c9ce801d053e1e748cd908919be10f212bc23f04ae1a3c180853d069a23048e58053108633343388219078e1dfc42b8c32878f0d3429e91cb04ae3334363876700a6210c46086711959095e11f868f060214f43b3834d2256095c4e588c12396014c4218c9d01a21b5c36c9131044617b441c8a9504321ebc3038c32869b08fc89582a10d1e272c8e5830100a6210c122876719f620fc44d823d06ea1e743d488bb23922b2c4aa42c5819e522213dc27904f612e20e0c23f0b05069e11f80f50725021611f823d044e069c02980f701d609140c18085085e31240e04085847e014c1228631047a089c07b80eb044a03fc07d814d010a0c2c383873b0d260d34162849915a643548c19181146a200a1a6c23f21722352162c30b247603fc07b862b0b7620c45f0414d847e0e5c1528561029a03dc6f280b9162623320a6c23f054a0e5c2b9853c810b08fc055829b11f60214367814d069a289c2178ca3078e0b145cf414d810a08a40a643c7847e1b3c14d842f19461bb411f829b015623ec1e38ca314ee0202042c29b015623ec07b808512f528d66db845115e925ee14d8ae9073e0c2a042c23f058a02144449137044e25ec3188bfe85ff08fc3178a34829b08fc14d81a7047a053417f839d00a61f4c624824095d328441e3862f0bdd25260298948943308fc0c98a1892ef00dc4d2449392ee2d5c2498b52898b131426384b88e6f064c39b4acb8ece17ac029907101b651b4565845095c31ea411e4adb8f52501c56d4adf8c321ea47544acb8bda320a274ce391be2085469f434d847e1014112800f069a13a254cccb315792a5e11f8cca8997132c25c4a8b8b762ada541c05320a529c6116915294d734fc6ab82891b29298e11f8225177608f41cc839b119615aa401c80314c63b0c10a8fd894c7084410b8ef29007359c6f382131b650a0e11f880284df0a0c13782851bd91f1630c87c528b90afe2f382be948300e422b497b847e08bc27446378f2a203431b43c3889e0f0a239cb0b12f611cc5964a338b9e39c2106c20d2679286e6f98e03020e07546504a09811611924fcc51104a1276e96a81ee93734354823823d06522dcc972472390de08f237acc77220d12de391881886fb1bd41be84cf096e405a4d0c0530dfe356c2f0496b969a2d6c25f84cd2041130e5fa84c909863f4a310d34908021882457c3f5186910fe31886cf0bdd08361068213087d0836740820d1d65169e96b838282772e3c2d388930276083c457491798fe342c66348bf85f63742309c0370c8d10561e0858723d50f0e6b483c3000e00246c4417582ea22fa00cc01908290f1e3098b1482ff05fc1e348cb82e62a2a3a0c1a7119509760cd825c8a8b033c4d045338a8a14ca193c741064d0aa639882a891f71d0c520482181ae208247bc04d27e500b61d9802c8bb71d045a3418f8322014c0c74387870e176a46ac0f7173101c695e807089e3327c5dc42eb8e260baa04ac09509e10e0e1c188f6917f059c4b54415801e1052193c64b064d221e2cb88fa8f8b17343e242a98e7a0aa219fc5b9067d216e1da8a7c900722240ff435382b6064c1a9453b884214ec20d47d1991a4e323bdca9708a11d561b387548eef064c443417d8a5e114c0be462199520fcc65043d198c63b321e6c9170c21021e3108463079a0f442e6808708ce09045048d9c8e9731d415b474786360ada37ac37d14cd1b8e04c82e714bd1b5675683e71d4d1b16159928323c11afe2dd911a8c8f012403045fb806e01822c1c775085e023225cce011cc608546a6441984e225e21c2c9b908f2123c541416b82e605ac0a7404f8f3a3a4402789da86ab0d545388faa86ab0d547ce84b91f190d5681d84b51f110d163b386d883e345cc87b81f08653091411e861b0465090e11f8392824b0d545358345069e298a05ad39d0489024e0c98053070a048409280b504860ca40858799021a011c18486bd0a7a210c45886190c3641c404943298486049405a805310860ca40878c49016a04941948195021d0ca60928419048602d40bc83290326516c090805301de436ca398be30b060cc41198fe9117d160e09280b5065203bc2c1835d17c6090c0298843048a38fc4fc458381de522220cc329016a0d8418382b6865302d40c99199048602d40c981250d920434087945b02f216e4090838500a6210c6c3866b17f64fb433e86f51c1a05bc838861b03fd090e09282431d9e4ec405a885b0a79090e0928121048603bc3cc832908321b54198832d0ac3089c4564419865202d412180ef0f3204841c286b90d8a2c141e38331032a014c4218884878f019c3e8432980a604941848843065216642c5864317ae1d9c29e4329832602d41218053024a516c18383bf04cd090e1838125032602d4a2d82430dc619aa121c125016a4f6c06b80d922c60c24183819328b604841218d6d06520cc439e93ed039e3a3a194c19504861b14184823d045218ca121c30900a609140928582832b0c2429e40b58192033405a830901d6286c3cc414d80ce))) (q (q (ReplayFast.packedGroup 6 0x5224447811f0d6e055c16a874108820ca20a3c0b302b6199c3368761028e014c06681530e160ee42d089ea82a7064ca31815b0ec21c740f8835302a61ba43ac81c70479051e059815b0cda1cec3a186b7108e45cc0a38141019203340fa935d15ce2462059c6b90d922ca40594ae781d603a4076808c95a703ac2ab4acb8e261c341dc49738a1a1c5c914428183262224140496b88522a5a118c2310ad5014602881ce897f12fc5a6896b070e3952452c8a5090212144b94ac58e621d8c921434f869e0f6a550c397273917962f28784953716e4315815c952b066c8de4a858a1617d2489c069122506fe9af8bbf02b64f2c2dc9181037e1c42537c05320e1299e0fe85a70d5a16442cc80db1825299665e822d085d294e9308ed0885b13a465d842c8987130c274475787b2117c2ba44b1980a14f219dcb4520fd0cd619a8a6f14ca0cec54943ed8d4245a43ab435984fe1c944c18abb271509f625c8979096209f476f42bd9b960af41fb8358857b0af41f683eb1a210af615e8fdc8897112c1e8458d82de1a241a242bf831a0afa235c0dd09ce1634235492580a624942478a52938b012c54e47498e9218ca24fc01f093e27123a4c749149f1d8c54b47b98d9216ec9af85f50bee1ee430b85cb0ec61c4426a83b90e1a30cc51dd0d508a5283e38f8a0f0e3112d625a837d1ca212e251bc449041e08546f54a359cb2351410a8df8913f0014670427f971209fc25c827d12f109fe13f889e896b0df453384b9096a393a514c889153d0f461e88bf2944f10940838a271452463c1e8caa107a128a65138425020e31aa513c1070895268651481d303c23cca3e6ca2703a607846b9444b8f9a2684513844b14533bbc0ed8e76944f358c0ed8d4e8f9b0c1422587cc9343074c0f08d7308963cca11fc23f1341283611f8a36939708fc73341f5847e07d20f8c23f03e1051611f8144922708fc4894889847e22220abc23f02ad155611f85548e2308fc3884833847e20ca041c23f010526ae11f8a0c8ae708fc2b948f9847e23e2478c23f11e1125e11f8496931f08fc5ce485f847e217a2f2c23f0bc925ee11f898e817308fc05c46b1847e1ac2306c23f0c1904de11f8136810308fc040496d847e2df23e9c23f0fa50c3e11f830e929b08fc66e4625847e189223dc23f08f5154611f855089b708fc26d44b3847e12ca4a5c23f18c9246611f8ac48aa708fc2a948fb847e2b9a278c23f09e123b611f8ca291cb08fc4a642eb847e0baa154c23f055115ae11f856a91ab08fc47648c1847e3a1245dc23f1771223e11f8df4911b08fc640461f847e187a19fc23f067d219e11f8dda90af08fc6c140af847e02ba0a4c23f0291214e11f8b628c0308fc3004845847e33ba41fc23f135520de11f8b0c904708fc62647fb847e2eda38ac23f0e291fe611f8a28831708fc0c547e9847e2c923d7c23f17411e0e11f8a848eff08fc5274051847e0142013c23f004d1dd611f88448e9f08fc41f474d847e20da39fc23f10451bee11f87fa8de308fc3f446df847e1e0a361c23f0ee9126e11f849a8d5b08fc3a74693847e1d3233ec23f0d5919c611f873e8c6b08fc37d462b847e1b7a2f0c23f0bc115de11f85768aeb08fc3fc4537847e15d2285c23f0a6d133611f850a895708fc25540b1847e02c2023c23f008d113611f844c885f08fc2174429847e10a21e2c23f0789029e11f80a6877308fc1dc4183847e060a265c22725d5122e116932488c308fc5b34407847e1d8c375853687b7252c2479214878f2efc9e542a385461fd21d6c6352352459c4728b4e8727014c05a4387899a132a1a6d0e7047e4b1437d426187c2237a12bc28b097102ce02980b3075a265a05ac48b1232124451d40b380a60eb411f8053287602cc02988430cda199c2d0895c81672dc405a401d803a0c0434780b3132e19b4895864300a6210c8e5943b0a0a1e741c38257273a08f2059c23f00a6210c00e825723961a3c2e7839310921134433401d803a44ac1a68643111a08fc1a6912b04c200745d180b30c86095c9ce8125289e472c180868f07261dfc3ce93ed17f6214c47b8a29080d0e4e12b939d0a790d3612b939d06021a3c0298461003a095c9ce8261024a513c8e5912b0d1e014c1a686cd0f3a0e4c12282ff0bda00243d98b06872708fc1df82690e7e284c0b7434d84ae4e74180868f00a60d14122426184c2095c9ce83010d1e014c23091cb04ae4e743478053108644441a64261a256098400e867d0b0e16e41c983c704ae4e7400e80db239644ac180868f00a609148af87670efe08ac2e18103064d0f1e2dc85bd003a095c9ce8093133e472c180868f00a609143bf85050f3a101a1c9c257273a472c116823c869b22c41224257847e007406d91cb22560c041e3864324ca095c361834d033623341158393172a15aa1c9c19b22562f7454d434da256190c00e8053069a1b1c180868f00a6024c5bf8b310489095e00e83010d1e095ca1d93e70c55095e11f801d22560f1c321926500a6210c36083db0336095c84680ab20e20e4a1edd12b078e190c00e805307b60d361b8836f04d22f7438b834c87b71a3c1e386c12396173c895864300a6210c2dc815d07b609121e3c01d06021a3c33883c711d21b643b0862a8ce30074180868f12da21d4315cb7f0b07024c1b843c7a396) (ReplayFast.packedGroup 6 0x1fde08789f10b6e17dc01b857525c20f943ce83f107a112be0298855243e066c1d0873502b612bc029800f103a3e5c91244af895e1fdc0cd83a10e6a2154029815b1866489489b905708221fea257c855273a17dc0308acc815b4e7442a907303360e843998053015a17dc257879d1b9e02d2056c0dd015a13aa0e5c1cb046e0c2a320c6c70e5e0f1c32084070bed19262e684d7181a0f4c00890e70b1619245df93c70d8521ae363872f0b9a172c8be44df8b9a137a434cc3b05e1214e02984af895e2572423c0db24ad206e1cf8244902703ac07b828290233a4497245a1831e253c4d9454fa0e6302c1fe8f8e850f25a41128b72850b0a1c14284b882a7210c2d0815288f700449a844498be60f0e85f850a877748a487743518d862a1219dca37089237fc1038e10833b222423d409fa31e47942c284ef279e47b41de8c570776027c00485870b1630c42538ab3243e20f4a2e86190ec61d9c3b583c308d2229447b92b3033a195419d84850902261a0cec54f19aa067422283508d071a0c15f47ff86ea30ca338c3b9063619c22f2c26d0bca23d22c2d1e510221ffc8c785851a4a100480d481189ae21aa19dc03d067625842478b1a8fff16148f2918f077a00141dd858707b2135c3ff8cbf08023b6a3ffc7ff042a374a3ffc401042a323a20cc28b08311f0e136888085c722e43e182e282fb2eac0be42038f52080a3f7c5cb09991f769e384628aa31ebc09185508eeb1414873407f80fe0eaa171c91d12a20b8c4a0476d9a7a38bc10a8dee8e8302342dc86c713dd1cde16e85688dcb224437284be8e4b1e248e7816c8e3b072c3d7926718a51c4e35a860115351c2e385825712f91c2e65a8d2319310bae17583f516411b9660684d7002222ec36685068ce718bc01e8843116218c439f8e2305fd088601e884319e9045e08b81ed044117462e8803d0ce6240228ec51d11e11ae642486c28ce7123c4de45d1937e014c24889008b6f059ca43437d9e1e3eba1acc4a50f6e4212189c1db1cf1037e251881b11ca004406f8f9f05b1026e2b88049033619b408690db21ea035c2c9809b21ba11bc33a87691355026e0cd8571021a05e4336882f21ea164c42985d30bae161c86d823700b206cc4eb88d70266089418992e111d6026c0d589cd06b10c4e2c3859311ae04cc39280990ba2266c102831306fa296c54789ed05ce16da189c39b0e2a0c4c2b24571809200d4030427d819e1db4443409b89de19b48e090f50b2608ac86d819b105e09f41818397013615c213ec19b10a613bc336810d01ae11bc47589d704fa0d62336c19b01b6431a056c0531086037484c90cf021a012c83880ac8ccf1b5c555868f18a517268e986da88e318642e443f7992a31fc1098c8686d737e42688ee686a71b9427b8503161d04d609a8c0085d73f841f48d1485bb450c2b242d585660d8434942bd954a123c16e42578512095a158c90f07710abe9198107007a1b1c2dc80fd0e5e2efc1df83c70c2e172c099886905d6135413582ac84cb293c33c4219800a45120a3c1470ce2005c08e80ae83d33b1412041a988ee06620abc1a9021e055c0f49173142a06fa0f4c1a9021e34cc4088763077200f41df86e70559055e01e83bf02ad06a60d482e9181232cc69982ae8353032c06880cf142a20442dc81a9037e45ca0d4c763007a13541dc86eb0f6605b407a9071025e07d20abc2b105d2302469986e682a71fbc1bd40b78e1a02dc0a987130b86055c321866d035208642d0823d259e4f9a0a9c0b70cda1c3432182a104ce00243d991db0e2600440ab908524ae508c42f831719d902de0ab82a10e2e1c4c32181a9016e476c1b2826503d2054a132c2a10c8619ec15080b723b60c5c2dc85bd03f71f3c1fb857a82a704f418b8b8d226e0e6444740b7816e0a8432180530cf6054c0ab82a10e261c342dc8265062e07ea132c64304d200441df885f057907ee0b1813c816f014c34c8acb02ae29f41509069106a1c5c32180b7094e1e3c22e870d0e264e243ba92e5253e22dc194415780a602cc0ab82a10c8607ec64e826906de002400880610e0907ee1af871305d6366a0abc05303f6190c150815323b60c5c389870d02ae2b2c3a682650879055e15091db06be055c30d823c82af055c238426589ba23020abc2a10e261c340d4921f0c324f4c0ab41fb82a61c5c22b415385421c5c32181a90b7a07ec13482651a4e002400b867b1026054c22941fb83f6002489141fb8c860a8413385bd0e261c340d481fb043218cc2e18a9683f7190c1af85bd03521f7438b86430542099c2de87130e1a06a42e181e9172d06ee43f909282a71c4c38685c3108235e208ec22703f502ce0598365193a190c1b6871704d2002400881a90eed02ce32180b30ce6054c134811d193a2c120a9c12121b202cc3398589032644dc4668d86816701dc0dd8b930a1a1e6403b864301661d8c0a9867b0352086438583b9245e06ec10e82d504d6064c62f87fe85ab00240088736843b0b3c2eb81cf00221a4a0a9c86d193a0552059c077245e393203bc6670cda02cc03b815283e300f4421821882a702cc1b5870d02a62b2a0e3c0272849054e3b0866f12d610dc29e407788ee087403b85a0828f08a496b40b3812602cc3b0866f0cda199ca31814712e605543858b9302b6014c0c98b051106)) (q (ReplayFast.packedGroup 6 0x20148394731a21613522aac61b116913ee27d8cf88a470bbc1ed421d8e6608721b2c7310aa90a1639d875e82eb0a14473411d8c02148a059c17302e90066003801880670d94059402d805a00ca033c06702391ace2de86b28fab059c46546b182e61ac2306c1730c191efe01e87be8f5725ec0c1430593420c123b0c84318e9197e268865e8aab1cf42aa47118b721c423afc73310650d0e3b087d482b7036c1a140a982b602a226dc26d0ebd118626d84608eef131451c40b981ee02e2358c1670d6118360b3860c86270c4c0ed84d107a119c64c082cf0ce119f613a828d1bd90df6206848886270df433e81e10625076e3b6877703c2076c6f447779bfa074c7044765897225e4139827e8e57004c88d46e9945a123c48a453194622442240c0530a622acc2978843243e186424086eb0ec61eac20b907f0c564f4c0ae840703dd1206247848112c2151c4ab46d9a3d21e740b645318a6200f4240848d118d14c6240848f12b214c44ab46cba926305a101c8a10832080c6b346b58cba1c7233ecaaf1de1187651e80530c3919ae11482010dd20ee230ec48f123918463b28603230a1c6a059c66b007a02cc659442d83364c9a04fc42d007a027a216d1ed007a043c01b842c8c1f043c8e486da8bc716149d6808c8b1f07cc34d43f7872e2f92108c3f7122e08541088d028037006c54f458d8e7625ac174454d8b7a1b2a287d40108a113062a68d430c210cfe6f082071ea9080e13a8d52828b39ac839413b965e50a472384c92005004e0a286bb00a641c48e484cd067e1d9c02983bf028a14142f6896f1176210c51085eb23d21b4c363801323922b7c10191cb0d260acc09d82c588720694697414580a641c41df91c90bda051435e830912de1334162833f8a2e2552162c6bd0ece2b8416293d50df65052162c8d127710516029801313e247242f5801d21b60514194807b23d233b20a2c0530bda25bc3b391c90bd6210c19f86d9068e50f43048b17102d02b62288816802703ec07e801300a60efc01a81450bda210c3b3834700c201240568ac30bc502b602983bf20e203ec07e80f5006a1bfc030804701d24c5c05680130bda210c3b38347028a033c2c690e7025e18744aa414581f603f4009858d00a602b48e4803500c2011437f80e9262e03d41df867d0e562292009c03500c2014c07a804701fa03ec2f685eb0ece1ad4260859910ce18042268ae5002605141628bfa898317ac3b38843082718bc54d40ad806a018402980f5008e41c48e485eb0ece210c23180ad0d6a1c4c3008619149102b6029841301f600d403084630092472c02280fd0bda1d9c42183470c12368c05644138826014c1df803500c20514069441380a60efc83880fb006a018407a804708c6012402280fd1086033c3078609082604bc561832888c7472422840ad815a08f220ad3c708d100a6047845f010e0f62010c021206200b401984c1111e22048e98029077a113c3d991c90b0e2184287841508c5143e2609031005a00cc8e491d310c24ec41954029805a00cc81891d3098200841e091c9231e161c2c4858f10c22aac287802908a64ec43bb840d06551dde1e0858f075a0cac3bb8011138900a6014802f0056351a014cd61005237ea447c4ef098200b401990310b9200b401991c9206122067ca802f179521b60298f96898313040ca484f8b7a190c0f844c1a06200b401984c123920084083912328c11306818802d00661d9c26044f7926624a427b8930806700cc6ac80291be5045e3d687cb022d13c6278897e903b454c633406da37601b40c146d98772434419f86d8902f487ca2e89548f7f186c30c92a88d472bac0708b008cb7002437845a393ca280c32d89fc8a8b1e049c784688987014c517442d956610b490f447f9fa23af410a8dac885b00f49d7432b80a64892191c32b00e108ee23f8b5e8273103c6e640e180a6151411d80370f66162c8e9810100c2178402280e1056a0be44e583231865038666f89770a8a041c09c823b23a6472421684c30d461e1407085a28d471c7c4f68a931ea6278c37e9034885b00dc03089770a8a041c08080ef027208ec1de91d3089e08fc4f384e7085a168c49784791501168e0b187be827325dc11d91d30a8a0c1c18080370f66162c1df82670f0a0ef40ad8139089e28241c241398a8a00dc3d98587060243d411d91d3060e162c1df82670f0a472418381070272130c4f68a891f722a322a2c0370f66161c8e991c90a8a1b6c20a85a31f820f9c7ea45a3806e1ecc2c385452392474c36d84152392168c75f83e71d69105620a941523d1168e8e491d30db608ec47a8c1f109e00dc34e87b30b4607841f38215102e369a2a2d1d3239208ec15b88f50132200c61086a1179908ee8e991c90a8a014c07e80fb0d461b6c07d80fd19be31144cc891d00e608ec2214545a3a600dc3d9858b2392018402280fb01fa033c2a286a30db64fd240bd1d31b6610546d4881d0c6f18dc40b481d81fa13a211dc23b103a47246d2886d00a603f42748a6b055e36cc2688d2e864f0c9c26642af855e30fa436c81d01fa040c07882b714ae0abc2fb481d9b5647241f88da484770ff46d741298252140c11d47fb89d23d6c14482731d291fde5e684af1af63bba257c21316a902b60cd8855273a12bc00280ad0fee00d401c909b17c1) (q (ReplayFast.packedGroup 6 0x79c496893102c2016430c821f04ca07ac4a582d283f30264328805b03f20e040f387a310561aac342835c87030e042478a46870306d42478a5e86bb014c35486ab0d5e297434084ef152a1bfc53941f9813219443ad81f9148e06d452f41f98e4e016c0f3879f0f461eb441583810d5e140449240b9817203cc0838303072e0bf4184819b05b607e411b876b0f0a30e4619880306ba0a0c32c935f182907e611b819b00a602646198e89050622249af8c150c2207e20e4c1c9009a151205cc303046e0e5c3b582fd0612066c0298443073e03bc83883bf01710e7e2219163237a23ac97085e50c5e2d2205ccc331006316c0ff80b926be179404c869f0fed0e361848397046e001c3b5838d18660e4662d8632871b001c9af81ff18650d763b587850c06098a106c20d07ea0272088c19b02210cfe28984cc866f015c481432f80a6487a131c2630e7d0c86344864e862b0c54029824506420c5457043219c960f940298103064217843fc84cb08790c8602989551c960f94029810713f641c418a8a490c2a4ec4329852322b50c56190831513f50c861f281071c950c560298e4b10a62f1c3b582db046e41c421b8633107a130c24b848b0fc6194a16fc9c9056d06e60dc843a84c7098c3df87d285731e0456f428b94f6123c495423b807a210c35e88b0812b014c390809504762cb2140d0db135509fe06082759126085453f40c78ed24e4a060cef304fe17ec80180c107e640aa060c27501fa12e480181071f62095c14080c1203a031c1ee900e850309d40838fb11bce09fc0e981e11e6e40ac20288a884ff09fc0248f370096403c0228275020e1fe41408fb104ae074c25c8113200641ac0608791203a1e6c47e82b9057625e43268cc521090a06025900f000a45141f3902a84ff03f413ac275239240ac81383eb12ee403a13ec0b5275e194a13ad00307e2409a120c75f0db61872117cc9909a23322101c3d307aa164c9d341f58156015c06941ed8e7a1d8c87b80b70e310646116819114c609341b78245064218c42b9896d0615064616186f314ca437a0bac27f0eca0a2c33e415f82ea16720acc9c109820f320a0c967182104fe30f81ba81cb006c61640cf86de1cc41bc40cd81322b2404c8ad515e5032632981ab0709021643093b080f3015c0c99199010a0be418182db00a6032406680790eba04fc3ed882701ca0c542f380ce827f423c1c78337128903963ae893f1272242c847819108ea0cdc2f387d7127a49ac3e5886f0e521cb449189f503da057c1c84079819a032404282f906060b6c029848f031a485c3eb87ad01ca2aa44ff8ab9057e21bc3968a4d00f21e9a072c685057e033e3918652819b0be418180530e460f6a064c2f9060e0c0c02980c915de123c4a840c985b603243919148819318744c28abf15a211e40c6833716760e3443787d714aa475c3d681b503da087a042c4ef060e015c0c98085237a058a042c303060e0be402b819300a603bc8cc9071010a2acc06680c9047903368e4935f0149032619580530ca641c41df83fd07e213bc06480cd006e15545f68280819b3b344f98591131a08041038f488193337c82383e4810b0be4181872280f712643e9405781920334573805700f61e642cd823d06ba130a03dc08500ae2b9c06780c9019a064c02980e50306166c09f837104fa090403d85e1178205b203dc07b027e052c57381930192033407281830b361ab40678209010a0dc4029824106661b2c02b827d02822a1c0e381f50132056417386e314c2151c52d415982b2390c4fb41f580a633ec2f08724838f1064101407b819e021409f837115ce064c06480cd01ca060c2cd86ad06661b2c02b827d02822a1c03d867903ea10640e388930c3a0b7c55d92af158107d63a1873b027e052c57381930192033407281830b361ab40678209010a0dc41cd80570a6a07d4278852a838f0b8417684190b46224a03dc7430e7604fc0a58ae70326032406680e50306166c35680cf041202141b8839b00a6090419986cb00ae09f40a08a871086022c03d81c7096625fc29a832f045e080e101889304ea2252197c419045f1adc8918cec8413236c19f8209042a36120a0ca91105104fe57381930192033407281830b36015c2a540e580ae03340c98053108604fc425822f09860e8439980e5038620a2072c085019e04fc117939d0cf2015c6fb812302822b9c06480cd150e40dc04c853518663084072880305021a845ff84af205108be04280cf024a0396091813f0282021402b8ae7019e03240668c33050216645fd87c30a6a11fa042c05715ce0324066819300a6210ca31823d048a166c2ab80330ec6060c48c800f027e45cc3358c3280af02141cf82fd072e2b9c06780c9019a064c02b859b186602e60b9822f13021eaa02bc08505fa0e5c4198085072e30cc07d8ae7019a014c4218a1900ae021417e819309320f14091811f073e0c2407f80c905021ab462d85990c0e08dc37888c101ca4892042c0cf019203340298843047a09142cd8ad30c360f1405c832f06521834042890922a902e606480cd047a166c00e80b9100a20ce7448c32900b033c06480cd047a166c02982450c363304194808522a909f609f814b019e064c5b0827d1299152e261823c83eb032406680cf032614bc29a854b024629a40fa475fa34e) (ReplayFast.packedGroup 6 0x1b8c0c0936e82af00f40b683bf20e21d8c44c845708a214bc38a84a708463e5c01a814d18be28141338175058905362db89f1103211a4a228027140a099c1cc8175030e300457c40f780d201743b18a850e1e053422b91c9011a0174317806901f61d8c542814d0e1e115c22986ed21aa4724375873b0c5e1d8c3928233035203da0a6c5f50b9a1d8c54286eb26be18bc01e884305fa14ec40b40fb8ec616e409a870d150901a602e803d108618bc17e80690b7204d49af914b01f6101c2e6853b2296173401e8816826b00f44218849085103ee2dc862f007a210c3b1935f22962a1438884070b961bb422b8bc102aa03dc07d406980ba18bc3b1803d0442219438d82e9196601a40cc80f701f605b4228907121aa145c42a899481f7472404640f7a6be00f4421850701ba03dc2dd90b9228a196c49d40f7807a05b42289071077e145c09786fb277e1fe42e693aa80d308849af82e90ec61c6c432805d007a01a427791e502da41c41df80fd084221544148db70dce057c15a89e914b224ac04c8a6d0d0a0afa034c22126be32cc3b1886500ba00f4421862f05fa47940b69071077e1f0c21081571b6e0a2a02ec05d23ca01a407b8cb305d21d8c38d8865029a0174317803d1086211417e80fb041606141df80b9219e213409a86e7056906160a680f708860ffc10840fb8c5e00f4421884526be0bf407d90fd262617348678f8714962f8207bc14d00d20174317803d108621143b18397030a1c543878a850b7603dc2ae821f01f60a944188de50d322f8210fc62f007a210c42287630e1e2a142dd821f1032229210fc62f007a210c42287630e1e2a142dd87150b96144410f88bb02c63e1c1df8d18843f00f4270881681ef18bc01e8843108a1d8c02e8069029a0e5c0c2870f150a16ec38a82fd01ee082c34c93c11bc9082e01e820b095200441df8be0841720640d540f78c5e00f442188450ec61c3c54285bb0e2a172c1cb935f05fa03ec15290fd26261a5407b8f8723a222320c2c03d108621143b18731221647941418265054a1c1a0a6c05d23ca01a40c2876310ca053402e803d0c5e210c422935f017203fc2b18b050c0a08f20c2c14d01fe00f4083862f1086211438a803b0e1e0e5c034805d030a0db41878299047a158c28380f305f2137426c886f0a5a41643c341858c5e00f442188450e2a172c07f83970a5e041c277935f05b6379434c82c7020a06149648c29090a13da0c2c28523a23e1a0a6c06900ba18bc01e8843108a4d7c3b187190dd603fc317803d029a1b940d5414d9566092440b406980ba18bc01e8843108a4d7c17e87630b722a6c20385cd0a7618bc9af803d10862a6c2e685b90fba2aca02ec62f00ba01a209ac8350e0d017601e8843108a1d8c2dd8a850dd61cec85c91c905fa45148e7800700121bc48be87b909ca058c221871508a601748b18d7480d318bc01e8843108a0b6c3b1845708a214bc2af81bf0ab201a42088135077e041c07d86f1017220640a693c302c61ba443b848f16a62b8c3418b42829b00f405c8101020e0efc2e693d5004e1a54187812e826b115c228803d0c5e210c422855900d210440df821f041614bc05c862f007a210c42285cd27564d7c16d87630bba0ca454c8201100e0ccc24b814d06c60c5c0138681061618ec0c2923b013213dc09a926b1455082e317803d108621142e693ab0a0e137c1e784dd017203fc08284d50076082c4dc4069a6be108ca1f800f00d241c4870849b26250036006914a865b316438a430f86c632ca181c6990f390b46838876101d200d407a83df009608fc168858e85fb164c2cc858b0efe2efa169c4d1115d06fe38b81be85830b0497f848d0583014c4ba848f16a10abe02b90ee85370a9c5658372850712fc0d5427786022dcc1d74265853623b212cc05707bd025627a80948407135c1014245a0d20b2c28e896c8473012c42f421f8f5202e411e420d8a6200f424142058c62104a0fcc07726da091203bc84300ee07c63a786bb0d7a07ae009808c80ef01dc9d8861b08ee276a0f3c05702a906ae02988a482c3015c6aa410b95361b048a540efa236437c3b3825903e2170a075c4ef22c5035e11588cd00a1009e013875681730e5c619809d00ae066c0758303071a08dc1cb82fd10261ab42cc860714220cb40b98576813b08dc1cb876b06060bf40cd80b901ae17740b081eb013a18cc5a2861525824b5a04ec16101ae0e5c0cd80ef0216027410240ef82c2035c2ee838d072e0c2402980ef0dfe06ac0b18204835710dc275409d81de100c04e416181ae02e41c68237072e1dac0cd810701e6448c2ee86330c2a0a0c11c40d781720c0c1c68237072e0bf4184819b02c2035c0d581f9020e03cc89181e7154d07e60f582772296173460791c9136d07ae0298d6d1b0e0efc8b141e7a6be0a0c61940d78612058405c8303071a08dc1cb82fd0336014c0f381eb1ada476c32180d7077e042c90d91870dda0c3a0f5c16101720e3411b83970612066c13b8cf7055e4d7c41d80f3050608320f3c05309de4b8406e91bd077e1bfc6b69385229609da0b0c30300a610e41848303013202e4328838d046e0bf416d805303f205843578501125d058617e80530606249c11b8921036a0c2404c868501720e5c3b5819b05b6209441687ad0f7a1e9461b86870582))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc07b82cb0d7a072a089c0990166078c018813b097e17643c09047059223dc089803d1ca60be40c88213232106460a48190822705142ec88f7039a01545678819097e0ee41b2839d0a7902ce0e98d15194213246864043802a041c40c8e070916012456780430bb223dc0898145016628320a2c0531035044e2ec88f7136a42949da8049159e122c40c8e53141a02cc3b18ac502424642021c10700860c5207bc819097e18d41dc8513118500c601884c52841010e40c84bf01ee076200ac1b3034a07541178145002a12fc40c80430226282c0eb81d9865e014c1df816f0a1d075e40c80f7097d044e0d981d5002a010c40c84bf03ae044c72281d901ef18bc318863500a60efc07b88bb0de2138419f41d982763904109853d072e50b2089c4c9027608546dc40f7877e500405640439a1a4dd465340158226075c0ea81b3020e286c45e8d11194e1b4c2678d0f19d607540eb8d110c92341c2e383a51a26068431786310c6a010c25284a123fa33a42848d0901ee18e42fe845b0029010e0ea81d71a2218c43248d070b8e06cc26984d9099a144c99b8ce900860c3400690bd078617d2021c3a508da094c2ff85fd0f6a29d468487ed175611640214145845e06cc66b8145139e0c4c0ec805318c218bc31883bf041508be0d281b307ba08bc3b68cd7028a0c4c26886491f3508be117813b042a1dda117c107117a08bc32482d305d508be43d84d10c41074e2628a42834b069404c8107045e07746df828503a63b32142c099020e08bc0ee8dbf03660a140a0864914a50a1604c8107045e07746df84d11bfa074e32484f8834b44f43b6407f83b205b401e8313034a01fc0e98099077e0a4c1428a3e85270e1c14982851dd90a4e57f82858c5e18c4105c8bb0de2136419f409984160dac764407f83b20c4c0d2923f050a095c01e88a701320d64362807e81330acc04c86e305ce123c493428582da00f43b383bf113618bc45d41d986260694149828503b20b1415f822f03a633442688c9a845f08bc65c42c582de014c1df832f056227c42db90e7094e12fc3c1855916b90afe0ec82bf194d07660ef81d9247d0afe11781d319b50a1618981a5052605bc3b6814500a60a14158c3bf0ee90a4e2fb8312850b31842688e2c850712048824125a1aa0822090c99f0242049213dc6a10c3909a6159928317e22cd2133c5bb0bee1b3422440818df2020418f82b484cb0eac03f880e8493175c47b41f5807207d210cc219217108ce47b857684431dac1c8421f8ece08ec41e4219951608645ef8344841713146f984c91da102f605e8eae840b0a241388e2080d701ac40441f1856e0acc1ad91e0837f014c1df41a990b20c2c0a2418793be09ec0c3419990320b020c3c979052638620c2d3691c49057e300845080ef014c421814d00ba16e403b85cd0bea1b040af810f19ca2f040c2862f02da1c4c5fe41858b722adc03b415f8b9a004c2f94077829a01742dc8077021e057c395831080ef06140a680768303014c7cb878b08d1057e029814d00ba16e40af91c912de41c40c289f108d206042fa85f70b96133428b8ab2830b014c1df85b912de210c01a8a9d030217dc00683c68303014c009922482bf014c0a6805d0b72043c6728bc102da1054912414d8d92053402985ef13aa46020a6c00d00a6210c36485b90cea484c10285f080bb01740a686c7078e06fc22b414d8e5e1b1c33a8ab30e5e165c2c986c726be0e242dc85f71b9a101c29d413598ea1e2203bc08d0e820176891886b00121902019c68f21bd003602e85cf006600f4421800d2296185409a403380ba173c03b88f7281e00ca03bc03d108607c2019c76300ba446c2dd862f26be173c01e803308ae114444c88b300ee1c540a693890846003c83881cf18b24c4a0a6c2b915be0c0c5b9407780ba446c2dd8451116630ca019c0770306053438f876300661d120a6c05d26be1d8c88d85bb0c5e01dc0a68801007a057c1dc86eb030221e442b90711439060688d85bb0879057e02e80330c5e01dc0a68399047a442c0af86990f3a2b7c559415fa23616ec5df935f0b9e436c9a8904710de1a6c989800f09b2107c2ca414d8ec61bb426a830f1966298c19882cf08f619c203bc76300ba446c2dd862f029a32cc18e8076829b1d8c02e911b0b7618bc9af875900ef01dc15c8adf08ce2dcc3ce8699023901de9c4843c806701742e7803d00ee4d7c88d88f70b7600cc40094130326060ca08903f01f721e421e40f79a4210aa034c5cd007a08f4408832880bb00f4421862f00ba212400981c080bb18bc03480fb00ba00f442182fd0ec64d7c07b85870b7605b483883bf02ae057c0c0818520921bac1dc87190a5e061c2db8595029a107a0c3c3bf05a2240a0c2c1ab10322ebc256418180ba03dc317803d10860bf403480fb26be161c2dd815702da0efc8388763094e22ec37583b90e32138491c881682bf00f402e80f70b7605b41df862f0ec6057c37886eb0561057e02e80f70b7605b407880fd0c5e00f442182fd00d203ec9af83bf20e2057c1878a05288e080421e415f80ba03dc2dd816d020603c407e862f007a210c17e806901f64d7c2c38157077e1d8c0af817515662604a48944715c1057e01e815f263e0a2a0afc16d01e200f41df876302be26041349447062e10f20afd1170872) (ReplayFast.packedGroup 6 0xf41df9071108630cc62d81ff040239fc3188077008e2acc4b48f970f524f6400294710e962602023c01300522154006803d20e24d7c61981ff044e01dc73f8c5b2392210c023874b10b20694a3887a8808f41c4002804b1f2e09f452480df0ff23212014cc17005200f4838804718b64ec2023c03d0052149c0e88adb22b6179c32940298052011c01e801326be2efc8e490711842305c62d8a63153e201c318913700ee07fc28581570a6e08dc4e441d18052011c01e8e97182e074400990b926be2efc2e6914b24b241c437f888b03fe308401a88b3046e055c4e441d1982e074474b93e083a33a5c023869720e603c408180fd1842149c51480d90ec627241f991d3093900a601e8029020607540e885e30a9d0746014819b03a2075407a80470b9a452c0068c211392305a0e9d02d156500a60e9876d00522acc30c81d1008e00f4234804501224e946108c17226e019c11e85890b320d7c1ad85690cee2d640d541d383a2074a014c1d10052074e07e81d320e500a65598619008e076401b8c21182e00a40eb80dd0aea043441b8807063a137411b844d06e9075e0e886d90b22201c98f81d683b300f437f4047808e463c02381d5182e30845319471156618640e8819300ae00a40ec81d70ff215d4089844b25c231a20ecc123050e1f52014c9f1012200a426e83830479075e3fc857506a641ca023cc171842011c2c483c103ad011e0c99137100e1fe42ba804720e6058c04981fd0402001ca4041d7962e305a0eacab315b6305a0e9c03d006a1bfc07a8035007a17841df80e909de210c0b18a7309ce1d0c348823f094e147c2359295156611548e68c170b121d620e8c0130391072e2138431195623720e4c767036720f455941a984d20ada0d2d35f007a0efc8388653070a456c05282ed066e308460b896302ea08dc5c641958ece21ca00dc5bb00361ecc3618007157906260c488d8826b0244748860d1199023e02988430c3248d4234808f0269051656f85f6821f015c1dd40f380ae4aca06fc34f128503661dc84dd047102d65f381aa816716ac205408b945a288c23e891480f71fec137876d051e09e47494017832a005c056807b000a001c0048039006e042491480b32256043c3c4910101161414029832b08d21e7465780b48117141405680530e6a1cf4430885f279e4824294808b244e114a045c86110861ea442092db075a022a059c07b007200dc087801700a601741598175126901ee8a28017225601ec3d991230b0e1b6c2828861015a014c91281d101171dcc05a407b802e02b43d983bd2246161c2c5834310c21b6c282807b065649a420684a110420eb203dc5050f66161c1de8053244a014c421808b170e2a7455880d923d20abc1d64017815a014c00b803900ae02ac03d87f5054647b48e691cf0166162ca258aab06861dd41d68525081a4892059c01700ae00e43fa807b015a014c8e691cf289603f406f407b802e02ac02b8039060e034a00bc0ad002e0514059830706120c0436981070da203cc2cf81a503520eb4049937100f506a638c86f30e3d06960568053244a02d466a83af044a09da059c145002e141402980b3006e0f042c391e90bc24724430805302e611a4912419180a61782059c0ad2202053c05680170a0a12943c4910124fa0644057814500a6069405980df0b761b3413392cf03521d1c4c041a98b761b34967835081671e240578145015a02ca0d2c0af028a02b405983ac832314a48db864b1395054e2da8636828b005c28284a5015a014c02e854d2246190c8e9810924fa0024914884704d619bc8db83ad01bf079405a401780a6516c0a285bd0c86037c1838d6d1b0e476c621801702a635f43f440df81be0516307945b015a0c1c84284b501ef014c16040b38e3e3b642ed927d0dcd02b605980f7276202b209dc7a9039102b60ca80ac81ef1cd405980ad00a60c246cd40b38b7625bc05686d3239216ec8e691630d9e0c04184830700a6210c21780b313021cfc0088325110a4d4483c40b3815a014c42180b3108a014c42180ad085e16ec05985eb10a21b4c8e491cd22c6432c07b85650227064c3c1888c81ef014c05685bb0da647248e69163029a0c1c23492c9070902ce05686d3239216ec8e6916300a6210c0b78a8b1aea4892056c0b3015a1b6c5e080df8b7a0f0408740ad816616ec8e680ac816702cc35d80df0e7a133447740df8a0a02cc8e491cf0f12451400291e5089e338400480070b76014c91286c30f124404366805d00a6210c35c93610bd621442b2819317f249f447d82d502ea0e12059c50501ee02cc08987890276037c234844f0b0904ee43093cf2246113c44f40b3a3a621840594113a39a47b45e08587089e218493440f780a6210c912876714024ec421b8085109e185443991230b7a2fdc00292db05c9037e82b92690b521e22059d18f0782113c93940ad821e47242e4409982c6141c83940438dea13a2018c7150292159200ac043002a12fc40c80991c0e02cc0f180310226037c86f9351045a004407b86452802014c05640f78b9e206433280f7087e439a06fc0df097e0b2c53e82fb096e13342fb40df8b9e23dc40c84bf027605140c882cb14fa03dc1168a7101be004428884650699064609d81451032437c9a8822d002203dc45d86bd152a06a209dc5cf0c62)) (q (ReplayFast.packedGroup 6 0x129426b83e91d6900fe01f80411cd2527c75a40479d6e0e9c3b881a1034616047348e95293e129475a84d3148a0f2a015c03d00f900a60c9802910b21d9c049826280531dac6e08262804f21745704001804e011c3b3883d005600a401e80a5010a000402f828907090296013802b0af6011c3b3883d014a00f402b80fd006a03a407a86db27be045c05981f7046e0dba042c02b004e37f402380210af61d9c34e810b014a00f48388a9f18b6125c3448085017e0ac43a68edb1de2260c2d285f8810b009c0238c470db6474c59140478056009c02380f1020615ec4448221021600a403ac03d03a1019e74e8d91042a3dda023c0a5008e009c014803d108641c41df810b00ce054c30e848709fa08dc0cd807480cf009c015803d077e41c4052884300ce08dc0cd857b00eb1f5412189f102ad019e01580270052216459380010a063b8a015c047014a00ac0a38075007a0efc8388067010a00a4085817a80eb00f41df907100ae00d407a86ff0bc21f5418e812f046e3b1403a417b93e216dc0ab885905664a0c59b41578ed608dc0cd8a6703fe15d462841538c5a1872033c02b00ce09fc07e815300ce1f3c19d8029010a0a3435080470056054c03380270b5e18a4268815720da197c3f387e5101a1dbc330862d0afd055e513861c80cf054c07e8085005602940138029007a055c3fc8227226e019ca03831725062c5c0ba81cb0515055e042802b014a00a43ea8807046e16640858cc510b1054e07e8103010a00ac0528029007a00dc0a3810b0bc21ac43ea82b302f5051e01380850056011c014862d04f609fa042c02b004e021208bc889134602ce444837b106d00ae8e9802b004e1d9c41e8c47008e00a41f183d107c22ab2015c02b014a051c01e9071021600a40598116828f00f483880a5021600a442c82370336051c53381ff06be47e20a3c10b0052011c013803d0c5a075203ec1f90b0500ae8e98c3c80030294014810b000201f4155802b067628d407881030ada28a43a6810301e2222406081179cba08f2060c03d016708dc0e8407d805201f40f08001021600f405984b906760acc0d492830d42186c1df861d0ece1a4a059c02900fa009c07e86db03c20904a2a861d042a2eb203ec001014a011c013803d108615ec02f805701fa00d407480f50556032c36d8889034e1bfc18e87d5025e3b140a3807586ea2acc031c7631131017e6a482151cbd0006085826d014a011c01380290176018c10a8305000215ec02f82a100563ddc05091d311e602cc8ec405f856606a435882270ff20902000c047004e018c10a8305040e00bc05d810b04da00a431485ab0002030435083ed02a6171479486c51df9000601487030f261dbc3ca87c70f2e43143c887b10f3616ac023802700c6085418280bb021609b405283330c520a84015807d0b8a17a4352805f23a602cc7b5800100ea0ea203ec215060a3c0483391d30165018e0858047004e00a43e680631ae6099403e91d307e635ba03ec0bb04da35dc36286a102a635c2031c0270b6200a402387cd20d61e4c3b7802f02160294199862900fa17142f483ed0d4e018c1508de71bba09d405fc0f102061ac418b80670305018e13680bb0566474c031407d804e16c401480470f9a41ac3cb90c5005e042c052857b1bc601f405d826d05421ac418b86c500ce374c3fc8c7d1bb101f601385b10052011c3e6906b0f2a1f1c3cb90c50f221ec401780bb04da029419982b323a6018c6c88dbd014202fc15d921d086a21a41274063a0d61e4c3b787950f8e1e5c86287910f621e6c31485c50bd21a9402f83f31b1d017e01780a1017e0aec031805f049e0bc403e81170fae0622059c8f3005e00f410a830520d61e443cb87950f6243143e381571eee02cc7994157842a055c1f98f2482af0854017803d01660fcc7b540b3814202fc15d8073049e0bc4894893e80570294150826d008e009c014802b005e055c26391d311e60f4483587950f8e065410a81811e4a02cc7ff41959ade36f46c780b38d4e4872015c62903b600ac2d88d371a7635242e282bb0d4e0bcc2f487c7102900ae31482150056382c0598e5e82af00bc0ab8215060a060483380a11e662a8c06182bb0afa48420c0c6291e0202cc7bb4157805e18a43e685b123b202846b58d910167171435380b2828f08dc0cd8a668217009c0238c6e81f70c5c0a340a5808e009c637802710aa00a401e8c330fee029415e83fd088603c408180fd11120ab415b8c5b0d6207bc3fc9213226d0296013843703920654500877a80ff26a423a89a6808f00f466f8027091618cc3b5823d044a1ff2013d1c900264d7c01380471cfe03ea023c02722c208dc0238a1300264d7c01e88430b9e042c86d804900c200d40068cd320e24724018c031014a2aca018c5cf281e2b7c04881130292048c8a3402780264724014807f08a206940188619007a3e5c01a85b7030251c42e6802703360742018c07f2392114401481a5081a186422b804702ae03c49ea845f09ba00c20eac11b091e256a0e8c2e3091e2c9a0d2d1c908ae11440098bbf26be00f41df907110862924329915b0846069c17682ef0ab20e141ed93cb08de317c336407f9566004c9af91c9005201fc0abcadb087901fe5598619007a3e5c01a820d2392210c2e6810b00fe2292023c01326be) (ReplayFast.packedGroup 6 0x27e04f816c82432b642478948823f26b4242818481eb19e43b1811f01ea0cdc05387bf0e91047e0468679007a1d8c02e8c0480b7016c3e7409d8e860272084cab90211045630c821e8117022c464411380ae220a03cc58900f103b63a1821c819b02e442a409d8e661632049c76b1589020e3b3890880f3166409c405b8676134404240438a7a00ae018802b06c20be40258ab300ae0274391402b8096010c01580310286064c02f80831199012e03c804b008600ac01881430326017c02d88cc80f3012c01882f906c221bc456404b80f200ac2ad855f008600c4199852f00ae027416d804a81072acc02dc0911159010e0188057013a024c18381f906e100c60158031015a1d9c02b8043002629bc58281b302462dda021c0310602024c18381930ece098c01580ad03f214bc02b809d05b6010c55981f703ae04442ad834b0256084437088d30ca20fd40c340438ece015c4688619107a11a436990cb022500c603c802b0a5e015c04e81930062157c2ad80431e562e4c02d8335019a0d04247819506fe40b40eb405b8a5e0b6c816804b83ee082c0eb812b189e0442021c05f005600c42af867900ae02740c98b0523463cac5c981210086113c00193b90191010e015855f00ae0274090855b0a5e0b6c0768043009613bc083815d00b6281a025c0db00ae432c0259445010503b641a84a309ae46443c2820480b7016c108408383261a5470d83d90b26020a018c05717262c14559802b1386015c5828ab30c3200ac9af81ef081100ae02b8155006201e40768763036600c403c80ed0ec620f402b8193029e0274015811508ee0c2c30d91af023e141c91d93890a41047e02b8193006201e4076814f023e027401584770ec6186c41e80f302c204ec22a8613256a181209dc7df287d00c603c814d022a015c04e819300560dc45df830b20fe442c06d8031029e25c42298ab2822b015c57840ed80ae02740c9889d03cd037e10581f701af195c08840d18fee100410840cb828e063c06f8202817b2dcc19540bba08e04ea044c769017901b631f8d8c80ab504c48c404781fa473c07f80ed01f205b42e7804709122b7c15c80910db2015482380890d3241dc0e48326808f056c07e91cf01fe05b42e780f901da011c06580d104464d7c4048ab308a201b4524404782b603f48e780ff02da173c02b805d1062073c84990e1046e035c05d8b4b025a207c02381b9143e06ac1aa800d0acd011e02b883121c203f48e780ff02da173c07c820f2126035c05d812d000e056c02384508177473c07e80ff02da173c02b80f9041e20c484980d70012001c05d84512816115a06bc0f901ad02ee07f80f901fa473c0b685cf00ae20c484980d701fa473c07f816d0b9e015c41881cf21c223fc849823702b602ec2ee81150372287c0d585d1135a05dc56b878d0fc20752107c5cf0465056e07e91cf01fe05b42e780f901da1aec36685050bda1e7456f8ab308a21804036815b149208c20c6ce7b041e354a081c76322aa207206fc18d0205014e02980de8333014c0cc411180a6250a005c00b022107e602981f88193014c064421380160c8a105c05322b504e60058138840b014c697420380a61682100c053255107fe005834683d3014c0f441fd80161ae20fbc053070907b6029843883c7002c24f41d980a6124a0ebc05307b50756029847283a3002c51041cb80a60ca20e4c00b18e906be00581ae8377002c4ce41ad801615020d4c0531269069e0298552834b014c4ad41a380a6238a0d0c0530ca50656029890c82ef014c0bb418980a6188a0c2c05306710606005884482f7014c1ab415d80a621da0adc00b13a5055e0058c4882a7002c458414780a6253a0a2c00b10a104fe00588388257014c4b2401f8016007a08dc00b02b9045e02989848217014c4af410980a624fa081c053120903c6029898881d306b460d823c81c70eb42b28208817f0a9c8fc40bd80ee1b72059d36b0309029614e90b481432ccc10280bc811714e4299853e80fb1d9c6e14033806628ca032c00d03dd00f605c856f046e019405c80b7007a056c11b8065016e02e401e894706d20d7c38680e30732518c3b1917502da04fc2b581bb0256001433d8831234900f60328077086e02e4a318763046e0e6432e80650e1a0d7c1b4871700ee00f4421844d0772169c30c8617165600f460b862d0412256c08d861d0116277423e854905c2269a032c00d0172019405c88550666066c11b860314ce1b2c2bd807d0c5a025e30e86a1010b224c13a88aa80fb437405c8855033608dc3018a670af60ccc36594630ec61ad406d807d02120cec655827e80fb20c4443909280cb10dc4cb405f81720c2a023d35f028a108a01fc0db007d01060f684d4807f000415740318ec6186438a883d00ee4d7c507823d0326119c04887a90106022485c8030804b0eb42b28cd4804725dc3d4400380063aec07083ff196d000e6ab80030fee03842008cb68007479402e8ec3239e038465b8ec10006113c04b8ebd02aa2b7438f86fd00a6241a001c05d1d863b042d691cf09d216ec0708cb700463adc01f83a700ca17f475c80250bea1afc85c85c11cd238a40d08002804b0174761869d0da60094751403f9d823adc2fe8d57007e0f2422c8203074500fe01f8d571d6e019401187f10fe61fac02380a11d2a))) (q (q (ReplayFast.packedGroup 6 0x159200dc0150006004c85c84510c5e00f404e84d521aa01a2009c003002626442e586170b761afc5df80090036135419e87b2806700740fb401b819a006a00ec0030416044432b8802803701dc00180130d7e4724570820b03ee06840eb81110cae0d2c682401380062efc006913f00060334009823d0f52082c08880c900a6519a009c01503ee1ea43bd40118a1a053a004c00300be000400880090006017c00980bb19ce068431981ef18f61dac088834b03ad004e00880090006017c65781a10c3220f40f7876b10b2309435184011d5a19e414840118012000c02f81f70176004465781ec8023000c02f8009107a1dac42c861903de05844cf86a28013000c5df805f00ee136c0fb80bb000230cc0b690b915b5000e0018aa1000600240008013273a023402e8237002205b48e7801d06b60acc019862f011a05b400d8469185a0682019d39d06b61d9c00a8179117e18bc34984ab040201e409f401d80020234009801102da473c00186bb00ba4e74004803d002a18bc0a983770ce60184a2e8469089e05aa008c0030002004c11b808d0d7600cc8a9801105fe004c001823722a64e7486f85ed0bd649540b480ef028a0e6430f4013800608dc00087670026199c041819b019a00743d786b505564402041c767000608dc009803d1b82065c00e855080271d9c41e8001010d00260048013188d00260418767001220f4043ccaf03410026041816d08e20022041ce53000500260b6807700064e742f68083007a1d9c10c84df0d7647346e8815306ee0acc255800904d5020e0b0808d0106137c157408382c2000c729816d24aa00f43b3883d0e72500c27692b70c55000e0018c2a80fb0584087406f82c2044a01dcc1112360502001c62f00de07ac183800300de004c01d8015011a07042b9851709e61142001c06f03d60c1c01d806f03d6060411d81d7022207dc1a580c906e2000a037c0130bda00ec0fe86d30d8601bc03e40618566018203ec1a102da014c07287d080df1aec0a981fd002617b43b3806f00fa08943ff9413029d01f6905881c80df17ac2f686c3028a1aec0a986d303fa004c01d801500de2c2428b800f28262312037c6bb0ece057c00a406182ea07da01dc7670c3220f42f585ed00c210bc0a2806f00762b84030806f0ece20f42f585ed0c3210bc0a2818102ae1d9c8a28005282a2352037cae10c321d9c00a883d08a2103c09f863500c2055c86a86d31c3601a2030c767002a20f400985ed0bd6186403781fd0d8607440a2806108a205b42078adf01762c2426f8bbc80c30184037400980124512037c767002a20f403b85ed112e07fc20787c480c31d9c41e85eb0bda1864361814503a2011c0fe807700264514002889b0f122354234403b8cb6451200ac015017208f401d84671565005601d8015009f12245594015802a027a020c0ad0a0d00ee00a803b008201bc11090d51166370c3a8820d195e04c478582db088a085410b812126b20e3c2ef87db01061e841b081a321f60a0a020c03b002a30cc331857b008220f4106876b0fb2077411e82650f522dcc85282f90125010601d801500821f640c44041807615ec00a866318660e5c4568c0514021d8c0c481dd04ca08ac02083f72146031461988ad140205dc2bd849b028d010601d8c33115a0054331857b03120774132822b072e30143b18b45083610742c88bd305920524045820880772acc01d8041186622b431786310f522dcc048804f0d32047424d803b008230cc31788ad1d222dcc31887a9048a013a01dc041029a005482c89c721aa501c128845f0b9a04b408a823713222efc03083c504a21bdc82c811500de00ec074807d079e078c00f89f920d2096c093407d87b2004405a4061825a126a020c015011a011c020806f20b2271c86a94070b0a17340b6803b0db202ec12f907680830234559820d185a2b7c2c28a1c802b00040b08061006e00d453781bf020e02e45598619008201f4043845f141a083400a814d03de10dc5a280a508424744096851f023e0a6c2a181aa814b16442c484170c1202fc0a180a5015204ba00ac2db0029021e0308035006e041c16d820d010e053400ac0150355021e0308037062901f6009807c80832acc30c804100264ec2020c17b15661864043846724d2010408c810b017205ec09082db170613fc0d541199566021c30c926908ce083405c817b024205842e880cb020e0b6c02c8b1914a2179c3ae8395036a2ad417c869920d22bb424a84d5163615a408c878f1621010610680b902f604840b080cb020e0b6c02c852f09022c6452885e70eba0e540da8ab505f2228c34c8aed008205620bdc061006e36dc0838061006e00d4537817b00264d7c0a6842108762c7c0d585111e3d05ee559861902c2018401b843b03de15a2030c061008a26940e9416180560002084c2db03ee014c17c807f8196075c088820b260e04242bc807e82bb082c0d082ef03ad056e18e849a82ab08442018442821f00ac087414f80560aba0a3c0850d3e04f20a1c7e923f1042e247810a812b02544a9413b984e3ea209cc49d184a04ec09c4095812a05ea09dd1c902763ab410a8d9e827747244bb83e70daa08546cc4139984a47247d6897707ce3e62091d07701ce1a64091831b0c96218c31288ce824741dc0738699077208c40e6831911fd) (ReplayFast.packedGroup 6 0x41954015800217da009c0010c4d004600080f0801f00045b5400d80022572004c0010a79000e1c98001802a0024007800100ee00340b0800308ae05b42e788f72826052402a82b680070054004800100ee00349cb800f0c62000c4c8801107860d840374011801a00542ad80f2801b0004001800f001a006c023801308590036000862f00ee003c0048003002200740129073011a0574436800d006a2762012c0150002000c004800f0022009422b862f00ee011c4ec832d056d00962dd86bf13750076277801b801e009a008c00f002213bc0134011802200340004011847a0004007801120e6011c03b85dd0012000c15b82df06662dcc03f4011800601d2000c00f0002006c008800f0012005400e84e3004a00ac744816d089e119c0d0402b846e00440e580298af6198c82389e0804b003c00881b7195d007600780090006023411e8507019a066c216835b01ba1ab41558c170fb2025c2bd401b8022003c009801b003a08f4012891e803b000c00e801101810076007801d00520044007801b004a39846574029801e01f40048015182e04ec610844706c628ea012d20d195d00460128011001e317c0048d1d182d0096008800f0006005404c90770f6e1a6442d90cf06fa4cda008c003002200f43b1883d02b90046007803f004a003c0089497001e10dc18a861310510096008800f000626c2008c011001e0024001801501ce41dc3db8699004a00a40de93370a261454047815d0ed6066c11840298022009400787b700124a8c00a83b50f02394c2338375135e113c9a24025801e1edc00a8025076a19fc16e4025801e1edc3098b5d037900460088013801e0002008c0110026264c00780090006009412a92a3222e4ca43bc8d1d02c9009600a812508a5004e00880130341004600883ad0026003c0018015168a057453482210fb1004e00a8937107900460f2800f802a02e40258013001208f40078a6f037e184c08085fb006e01140e5819100220a9c0158b41006604ba008c0030172003c08380150096004c01480e10252110a007c009004a0844008800f056a053420087f6801f0094001800f0026473c07f8b4910e1004601280b9047a30cc113800f00260aa43588011093605543fb4029801202e411e861b0026003c00181ef228a2efc0a6830f167d009600a80b900960024153802500660dd41fb8029006100ce03180148063003c7448025002a0024152800322c6450c8188299054e004c18683630dee04440d0820b002208d40988f0b0076085432a869f0ef900460018010805315840ad4025801200a41b18333017208f400a8003001e012c16d80250062119c5b980910c12201c24d403189de01fc0d085e7041500960188b45001200a41b182a5066602e400a80030096032c16d90cb17a600cc012811103ae0684105812b02fa1b843a9869f046900960078e89017208f400a80030096004c233844f075a0094a2a8150806700a405c80150006003c025800906c600c45a282a521962f4c7448c19004a5152018c00900520d8c15282a7017208f430d80150006012c009826d0bba4d7c5df86bf132242e431885cb0a161ea4040810901d6072a014c0b9047a186c00a804b00ca0dd2009c0b9002a012c0098029002a41f40d0402b96820dd2009c01300531d8c0068c0480270054025907d002a000c007804b05b6082c02985e700fe2b1c1f883ff0026344c64482151971003e17c8009802a00a402580b90006017c00782cb001200ac30d88e0805700a445680088053003c0048003004e00a43b5803d033608dc38e81230a0d00a611e8009000200a4013800f0006186c531836f06f200c401580ce80631bb407a80b7178500ae004837900060cb442c8c168053000c03e814b142d009e000808c803b016409c83b30037115c00a4013802a115c2288003177e13bc0df925902c650040f9400f801e0004009800f195e07b4009800f02da023400e80090036015c07c81f50072473409b858902e644dc1268093046e20f40d3401d800619e48ba91230d661d8c2c9863d22fa001441e83d68037003c3c48003002605b4657861d011a00240ba801b05c2095c512801d0f6e20a401f825d00822fba00ec1a5005201cc4c5401b801e1c2c009876d09f60a542008eac8027000c0078bbf001a44fc000872502da264485c91cf0c2e11a40fb81a101be02cc385400f801e002400680b900860de2008c7ef1321003e004802b01721f041bc40098036004c30c81ef107a1dac004800f0022267c21b80db05b220a411e813502020414649401b8006082c0fb81a105da033400880cb03ae485c3ed87bb002610dc004800f01b60b6412380c909620d2414b876301ad00460b080570021003e0098015001e115c30980d0801f004c00789db0036005400e844f091200ca00ec01313b600cc009801513b610dc0048779006241f2007c013000619e45a280150ec6040c8c18005001e15648918b768037004c5a2800900060054161801b003a082c0fb81a127120bb433c91830ab216cc04c401d800618640f786788037017400d8013004e07da00dc01300ba276c013801c8027004c00d805da76a30ca00dc0130b9a005400190b908a24eac22b801b00ba058439b925280bb006c00a8003002642e422b84510c6218bc004816d019a01a486a804314ee)) (q (ReplayFast.packedGroup 6 0x59c0018107000a012435882d70e660e840044003907e2a7c1148227000a00241cd87f901b20c7401d801a800300240018001001e0e5c0058769000e1f3c00980170032225c09e8ced07f24f543314019800e000c00080fd1439005e0008003000e004c3e7800f072e002c3b486d707f615eca1e8260802701dc1fd81fb0495001e0018001001e0e641cb800b0ed2004c03b82ab004e03ec003805d0dba023400b868d0471005e2198b2317b609c410a80671ee60fac7b7400785561adc24b817f000e1b7a009c003001e0e5c005876900261b5c43080c70b7e1a2434591031f0e0c52009c0030002003c1cc800b0ed2005c00986bb092e05fc0354017807e00d458b88070321004e53c800e8007003c1cc80170015000600783990016005c00580010082004c03b800f072e1da40028a6f00060f4431681db098e125c35b84868027000403b800f072e00460028caf0005000600580052396003c1cb803300260d6c0088399000205e400c4001801600440078397002607c402186bb00660e643b4819d0002003200cc0251395004e005800f07321da41cb802702ea03ec0028055003500460078399072e002c3b48aab018e1b5c43a868900661c244118314801f0164005c045001e123c0084005809e00a4002861308a10016005869d00ae00241cb80050859002e02b800907320e6c1cb800b001a08b4115801308c20232009c00b0052013c02b800907360e64006822d0456118405880050c2619b4417845501aa1102005c05f00260074002833b00c200241c5800b04da006400f82f50f921f1c8628795004229bc81740218186028c016401f803a001419d805700120e5c005826d009e1094017887d014629bc3ec80770056021438087ce8033004c00e8005003200bc43e801f004200c2017c01d00c2013c01481e103be15ec2318662803f0074002833b001609b405191e3001a08b400e80050676002c02b800906b60e641cd8397009e109401781c3038a00dc0198085015e03b410d906d003e0ee43aa87cf033e051201bc01d000a0cec02b8009072e002c0278425005201dc150857b0fb20edc3e785bd006e084a017c00d045a0074002833b0016015c004835b07320e6c1cb804f084a23ec01980770af61f641db89d08033004c00e800506760184004838b001609b400c82f50f921f1c3ca83b1005b21f499a8f51040e375200cc00500421872009c01d000a0cec03080090716002c1368013010a01dc00c802f0f9e23cc01684bb036221f2017c01d0026021403b857b23a60bda00cc01d00ee15ec002833b00c2015c004839703c21f6443e84bb13a1004e00e800506760184005805700120d6c1cd8397071609b40148651097a00cc02d887d005e16d40d881df01da122433186690415002e0048027000a015c00e839707360e640098061067609cc146800b010a263c1158d868027015c1cc8397004e001400e8061067609cc146800b010a190c166926500be060a005c04b031a0282002c05700120e5c002800b006a0232005c00500ae00241cb8013003a013c0148019007a04cc01c800a807b007402b8013001201841cb802704b2071a01cd1870baa096494881ba80330e6c1cb805d10fe011c005c39721ea002a002c05700120e641cd8397002600740148005003200e412c81ad039e161c43f806d226100e602780290071006602b801300120e640278029072e007400c803904b201c412486de800b001402686de8033015c0048399002600645c881cf000a1b7a00cc009002600742e9813300c9004e0048057053e0a9400e804f00520e6c1b48367002641dc006822d0456070c25980e3003206bc01cc03908a1004e02b836706d20e641cd801d05560214030829f054a013c014800d045a08ac229806908c203f42b280130dde162c19080628027015c1b383690052013c152845305560034034856501fa08b41cc801d00262ea4028851b015a070401e406981360232009c057003a0aac0428061054a03f40098063a2361f6413d857a8027015c00e80fd0cc60d9c1b480290aca411c46f8c230732161c2c480510a36004c1f7857a80af0074619404f8052013a024c2ad00f6009a01ec60b0b7e046a019c2b302ea009a014c8b300c20b6c019803d220230cc00483990e0a23e4014403d9166018416d80331866002400683990736015c09e8049021a19b406e828116e600f202bc00d045622cc61980090736122c024803f0c8e06fc489861308ae1fe45ea851928a2062c2e1875506be19e40314033807e22cc00d8c3300120e641cd806900ee173c00688f7045a1ea405380630066015c1b4907c80d3015c01f801b082222cc61980090732017c0538571081a01a41ad83690c3e007c01c907c80d322cc00d803f186600241cc805f014e15ec20680d314822e6c5d9845d00cb30cc1cb839b00c2009c03180ab038d018e03082db1866009c33881c680c330cc19986cb0011004e2e7801500261b0a02fc22b00190176868807728e501669ce8008802708b400940559d220032029c5e70005012e60b82890675011e347808911d10116248848d022d000600080bc802f000400b404380020662020c00101ed00fe000832e807b000404a403b800207a2019c001151500c600081d8805700044054027800206a2012c00102dd00760008a828037) (q (ReplayFast.packedGroup 1 0x540298003072e1fda001c005000e002c000869d002a000c008400b8002014c34e8015011a306400d8023158d001e748801a8007089c07e87f902e2) (ReplayFast.packedGroup 0 0x3400480010d3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31225 : (runProg 6 (evenMask 217) (s31225,get4 s31225 0) p31225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h40 h70 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31225 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7767,(R u1 Z5 1)⟩,⟨(R Z1074 u86 86),(R Z5245 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z6224 u82 82),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u113 Z2738 113),(R Z7052 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4338,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,(R Z5559 u106 106),Z1298,Z1298⟩,⟨(R u40 (R u36 Z2041 36) 40),(R Z6715 u70 70),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z3018,(R Z7192 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z608 76),Z4759,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1430 76),(R Z5797 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u36 Z2256 36),Z6836,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3196,(R Z7330 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z755 79),Z4897,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5996,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2517 49),(R Z6940 u70 70),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3418,Z7640,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3849,Z7845,Z35⟩,⟨(R Z1153 u24 24),(R Z5284 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1922,Z6416,Z1922,Z1922⟩,⟨(R u127 Z2849 127),(R Z7105 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4422,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,(R Z5583 u112 112),Z1321,Z1321⟩,⟨(R Z2130 u106 106),Z6738,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3086,(R Z7226 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4799,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1483,(R Z5817 u106 106),Z1483,Z1483⟩,⟨Z2340,(R Z6861 u118 118),Z2340,Z2340⟩,⟨(R Z3229 u118 118),Z7357,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1655,(R Z6056 u70 70),Z1655,Z1655⟩,⟨(R u113 Z2540 113),(R (R Z6980 u70 70) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3510,Z7679,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3915,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5310 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 Z1938 40),Z6512,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2946 113),Z7132,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4518,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1366,Z5652,Z1366,Z1366⟩,⟨Z2148,(R Z6759 u82 82),Z2148,Z2148⟩,⟨Z3108,(R (R Z7246 u82 82) u118 118),Z3108,Z3108⟩⟩,⟨⟨Z704,Z4836,Z704,Z704⟩,⟨Z1507,(R Z5838 u106 106),Z1507,Z1507⟩,⟨Z2357,(R Z6891 u70 70),Z2357,Z2357⟩,⟨(R u127 Z3256 127),Z7439,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z941,Z5164,Z941,Z941⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6092 u70 70),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2594,(R Z7000 u70 70),Z2594,Z2594⟩,⟨Z3575,(R Z7703 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4186,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1274,Z5520,Z1274,Z1274⟩,⟨Z2019,Z6612,Z2019,Z2019⟩,⟨Z2989,Z7171,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z551 79),(R Z4634 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1398,(R Z5732 u106 106),Z1398,Z1398⟩,⟨Z2229,Z6783,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z7283 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4875,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1532,(R Z5858 u112 112),Z1532,Z1532⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6913 u70 70) u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),Z7577,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z985,Z5192,Z985,Z985⟩,⟨(R u36 Z1821 36),(R Z6170 u82 82),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2664 36),(R (R Z7032 u70 70) u118 118),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3619,Z7740,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7789 u118 118),(R u65 Z21 65)⟩,⟨(R u22 Z1083 22),(R Z5259 u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1894,Z6248,Z1894,Z1894⟩,⟨(R u113 Z2745 113),Z7065,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4354 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1302,(R Z5566 u106 106),Z1302,Z1302⟩,⟨(R u40 Z2045 40),(R Z6721 u70 70),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u127 Z3045 127),(R Z7197 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4770 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u76 Z1439 76),(R Z5801 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,Z6840,Z2295,Z2295⟩,⟨Z3202,Z7339,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z761 15),Z4901,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6024 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6944 u70 70) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3455,Z7646,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R Z7849 u118 118),(R u1 Z40 1)⟩,⟨(R u88 Z1159 88),(R Z5289 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1926 40),Z6448,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2859,Z7112,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z4450,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,(R Z5594 u112 112),Z1330,Z1330⟩,⟨Z2135,Z6745,Z2135,Z2135⟩,⟨Z3092,(R Z7233 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),Z4815,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1494,(R Z5821 u106 106),Z1494,Z1494⟩,⟨Z2344,Z6875,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z7386 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5123 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6064 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6986 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3531,(R Z7683 u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,Z5429,Z1236,Z1236⟩,⟨Z1942,Z6536,Z1942,Z1942⟩,⟨(R u113 Z2955 113),Z7136,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4538 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1375,Z5661,Z1375,Z1375⟩,⟨Z2152,(R Z6763 u82 82),Z2152,Z2152⟩,⟨Z3112,(R Z7252 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z713,Z4850,Z713,Z713⟩,⟨(R u22 Z1511 22),(R (R Z5843 u106 106) u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2361,(R Z6898 u70 70),Z2361,Z2361⟩,⟨(R u127 Z3260 127),Z7450,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z964 u84 84),(R Z5172 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z1774 36),(R Z6100 u70 70),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2621 113),(R (R Z7007 u70 70) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3586,Z7724,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4206 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1286,Z5530,Z1286,Z1286⟩,⟨(R Z2028 u104 104),Z6656,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2995,(R Z7177 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z593 76),(R Z4650 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1405,Z5741,Z1405,Z1405⟩,⟨Z2238,Z6808,Z2238,Z2238⟩,⟨(R u127 Z3152 127),(R Z7287 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4880,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1539,(R Z5865 u112 112),Z1539,Z1539⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6917 u70 70),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3297 127),Z7587,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z996 u24 24),(R Z5226 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6184 u82 82),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2669,(R Z7037 u82 82),Z2669,Z2669⟩,⟨Z3641,Z7747,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R Z7815 u118 118),(R u65 Z25 65)⟩,⟨(R u22 Z1093 22),(R Z5266 u84 84),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1901,Z6304,Z1901,Z1901⟩,⟨Z2806,(R Z7080 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z4370,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1306,(R Z5570 u106 106),Z1306,Z1306⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6727 u70 70),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u127 Z3056 127),(R Z7201 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4775 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1469,(R Z5807 u112 112),Z1469,Z1469⟩,⟨Z2326,Z6845,Z2326,Z2326⟩,⟨Z3215,Z7343,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5066 u84 84) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1629,(R (R Z6036 u70 70) u82 82),Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z6968 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R Z7650 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1174,(R (R Z5296 u84 84) u106 106),Z1174,Z1174⟩,⟨Z1930,Z6464,Z1930,Z1930⟩,⟨(R u88 Z2903 88),Z7117,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4466,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1337,Z5606,Z1337,Z1337⟩,⟨Z2140,(R Z6749 u82 82),Z2140,Z2140⟩,⟨Z3096,(R Z7237 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z671,Z4820,Z671,Z671⟩,⟨Z1499,Z5826,Z1499,Z1499⟩,⟨Z2349,Z6882,Z2349,Z2349⟩,⟨(R u127 Z3248 127),Z7392,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z888,Z5139,Z888,Z888⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6072 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z6990 u70 70) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,(R Z7687 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4038,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1259,(R Z5477 u112 112),Z1259,Z1259⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6564 u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2965,Z7159,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z499 76),Z4592,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1388,(R Z5703 u112 112),Z1388,Z1388⟩,⟨Z2156,Z6769,Z2156,Z2156⟩,⟨Z3116,(R Z7256 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z720,Z4857,Z720,Z720⟩,⟨Z1516,(R (R Z5847 u106 106) u112 112),Z1516,Z1516⟩,⟨Z2365,(R (R Z6902 u70 70) u82 82),Z2365,Z2365⟩,⟨Z3264,(R Z7477 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z969,(R Z5177 u106 106),Z969,Z969⟩,⟨Z1810,Z6128,Z1810,Z1810⟩,⟨(R u113 Z2632 113),(R Z7015 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R Z7728 u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z4242 u84 84),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1290,(R Z5538 u112 112),Z1290,Z1290⟩,⟨(R u40 Z2033 40),(R Z6682 u118 118),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3006,(R Z7183 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u76 Z600 76),(R Z4678 u112 112),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1415 u12 12),(R Z5749 u112 112),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2243,Z6824,Z2243,Z2243⟩,⟨(R u127 Z3163 127),(R Z7291 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4884 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1548 u86 86),(R Z5956 u70 70),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6926 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,Z7604,Z3321,Z3321⟩⟩,⟨⟨(R u22 Z1032 22),(R (R Z5231 u84 84) u112 112),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6196 u82 82),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R Z2695 u84 84),(R Z7042 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3663,Z7759,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3830,Z7839,(R u65 Z29 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5280 u84 84),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1912,Z6348,Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z7097,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4406 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1315,Z5579,Z1315,Z1315⟩,⟨Z2095,(R Z6731 u82 82),Z2095,Z2095⟩,⟨(R u127 Z3063 127),(R Z7218 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4780 u84 84) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R Z5812 u112 112),Z1479,Z1479⟩,⟨Z2330,Z6851,Z2330,Z2330⟩,⟨(R Z3224 u118 118),Z7350,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5071 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u88 Z1646 88),(R Z6044 u70 70),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2534 113),(R Z6973 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R Z7658 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1218 88),(R (R Z5303 u84 84) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1934,(R Z6486 u118 118),Z1934,Z1934⟩,⟨(R u49 Z2921 49),(R Z7126 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,(R Z4486 u106 106),Z455,Z455⟩,⟨Z1341,(R Z5628 u112 112),Z1341,Z1341⟩,⟨Z2144,(R Z6754 u82 82),Z2144,Z2144⟩,⟨Z3101,(R Z7242 u82 82),Z3101,Z3101⟩⟩,⟨⟨Z694,Z4826,Z694,Z694⟩,⟨Z1503,(R Z5832 u112 112),Z1503,Z1503⟩,⟨Z2353,(R Z6886 u70 70),Z2353,Z2353⟩,⟨(R u127 Z3252 127),Z7422,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z926,(R Z5158 u106 106),Z926,Z926⟩,⟨Z1757,(R Z6084 u70 70),Z1757,Z1757⟩,⟨(R u113 Z2569 113),(R Z6996 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3563,Z7694,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,⟨Z1265,Z5512,Z1265,Z1265⟩,⟨Z1977,Z6584,Z1977,Z1977⟩,⟨Z2981,(R Z7165 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4608 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,(R Z5721 u112 112),Z1393,Z1393⟩,⟨Z2218,(R Z6777 u118 118),Z2218,Z2218⟩,⟨Z3120,(R Z7264 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z726 15),Z4871,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1520 22),(R Z5852 u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2382,(R (R Z6907 u70 70) u82 82),Z2382,Z2382⟩,⟨(R u63 Z3269 63),(R Z7488 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z978,(R Z5187 u112 112),Z978,Z978⟩,⟨(R Z1815 u100 100),Z6148,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),(R Z7028 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3615,(R Z7732 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4318,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1294,Z5554,Z1294,Z1294⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z6704 u118 118),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R Z3014 u106 106),(R Z7187 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4716 u112 112),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u76 Z1423 76),Z5793,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2248,Z6828,Z2248,Z2248⟩,⟨Z3175,Z7297,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z751 79),(R Z4888 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1552 u86 86),Z5980,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2477,(R Z6934 u70 70),Z2477,Z2477⟩,⟨Z3395,Z7631,Z3395,Z3395⟩⟩,⟨⟨Z1065,(R Z5236 u84 84),Z1065,Z1065⟩,⟨(R u36 Z1833 36),(R Z6212 u82 82),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7048 u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3703,Z7763,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R Z7768 u118 118),(R u1 Z18 1)⟩,⟨Z1075,(R Z5246 u84 84),Z1075,Z1075⟩,⟨(R u36 Z1838 36),(R (R Z6226 u82 82) u118 118),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2739 113),Z7058,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4342 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1299,(R Z5562 u112 112),Z1299,Z1299⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z6716 u70 70),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u63 Z3024 63),(R Z7193 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4763,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u76 Z1432 76),(R (R Z5798 u106 106) u112 112),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u36 Z2259 36),(R Z6837 u118 118),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3199,Z7332,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z757 79),(R Z4898 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6000,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6941 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z7641 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z7846 u118 118),(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),(R (R Z5285 u84 84) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1923,Z6420,Z1923,Z1923⟩,⟨(R u127 Z2850 127),Z7106,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4426,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1324,Z5584,Z1324,Z1324⟩,⟨(R Z2131 u106 106),Z6739,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3087,(R Z7227 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),Z4800,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,(R Z5818 u106 106),Z1490,Z1490⟩,⟨Z2341,Z6871,Z2341,Z2341⟩,⟨(R u63 Z3232 63),Z7359,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5113,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6058 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z6981 u70 70),Z2541,Z2541⟩,⟨Z3512,(R Z7680 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3982 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5312 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z1939 40),Z6516,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2947 113),Z7133,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4522,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1369,Z5654,Z1369,Z1369⟩,⟨Z2149,(R Z6760 u82 82),Z2149,Z2149⟩,⟨Z3109,(R Z7247 u82 82),Z3109,Z3109⟩⟩,⟨⟨Z707,Z4838,Z707,Z707⟩,⟨(R u22 Z1508 22),(R (R Z5839 u106 106) u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2358,(R Z6893 u70 70),Z2358,Z2358⟩,⟨(R u127 Z3257 127),Z7441,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z960,Z5166,Z960,Z960⟩,⟨(R Z1763 u106 106),(R (R Z6094 u70 70) u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),(R Z7004 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,Z7718,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,(R Z4194 u84 84),Z194,Z194⟩,⟨Z1282,Z5521,Z1282,Z1282⟩,⟨(R Z2024 u104 104),Z6616,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2990,(R Z7172 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z555 79),(R Z4636 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,(R (R Z5734 u106 106) u112 112),Z1399,Z1399⟩,⟨Z2235,Z6790,Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z7284 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4876 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1533,(R Z5859 u112 112),Z1533,Z1533⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z6914 u70 70) u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),Z7578,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z986,(R (R Z5218 u84 84) u112 112),Z986,Z986⟩,⟨(R u36 Z1822 36),(R Z6172 u82 82),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,(R (R Z7034 u70 70) u118 118),Z2665,Z2665⟩,⟨Z3620,Z7744,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R Z7794 u118 118),(R u65 Z22 65)⟩,⟨(R u22 Z1084 22),(R Z5260 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1897,Z6284,Z1897,Z1897⟩,⟨(R Z2750 u118 118),(R Z7066 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4358,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1303,(R Z5567 u106 106),Z1303,Z1303⟩,⟨(R u40 Z2046 40),(R Z6722 u70 70),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3049 127),(R Z7198 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4771 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1442 u84 84),(R Z5803 u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2300,Z6842,Z2300,Z2300⟩,⟨Z3209,Z7340,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z762 15),(R Z5060 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1606,Z6028,Z1606,Z1606⟩,⟨(R u113 Z2527 113),(R Z6945 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,Z7647,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3862,(R Z7852 u118 118),(R u1 Z41 1)⟩,⟨(R u88 Z1161 88),(R (R Z5293 u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z1927 40),Z6452,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2860,Z7113,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z440 65),(R Z4454 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1333,Z5599,Z1333,Z1333⟩,⟨Z2137,(R Z6746 u118 118),Z2137,Z2137⟩,⟨Z3093,(R Z7234 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z659 79),Z4817,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1495,(R Z5822 u106 106),Z1495,Z1495⟩,⟨Z2345,Z6877,Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z7387,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u22 Z875 22),Z5127,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6066 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6987 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3534,Z7684,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1247,(R Z5436 u106 106),Z1247,Z1247⟩,⟨Z1943,Z6548,Z1943,Z1943⟩,⟨(R u113 Z2956 113),Z7144,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4546,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1376,Z5662,Z1376,Z1376⟩,⟨Z2153,Z6764,Z2153,Z2153⟩,⟨Z3113,(R Z7253 u82 82),Z3113,Z3113⟩⟩,⟨⟨Z716,Z4851,Z716,Z716⟩,⟨Z1513,(R Z5844 u106 106),Z1513,Z1513⟩,⟨Z2362,(R (R Z6899 u70 70) u118 118),Z2362,Z2362⟩,⟨(R u127 Z3261 127),(R Z7451 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z965 u84 84),(R Z5173 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1791,(R Z6104 u82 82),Z1791,Z1791⟩,⟨(R u113 Z2622 113),(R Z7012 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,(R Z7725 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4210 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1287,Z5531,Z1287,Z1287⟩,⟨Z2029,Z6660,Z2029,Z2029⟩,⟨Z2998,(R Z7178 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z594 76),(R Z4654 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1407,(R Z5743 u112 112),Z1407,Z1407⟩,⟨Z2240,Z6817,Z2240,Z2240⟩,⟨(R u127 Z3153 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4881,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1542,(R Z5869 u112 112),Z1542,Z1542⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6919 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7595 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z1023,(R Z5227 u84 84),Z1023,Z1023⟩,⟨(R u36 Z1826 36),(R Z6188 u82 82),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2678,(R Z7038 u82 82),Z2678,Z2678⟩,⟨Z3644,Z7754,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R Z7817 u118 118),(R u65 Z26 65)⟩,⟨(R u22 Z1094 22),(R Z5267 u84 84),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z1905,Z6328,Z1905,Z1905⟩,⟨(R u63 Z2826 63),Z7081,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z349,Z4374,Z349,Z349⟩,⟨Z1307,(R Z5571 u106 106),Z1307,Z1307⟩,⟨(R u40 Z2050 40),(R Z6728 u70 70),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3057 127),(R Z7215 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4776 u84 84),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1470,Z5808,Z1470,Z1470⟩,⟨Z2327,(R Z6846 u118 118),Z2327,Z2327⟩,⟨Z3216,Z7344,Z3216,Z3216⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5068 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1630 u24 24),(R Z6038 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6970 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,Z7651,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1181,(R (R Z5297 u84 84) u106 106),Z1181,Z1181⟩,⟨Z1931,Z6472,Z1931,Z1931⟩,⟨(R (R Z2906 u104 104) u118 118),Z7118,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4470,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1338 u82 82),(R Z5618 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2141,(R Z6751 u82 82),Z2141,Z2141⟩,⟨Z3097,(R Z7238 u82 82),Z3097,Z3097⟩⟩,⟨⟨Z688,(R Z4822 u112 112),Z688,Z688⟩,⟨Z1500,(R Z5828 u112 112),Z1500,Z1500⟩,⟨Z2350,(R Z6883 u118 118),Z2350,Z2350⟩,⟨(R u127 Z3249 127),(R Z7395 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z917,(R Z5144 u112 112),Z917,Z917⟩,⟨Z1712,(R Z6078 u70 70),Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R Z6991 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3555,Z7688,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4122 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,(R (R Z5490 u106 106) u112 112),Z1260,Z1260⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6568,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2966,Z7162,Z2966,Z2966⟩⟩,⟨⟨(R Z510 u106 106),(R Z4593 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1389,(R Z5704 u112 112),Z1389,Z1389⟩,⟨Z2189,Z6774,Z2189,Z2189⟩,⟨Z3117,(R Z7260 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R Z721 u70 70),Z4858,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u22 Z1517 22),(R (R Z5848 u106 106) u112 112),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2366,(R (R Z6904 u70 70) u82 82),Z2366,Z2366⟩,⟨(R u63 Z3265 63),(R Z7481 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z972,Z5180,Z972,Z972⟩,⟨(R Z1812 u100 100),Z6132,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),(R Z7024 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,Z7729,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z4246 u84 84),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1291,Z5540,Z1291,Z1291⟩,⟨(R u40 Z2034 40),(R Z6684 u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3009,(R Z7184 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z601 76),(R Z4680 u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1418 u12 12),Z5752,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u36 Z2244 36),Z6825,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3164 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4885 u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1549,Z5960,Z1549,Z1549⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6929 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z7625 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z1037,(R Z5232 u84 84),Z1037,Z1037⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6198 u82 82),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z7043 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3665,Z7760,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3842,(R Z7840 u118 118),(R u65 Z30 65)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z5281 u84 84) u112 112),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1918,Z6404,Z1918,Z1918⟩,⟨(R u127 Z2841 127),Z7098,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4414,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1317,Z5580,Z1317,Z1317⟩,⟨Z2107,Z6732,Z2107,Z2107⟩,⟨Z3068,(R Z7222 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),(R Z4781 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R Z5813 u112 112),Z1480,Z1480⟩,⟨Z2331,Z6853,Z2331,Z2331⟩,⟨(R Z3225 u118 118),(R Z7351 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5072 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u88 Z1647 88),(R Z6050 u70 70),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2536 113),(R Z6977 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z7659,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3879,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 Z1228 88),(R (R Z5307 u84 84) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z1935 40),(R Z6488 u118 118),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2932 49),Z7127,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z459,(R Z4498 u112 112),Z459,Z459⟩,⟨Z1343,(R Z5636 u106 106),Z1343,Z1343⟩,⟨Z2145,(R Z6755 u82 82),Z2145,Z2145⟩,⟨Z3105,(R Z7243 u82 82),Z3105,Z3105⟩⟩,⟨⟨Z695,Z4827,Z695,Z695⟩,⟨Z1504,(R Z5833 u112 112),Z1504,Z1504⟩,⟨Z2354,(R Z6888 u70 70),Z2354,Z2354⟩,⟨(R u127 Z3253 127),Z7431,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z934,Z5160,Z934,Z934⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6086 u70 70),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2570 113),(R Z6997 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3566,(R Z7695 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4142,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1267,(R Z5514 u106 106),Z1267,Z1267⟩,⟨(R u40 Z1978 40),(R Z6596 u118 118),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2984,Z7166,Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4610,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,Z5723,Z1394,Z1394⟩,⟨Z2219,Z6778,Z2219,Z2219⟩,⟨Z3121,(R Z7280 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u15 Z727 15),(R Z4872 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1527,(R Z5853 u112 112),Z1527,Z1527⟩,⟨Z2383,(R (R Z6908 u70 70) u82 82),Z2383,Z2383⟩,⟨(R u63 Z3270 63),Z7567,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z979,(R Z5188 u112 112),Z979,Z979⟩,⟨Z1817,Z6152,Z1817,Z1817⟩,⟨Z2645,(R (R Z7029 u70 70) u118 118),Z2645,Z2645⟩,⟨Z3616,Z7736,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4322,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1295,(R Z5555 u112 112),Z1295,Z1295⟩,⟨(R u40 Z2038 40),(R Z6712 u118 118),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3015 u106 106),(R Z7189 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4718 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1424,Z5794,Z1424,Z1424⟩,⟨(R u36 Z2250 36),Z6829,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3177,Z7304,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z752 79),(R Z4890 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5984,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6935 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z7632 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R Z1070 u86 86),(R Z5238 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z1834 36),(R Z6214 u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2700,(R Z7049 u82 82),Z2700,Z2700⟩,⟨Z3706,(R Z7764 u118 118),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7784,(R u65 Z19 65)⟩,⟨(R u22 Z1081 22),(R (R Z5254 u84 84) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1871,(R (R Z6228 u82 82) u118 118),Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z7062,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4346,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1300,Z5563,Z1300,Z1300⟩,⟨(R u40 (R u36 Z2043 36) 40),(R Z6719 u70 70),(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨(R u63 Z3025 63),(R Z7194 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4764 u112 112),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1433,(R Z5799 u106 106),Z1433,Z1433⟩,⟨(R u76 Z2278 76),Z6838,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3200,Z7333,Z3200,Z3200⟩⟩,⟨⟨Z758,(R Z4899 u112 112),Z758,Z758⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6008,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6942 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,Z7642,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3858,Z7847,(R u1 Z37 1)⟩,⟨(R u88 Z1156 88),(R Z5286 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,⟨(R u127 Z2852 127),Z7107,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4434,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1326,Z5586,Z1326,Z1326⟩,⟨(R Z2133 u106 106),Z6742,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3089,(R Z7228 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z656 79),(R Z4806 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,(R (R Z5819 u106 106) u112 112),Z1491,Z1491⟩,⟨Z2342,(R Z6872 u118 118),Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R Z7360 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5114,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6060 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6982 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3515,Z7681,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5424 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 Z1940 40),(R Z6528 u118 118),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2952 113),Z7134,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z484,(R Z4526 u106 106),Z484,Z484⟩,⟨Z1370,(R Z5656 u106 106),Z1370,Z1370⟩,⟨Z2150,(R Z6761 u82 82),Z2150,Z2150⟩,⟨Z3110,(R Z7248 u82 82),Z3110,Z3110⟩⟩,⟨⟨Z709,(R Z4845 u112 112),Z709,Z709⟩,⟨(R u22 Z1509 22),(R Z5840 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2359,(R Z6896 u70 70),Z2359,Z2359⟩,⟨(R u127 Z3258 127),(R Z7442 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z961,(R Z5168 u112 112),Z961,Z961⟩,⟨Z1765,(R (R Z6096 u70 70) u118 118),Z1765,Z1765⟩,⟨(R u49 Z2598 49),(R Z7005 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3582,Z7722,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4198 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1283,(R Z5525 u106 106),Z1283,Z1283⟩,⟨(R Z2025 u104 104),(R Z6624 u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2991,(R Z7173 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z556 79),Z4637,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,(R Z5736 u106 106),Z1401,Z1401⟩,⟨Z2236,(R Z6791 u118 118),Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R (R Z7285 u82 82) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4878,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1536,Z5860,Z1536,Z1536⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z6915 u70 70) u82 82) u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),Z7583,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z990,(R Z5222 u84 84),Z990,Z990⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z6174 u82 82),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u36 Z2666 36),(R Z7035 u70 70),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3633,Z7745,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,Z7795,(R u65 Z23 65)⟩,⟨(R u22 Z1085 22),(R (R Z5261 u84 84) u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1899,(R Z6286 u118 118),Z1899,Z1899⟩,⟨(R u22 Z2762 22),Z7067,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u79 Z343 79),Z4362,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,(R (R Z5568 u106 106) u112 112),Z1304,Z1304⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6723 u70 70),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u127 Z3050 127),(R Z7199 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4772 u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1447,Z5804,Z1447,Z1447⟩,⟨Z2318,Z6843,Z2318,Z2318⟩,⟨Z3210,(R Z7341 u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z766 15),(R Z5062 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1627 u24 24),(R Z6030 u70 70),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6959 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3458,Z7648,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1928 40),Z6456,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u40 Z2871 40),Z7114,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z441 65),Z4458,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1335 u82 82),(R Z5601 u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2138,Z6747,Z2138,Z2138⟩,⟨Z3094,(R Z7235 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z660 79),Z4818,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1496,(R Z5824 u112 112),Z1496,Z1496⟩,⟨Z2347,Z6878,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z7389,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u22 Z876 22),Z5129,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6068 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6988 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,(R Z7685 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1248,(R Z5439 u112 112),Z1248,Z1248⟩,⟨Z1944,Z6552,Z1944,Z1944⟩,⟨(R u113 Z2958 113),(R Z7150 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4550,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1381,(R Z5692 u106 106),Z1381,Z1381⟩,⟨Z2154,Z6767,Z2154,Z2154⟩,⟨Z3114,(R Z7254 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R Z718 u70 70),(R Z4852 u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u22 Z1514 22),(R Z5845 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2363,(R Z6900 u70 70),Z2363,Z2363⟩,⟨(R u127 Z3262 127),Z7458,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5174 u106 106) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1808,Z6120,Z1808,Z1808⟩,⟨(R u113 Z2623 113),(R Z7013 u70 70),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,Z7726,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4226 u84 84) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1288,Z5533,Z1288,Z1288⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z6668 u118 118),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨Z3002,(R Z7179 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4658 u106 106) u112 112),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1409,(R Z5747 u112 112),Z1409,Z1409⟩,⟨Z2241,Z6818,Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7289 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4882,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1545,(R Z5870 u112 112),Z1545,Z1545⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6920 u70 70),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,Z7596,Z3317,Z3317⟩⟩,⟨⟨(R u22 Z1025 22),(R (R Z5228 u84 84) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u36 Z1827 36),(R Z6192 u82 82),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2684,(R Z7040 u82 82),Z2684,Z2684⟩,⟨Z3649,Z7755,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,Z7833,(R u65 Z27 65)⟩,⟨(R u22 Z1095 22),(R Z5277 u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z1906,(R Z6342 u118 118),Z1906,Z1906⟩,⟨(R u127 Z2834 127),Z7095,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z353,Z4378,Z353,Z353⟩,⟨Z1308,(R Z5573 u112 112),Z1308,Z1308⟩,⟨Z2083,(R (R Z6729 u70 70) u118 118),Z2083,Z2083⟩,⟨(R u127 Z3061 127),(R Z7216 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R (R Z4777 u84 84) u106 106),Z618,Z618⟩,⟨Z1471,Z5810,Z1471,Z1471⟩,⟨Z2328,Z6847,Z2328,Z2328⟩,⟨Z3219,Z7348,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5069 u84 84) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1631 u24 24),(R Z6040 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),(R Z6971 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z7655,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1216 88),(R (R Z5299 u84 84) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1932,Z6474,Z1932,Z1932⟩,⟨Z2912,Z7123,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),Z4478,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1339 u82 82),(R Z5621 u112 112),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2142,(R Z6752 u82 82),Z2142,Z2142⟩,⟨Z3099,(R Z7239 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z689,Z4823,Z689,Z689⟩,⟨Z1501,Z5829,Z1501,Z1501⟩,⟨Z2351,(R (R Z6884 u70 70) u82 82),Z2351,Z2351⟩,⟨(R u127 Z3250 127),Z7396,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z922,Z5146,Z922,Z922⟩,⟨(R u36 Z1723 36),(R Z6080 u70 70),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2550 49),(R Z6992 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3560,Z7691,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1262,(R Z5504 u112 112),Z1262,Z1262⟩,⟨(R (R Z1975 u70 70) u118 118),Z6572,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2977,Z7163,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z531 15),(R Z4594 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,Z5707,Z1390,Z1390⟩,⟨Z2191,Z6775,Z2191,Z2191⟩,⟨Z3118,(R Z7262 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R Z722 u70 70),Z4868,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u22 Z1518 22),(R (R Z5849 u106 106) u112 112),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2367,(R (R Z6905 u70 70) u82 82),Z2367,Z2367⟩,⟨(R u63 Z3266 63),(R Z7484 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z973,(R Z5183 u112 112),Z973,Z973⟩,⟨(R Z1813 u100 100),Z6136,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),(R (R Z7025 u70 70) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3613,(R Z7730 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z4250 u84 84),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1292,Z5541,Z1292,Z1292⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6688,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R Z3012 u106 106),(R Z7185 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z602 76),Z4688,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1420 u12 12),(R Z5789 u106 106),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨Z2245,Z6826,Z2245,Z2245⟩,⟨(R u127 Z3165 127),Z7295,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4886 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1550 u86 86),(R Z5964 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6930 u70 70) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z7626,Z3325,Z3325⟩⟩,⟨⟨Z1063,(R Z5233 u84 84),Z1063,Z1063⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6200 u82 82),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7044 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3668,(R Z7761 u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3847,(R Z7842 u118 118),(R u65 Z31 65)⟩,⟨Z1129,(R Z5282 u84 84),Z1129,Z1129⟩,⟨Z1919,Z6408,Z1919,Z1919⟩,⟨(R u127 Z2846 127),Z7102,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4416,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1318,(R Z5581 u112 112),Z1318,Z1318⟩,⟨Z2108,Z6735,Z2108,Z2108⟩,⟨Z3071,(R Z7224 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),(R Z4782 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,Z5814,Z1481,Z1481⟩,⟨Z2338,(R Z6854 u118 118),Z2338,Z2338⟩,⟨(R Z3227 u118 118),Z7352,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z792 79),Z5103,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u88 Z1649 88),(R Z6052 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2537 113),(R Z6978 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3500,Z7674,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5308 u84 84) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u40 Z1936 40),Z6492,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2940 113),Z7129,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z478,Z4502,Z478,Z478⟩,⟨Z1363,(R Z5643 u112 112),Z1363,Z1363⟩,⟨Z2146,(R Z6756 u82 82),Z2146,Z2146⟩,⟨Z3106,(R Z7244 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z697,Z4830,Z697,Z697⟩,⟨(R u22 Z1505 22),(R Z5834 u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2355,(R Z6889 u70 70),Z2355,Z2355⟩,⟨(R u127 Z3254 127),(R Z7432 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z935,(R Z5161 u112 112),Z935,Z935⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6088 u70 70),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2575 113),(R Z6998 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,Z7696,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4146,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1268,Z5515,Z1268,Z1268⟩,⟨Z2015,Z6600,Z2015,Z2015⟩,⟨Z2987,Z7169,Z2987,Z2987⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4612,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1395,(R Z5728 u112 112),Z1395,Z1395⟩,⟨Z2223,Z6781,Z2223,Z2223⟩,⟨Z3122,(R (R Z7281 u82 82) u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z731 15),Z4873,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1529,Z5855,Z1529,Z1529⟩,⟨Z2384,(R (R Z6911 u70 70) u82 82),Z2384,Z2384⟩,⟨(R u63 Z3271 63),Z7573,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z980,(R Z5189 u112 112),Z980,Z980⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6156,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2647,(R Z7030 u70 70),Z2647,Z2647⟩,⟨Z3617,Z7738,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4326,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1296,Z5557,Z1296,Z1296⟩,⟨(R u40 Z2039 40),(R Z6713 u70 70),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3016 u106 106),(R Z7190 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z606 76),Z4756,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u76 Z1426 76),Z5795,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u36 Z2253 36),Z6830,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3194,(R Z7305 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z753 79),Z4892,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5988,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6936 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,Z7633,Z3412,Z3412⟩⟩,⟨⟨(R Z1071 u86 86),(R (R Z5240 u84 84) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z6216 u82 82),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u49 Z2706 49),(R Z7050 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3733,Z7765,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7788,(R u65 Z20 65)⟩,⟨(R u22 Z1082 22),(R Z5256 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1892,(R Z6232 u82 82),Z1892,Z1892⟩,⟨(R u113 Z2744 113),Z7063,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4350,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1301,Z5564,Z1301,Z1301⟩,⟨(R u40 Z2044 40),(R Z6720 u70 70),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 Z3037 63),(R Z7196 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4767,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u76 Z1436 76),(R Z5800 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6839,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3201,Z7338,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z760 15),(R Z4900 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6012,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R Z6943 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z7643,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7848 u118 118),(R u1 Z38 1)⟩,⟨(R u88 Z1158 88),(R (R Z5288 u84 84) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1925 40),Z6432,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2855,Z7108,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z434 65),Z4438,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,(R Z5591 u106 106),Z1327,Z1327⟩,⟨(R Z2134 u106 106),Z6743,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3091,(R Z7229 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4813,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,(R Z5820 u106 106),Z1492,Z1492⟩,⟨Z2343,Z6873,Z2343,Z2343⟩,⟨(R u63 Z3234 63),Z7361,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5119,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6062 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6983 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3528,Z7682,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3994,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,(R Z5427 u112 112),Z1235,Z1235⟩,⟨Z1941,Z6532,Z1941,Z1941⟩,⟨(R u113 Z2953 113),(R Z7135 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4530,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1371,(R Z5659 u112 112),Z1371,Z1371⟩,⟨Z2151,(R (R Z6762 u82 82) u118 118),Z2151,Z2151⟩,⟨Z3111,(R Z7251 u82 82),Z3111,Z3111⟩⟩,⟨⟨Z710,Z4848,Z710,Z710⟩,⟨Z1510,(R Z5841 u106 106),Z1510,Z1510⟩,⟨Z2360,(R Z6897 u70 70),Z2360,Z2360⟩,⟨(R u127 Z3259 127),Z7444,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z962,Z5169,Z962,Z962⟩,⟨(R u36 Z1770 36),(R Z6098 u70 70),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2610 49),(R Z7006 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3585,Z7723,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4202 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1285,(R Z5528 u112 112),Z1285,Z1285⟩,⟨(R Z2027 u104 104),Z6628,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,(R Z7176 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z557 79),Z4638,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,(R Z5737 u106 106),Z1403,Z1403⟩,⟨Z2237,Z6807,Z2237,Z2237⟩,⟨(R u127 Z3151 127),(R Z7286 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4879 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1538,(R Z5864 u112 112),Z1538,Z1538⟩,⟨(R Z2399 u106 106),(R (R Z6916 u70 70) u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3295 127),Z7585,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z995 u24 24),(R Z5224 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z6176 u82 82),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u36 Z2667 36),(R (R Z7036 u70 70) u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3637,(R Z7746 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R Z7796 u118 118),(R u65 Z24 65)⟩,⟨(R u22 Z1086 22),(R (R Z5264 u84 84) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1900,Z6292,Z1900,Z1900⟩,⟨(R u22 Z2768 22),Z7069,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u79 Z344 79),Z4366,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1305,(R Z5569 u106 106),Z1305,Z1305⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z6725 u70 70),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u127 Z3051 127),(R (R Z7200 u82 82) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4773 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1468,Z5805,Z1468,Z1468⟩,⟨Z2319,Z6844,Z2319,Z2319⟩,⟨Z3213,Z7342,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z767 15),(R Z5064 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1628 u24 24),(R (R Z6034 u70 70) u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),(R Z6961 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,Z7649,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1171,(R (R Z5295 u84 84) u106 106),Z1171,Z1171⟩,⟨Z1929,Z6460,Z1929,Z1929⟩,⟨(R u88 Z2892 88),(R Z7116 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4462,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1336 u82 82),(R Z5604 u112 112),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2139,(R Z6748 u82 82),Z2139,Z2139⟩,⟨Z3095,(R (R Z7236 u82 82) u118 118),Z3095,Z3095⟩⟩,⟨⟨Z669,(R Z4819 u106 106),Z669,Z669⟩,⟨Z1497,Z5825,Z1497,Z1497⟩,⟨Z2348,(R Z6881 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3247 63),Z7391,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u22 Z877 22),Z5137,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6070 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6989 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3538,Z7686,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4034 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1256,(R Z5447 u106 106),Z1256,Z1256⟩,⟨Z1955,(R Z6562 u118 118),Z1955,Z1955⟩,⟨Z2961,Z7158,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z497 76),Z4590,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1382,(R Z5698 u112 112),Z1382,Z1382⟩,⟨Z2155,Z6768,Z2155,Z2155⟩,⟨Z3115,(R (R Z7255 u82 82) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z719 u70 70),(R Z4855 u112 112),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u22 Z1515 22),(R Z5846 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2364,(R (R Z6901 u70 70) u82 82),Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7459 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z967 u84 84),(R Z5176 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1809,Z6124,Z1809,Z1809⟩,⟨(R u113 Z2624 113),(R (R Z7014 u70 70) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3593,Z7727,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4238 u84 84) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1289,(R Z5535 u106 106),Z1289,Z1289⟩,⟨(R u40 Z2032 40),Z6672,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z3004,(R Z7182 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u76 Z599 76),(R Z4666 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1412,(R Z5748 u112 112),Z1412,Z1412⟩,⟨Z2242,Z6819,Z2242,Z2242⟩,⟨(R u127 Z3162 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4883 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1547 u86 86),(R Z5871 u112 112),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6922 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R Z7603 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u22 Z1031 22),(R Z5230 u84 84),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R u36 Z1828 36),(R Z6194 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2694 u100 100),(R Z7041 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3661,Z7758,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,Z7836,(R u65 Z28 65)⟩,⟨(R u22 Z1096 22),(R (R Z5278 u84 84) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1911,(R Z6344 u118 118),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z7096,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4390,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1310,(R Z5577 u112 112),Z1310,Z1310⟩,⟨Z2084,(R Z6730 u70 70),Z2084,Z2084⟩,⟨(R u127 Z3062 127),(R Z7217 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4778 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,(R Z5811 u112 112),Z1478,Z1478⟩,⟨Z2329,Z6850,Z2329,Z2329⟩,⟨Z3222,Z7349,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z787 79),(R Z5070 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u88 Z1643 88),(R Z6042 u70 70),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2533 113),(R Z6972 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z7657,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1217 88),(R Z5301 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1933,Z6476,Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z7125,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4482,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1340 u82 82),Z5623,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2143,(R Z6753 u82 82),Z2143,Z2143⟩,⟨Z3100,(R Z7240 u82 82),Z3100,Z3100⟩⟩,⟨⟨Z692,Z4824,Z692,Z692⟩,⟨(R u22 Z1502 22),Z5831,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2352,(R Z6885 u70 70),Z2352,Z2352⟩,⟨(R u127 Z3251 127),(R Z7397 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z925,Z5147,Z925,Z925⟩,⟨Z1737,(R Z6082 u70 70),Z1737,Z1737⟩,⟨(R u49 Z2551 49),(R Z6993 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,Z7692,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,⟨Z1264,Z5510,Z1264,Z1264⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z6580,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨Z2978,Z7164,Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4606 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,Z5717,Z1392,Z1392⟩,⟨Z2217,Z6776,Z2217,Z2217⟩,⟨Z3119,(R (R Z7263 u82 82) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R Z723 u70 70),(R Z4869 u106 106),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1519,(R Z5850 u106 106),Z1519,Z1519⟩,⟨Z2368,(R (R Z6906 u70 70) u82 82),Z2368,Z2368⟩,⟨(R u63 Z3268 63),(R Z7486 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z974,Z5186,Z974,Z974⟩,⟨(R Z1814 u100 100),Z6140,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),(R Z7027 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3614,Z7731,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z300,Z4314,Z300,Z300⟩,⟨Z1293,(R Z5552 u106 106),Z1293,Z1293⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6696 u118 118),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3013,(R (R Z7186 u82 82) u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u76 Z603 76),(R Z4710 u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1421,(R Z5792 u112 112),Z1421,Z1421⟩,⟨(R u36 Z2247 36),(R Z6827 u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3166 127),Z7296,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4887 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1551 u86 86),Z5968,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u40 Z2465 40),(R Z6931 u70 70),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3326,(R Z7630 u118 118),Z3326,Z3326⟩⟩,⟨⟨Z1064,(R Z5234 u84 84),Z1064,Z1064⟩,⟨(R u36 Z1832 36),(R Z6204 u82 82),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7047 u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3697,Z7762,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3848,(R Z7844 u118 118),(R u65 Z34 65)⟩,⟨(R Z1150 u24 24),(R Z5283 u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1920,Z6412,Z1920,Z1920⟩,⟨(R u127 Z2847 127),Z7104,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4418,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1320,(R Z5582 u112 112),Z1320,Z1320⟩,⟨Z2122,Z6736,Z2122,Z2122⟩,⟨Z3085,(R (R Z7225 u82 82) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),(R Z4783 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z5816,Z1482,Z1482⟩,⟨Z2339,Z6855,Z2339,Z2339⟩,⟨(R Z3228 u118 118),Z7356,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5104,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u88 Z1650 88),(R Z6054 u70 70),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2538 113),(R Z6979 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3508,Z7677,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5309 u84 84) u112 112),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u40 Z1937 40),Z6500,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2943 113),Z7131,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4510,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1364,(R Z5648 u112 112),Z1364,Z1364⟩,⟨Z2147,(R Z6758 u82 82),Z2147,Z2147⟩,⟨Z3107,(R Z7245 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z703,(R Z4834 u112 112),Z703,Z703⟩,⟨Z1506,Z5835,Z1506,Z1506⟩,⟨Z2356,(R Z6890 u70 70),Z2356,Z2356⟩,⟨(R u127 Z3255 127),Z7434,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z939,Z5162,Z939,Z939⟩,⟨(R Z1761 u100 100),(R Z6090 u70 70),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6999 u70 70) u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3574,Z7702,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4154,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1273,(R Z5517 u112 112),Z1273,Z1273⟩,⟨Z2016,Z6608,Z2016,Z2016⟩,⟨Z2988,(R Z7170 u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z550 79),Z4630,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1396,Z5729,Z1396,Z1396⟩,⟨Z2224,Z6782,Z2224,Z2224⟩,⟨Z3123,(R Z7282 u82 82),Z3123,Z3123⟩⟩,⟨⟨(R u15 Z732 15),Z4874,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1530,(R Z5857 u112 112),Z1530,Z1530⟩,⟨Z2394,(R (R Z6912 u70 70) u82 82),Z2394,Z2394⟩,⟨(R u63 Z3274 63),(R Z7576 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z984,Z5190,Z984,Z984⟩,⟨(R u36 Z1820 36),Z6168,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2656,(R Z7031 u70 70),Z2656,Z2656⟩,⟨Z3618,(R Z7739 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4334,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1297,Z5558,Z1297,Z1297⟩,⟨(R u40 Z2040 40),(R (R Z6714 u70 70) u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3017 u106 106),(R Z7191 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u76 Z607 76),Z4757,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1427,(R Z5796 u106 106),Z1427,Z1427⟩,⟨Z2254,Z6834,Z2254,Z2254⟩,⟨Z3195,Z7321,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z754 79),(R Z4894 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5992,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6937 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,Z7638,Z3417,Z3417⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z5243 u84 84) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6220 u82 82),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u49 Z2707 49),(R (R Z7051 u82 82) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3735,(R Z7766 u118 118),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31225 ok31225)
