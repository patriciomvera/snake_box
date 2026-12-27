import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s31110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212852920344) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 1116987273641295896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 135804116164807) (lf 9298239977124063477814) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 9003001981259928535060) (lf 16577650871) (lf 16577650871))) (node (node (lf 756683911430455428) (lf 981891932693938220) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695639569) (lf 783712101901647900) (lf 62125695639569) (lf 62125695639569)) (node (lf 12986944728738600452128) (lf 9150666042126304673878) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056431) (lf 127557442535506) (lf 2056431) (lf 2056431))) (node (node (lf 79724123619464) (lf 1117015863829921888) (lf 79724123619464) (lf 79724123619464)) (node (lf 565315) (lf 11274879016) (lf 565315) (lf 565315)) (node (lf 108807751488355205353373736) (lf 990902975072010314) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424567) (lf 9003074066341757288518) (lf 3424567) (lf 3424567))) (node (node (lf 8043618171440365453450) (lf 9150404794865009737744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 62128917192777) (lf 8043735273822407524396) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084153393) (lf 91268860657676) (lf 70926084153393) (lf 70926084153393)) (lf 3342691))) (node (node (node (lf 1335435) (lf 117660831105048) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 1080966172666970136) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 138003542139091) (lf 9298167921729048674362) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712114409) (lf 97867943788586) (lf 16712114409) (lf 16712114409))) (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (node (lf 20670480404) (lf 8264979100320919928860) (lf 20670480404) (lf 20670480404)) (node (lf 1892547) (lf 1062924286098661384) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 1044932977064558640) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 1116971880478343184) (lf 14161240211) (lf 14161240211)) (node (lf 116561454579844) (lf 8855401018067335692328) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315742763) (lf 7748299118475156291592) (lf 7315742763) (lf 7315742763)) (lf 3342661)) (node (node (lf 14832345237) (lf 116557896908816) (lf 14832345237) (lf 14832345237)) (node (lf 102158438002440724053245970) (lf 100067235512366) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 990868890009862156) (lf 1990771) (lf 1990771)) (lf 3277173))) (node (node (node (lf 13221601413) (lf 10940022812) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 16643981336) (lf 59926672416811) (lf 59926672416811)) (node (lf 68725987057755) (lf 1080987063388209224) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 14764703792) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 774698310208405636) (lf 116559171977288) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2039991) (lf 8855392004271011168284) (lf 2039991) (lf 2039991)) (node (lf 16443580645) (lf 1044916484390510612) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 1098992666072973360) (lf 3522841) (lf 3522841))) (node (node (lf 116558702747780) (lf 756683907067609104) (lf 116558702747780) (lf 116558702747780)) (node (lf 40136939708425) (lf 9297942734051098345516) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590572) (lf 134149546344456) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667)) (node (node (lf 1237135) (lf 9150666003643397701648) (lf 1237135) (lf 1237135)) (node (lf 64327672045651) (lf 1080959575597318190) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121131123) (lf 127553281785876) (lf 8121131123) (lf 8121131123)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 1080956280485314600) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 7822176177757792567324) (lf 131403384971431) (lf 131403384971431)) (node (lf 139103053766869) (lf 138552827412566) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 134153572876356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26939175854093) (lf 14631067738) (lf 26939175854093) (lf 26939175854093)) (node (lf 138001260109979) (lf 7895981175048344272936) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911015) (lf 115455096930352) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 9002947964452679057476) (lf 3457321) (lf 3457321))) (node (node (lf 1261025489527685128) (lf 9297933711458680799248) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1053962173196812426) (lf 8264979109117012951084) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194343) (lf 7674737322161552801800) (lf 16175194343) (lf 16175194343)) (lf 3440987)) (node (node (lf 56628003282983) (lf 774711497837576216) (lf 56628003282983) (lf 56628003282983)) (node (lf 14832804037) (lf 1008906378532159542) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982863572) (lf 7748515297854340235284) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 878297594512916496)))) (node (node (node (node (lf 155659) (lf 107213926793240) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 95662343831576) (lf 57727649128487) (lf 57727649128487)) (node (lf 16711950551) (lf 1008908577555415098) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515496) (lf 93469628776486) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 2885787659) (lf 1116987276527599660) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914795094032) (lf 8043564128240474112028) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101305041) (lf 9150666047623862812768) (lf 15101305041) (lf 15101305041)) (node (lf 8658067569) (lf 129757136912476) (lf 8658067569) (lf 8658067569))) (node (node (lf 114358941221000) (lf 1117024662070427760) (lf 114358941221000) (lf 114358941221000)) (node (lf 1614019) (lf 1080956277062434856) (lf 1614019) (lf 1614019)) (node (lf 132506789388457) (lf 1044950569250971730) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 8560280157574954451026) (lf 3359035) (lf 3359035))) (node (node (lf 10477894764999764770828) (lf 7822257235954015617040) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1513271053890756680) (lf 9298113870836938735660) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 111225344864161882050265136) (lf 107761535320076) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3178861))) (node (node (node (lf 7158066364012550996100) (lf 131952334995480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 116553870278680) (lf 96218878664843) (lf 96218878664843)) (node (lf 138003542139035) (lf 14227767368) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615723) (lf 114360618450986) (lf 8389615723) (lf 8389615723))) (node (node (lf 9887580933094851559428) (lf 1080963977066709046) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11437512784544503578662) (lf 954848888547246108) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925283) (lf 891789698409218060) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 945863679390810160) (lf 3178765) (lf 3178765))) (node (node (lf 1946329107) (lf 6420169578360718196752) (lf 1946329107) (lf 1946329107)) (node (lf 1630279) (lf 9298167911833444024360) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 91268592222216) (lf 15906726091) (lf 15906726091)) (lf 3260743)) (node (node (lf 270359) (lf 131951059927056) (lf 270359) (lf 270359)) (node (lf 133605092925651) (lf 8855256906177794457646) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 8117504218126684389388) (lf 7718199347) (lf 7718199347)) (lf 3424633))) (node (node (node (lf 2617319431) (lf 1080953531236483100) (lf 2617319431) (lf 2617319431)) (node (lf 11611234445) (lf 1135026961187029016) (lf 11611234445) (lf 11611234445)) (node (lf 68725718605853) (lf 1135039055815114824) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 107764085456946) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1171471) (lf 123156241842248) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 8855446047466539712540) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 13154115652) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 1044956066809086000) (lf 3490077) (lf 3490077))) (node (node (lf 5838921751) (lf 8264898028930557345808) (lf 5838921751) (lf 5838921751)) (node (lf 57729796874309) (lf 7822239236948668891180) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091621) (lf 936823494652854280) (lf 139104396091621) (lf 139104396091621)) (lf 3260753)) (node (node (lf 6509830173) (lf 774704900767711256) (lf 6509830173) (lf 6509830173)) (node (lf 64327135158293) (lf 123156980039726) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131109) (lf 801722100888240148) (lf 8121131109) (lf 8121131109)) (lf 3408255))) (node (node (node (lf 40133315338247) (lf 1135014319756378152) (lf 40133315338247) (lf 40133315338247)) (node (lf 130853629149350) (lf 6420241642551826022428) (lf 130853629149350) (lf 130853629149350)) (node (lf 123709890928797) (lf 138553095848026) (lf 123709890928797) (lf 123709890928797)) (node (lf 1139548161054703836) (lf 134153707094086) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 44533509398541) (lf 16107462768) (lf 44533509398541) (lf 44533509398541)) (node (lf 1532061) (lf 9297933724652820332584) (lf 1532061) (lf 1532061)) (node (lf 9076870068535266164902) (lf 891820484734795844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 8560280149878373056580) (lf 3326251) (lf 3326251))) (node (node (lf 3959660571) (lf 95667175669776) (lf 3959660571) (lf 3959660571)) (node (lf 14027382927) (lf 963864884029227052) (lf 14027382927) (lf 14027382927)) (node (lf 16040943791) (lf 7748569334452799012872) (lf 16040943791) (lf 16040943791)) (lf 3277149)) (node (node (lf 88859811084653856798556166) (lf 92363808899096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295802005) (lf 116560447045686) (lf 14295802005) (lf 14295802005)) (node (lf 2023543) (lf 7748524305053594992660) (lf 2023543) (lf 2023543)) (lf 107212047974416)))) (node (node (node (node (lf 1204357) (lf 107214866432024) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 1116988373152940056) (lf 11342766217) (lf 11342766217)) (node (lf 136354475983060) (lf 123157785346106) (lf 136354475983060) (lf 136354475983060)) (node (lf 1693423836756623464) (lf 108862791794726) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10403029131) (lf 11678277678) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 9297942725255005323292) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106994141370981130044981282) (lf 630578720997998600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 134156257230956) (lf 8657969249) (lf 8657969249))) (node (node (lf 5570453523) (lf 774698303697911824) (lf 5570453523) (lf 5570453523)) (node (lf 1613893) (lf 117659019165736) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 1062977062656868447) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522875) (lf 9003056064037875679324) (lf 3522875) (lf 3522875))) (node (node (lf 10478164982626875768844) (lf 9297996761853464100880) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 16175079633) (lf 8855446056262632734764) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 115458116829196) (lf 132507192107217) (lf 132507192107217)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 138549404860440) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 131948912115736) (lf 129205167055019) (lf 129205167055019)) (node (lf 138003407790235) (lf 16107044936) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 129753781469226) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321394720907) (lf 107214866546746) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282388631) (lf 1134992876326420508) (lf 12282388631) (lf 12282388631)) (node (lf 1876069) (lf 1044912086343999500) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 1098986069003108400) (lf 3457297) (lf 3457297))) (node (node (lf 5704491029) (lf 85771570872336) (lf 5704491029) (lf 5704491029)) (node (lf 12027736542807803314182) (lf 6715398563727063498796) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16846250187) (lf 107761266884616) (lf 16846250187) (lf 16846250187)) (lf 3424585)) (node (node (lf 221199) (lf 9150539902853831098384) (lf 221199) (lf 221199)) (node (lf 120410953375891) (lf 8264979110216524578862) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 93468420816916) (lf 16443662515) (lf 16443662515)) (lf 3539321))) (node (node (node (lf 9597689991) (lf 878301994170105896) (lf 9597689991) (lf 9597689991)) (node (lf 129753983303820) (lf 1117024657037197336) (lf 129753983303820) (lf 129753983303820)) (node (lf 68725718556701) (lf 123159530176596) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020088513050675347548) (lf 127555295051826) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745239183) (lf 136352529055816) (lf 11745239183) (lf 11745239183)) (node (lf 11585104751532957843482) (lf 9298239962830412316700) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047274535) (lf 14764728412) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 1099008059235991600) (lf 3490079) (lf 3490079))) (node (node (lf 14429642887) (lf 6420241635954756255760) (lf 14429642887) (lf 14429642887)) (node (lf 12101532530700077023240) (lf 8855256905078282829868) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9298240007368016167084) (lf 1062924286098276360) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3277139)) (node (node (lf 1335331) (lf 85766739034136) (lf 1335331) (lf 1335331)) (node (lf 64327135043605) (lf 9150593962542034059310) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 945837291111579668) (lf 139104933028083) (lf 139104933028083)) (lf 92369916026920))) (node (node (node (lf 40134926016521) (lf 837764099630121004) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941189365777) (lf 94568469331996) (lf 26941189365777) (lf 26941189365777)) (node (lf 1135030266232520860) (lf 136355548954736) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 129755928952906) (lf 1056863) (lf 1056863))) (node (node (lf 82209907429028706310520840) (lf 963886881576763476) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 16980074653) (lf 8264925063722461151272) (lf 16980074653) (lf 16980074653)) (node (lf 57731139051561) (lf 1044942872669577284) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178801) (lf 7748569368537659473990) (lf 3178801) (lf 3178801))) (node (node (lf 10537361547) (lf 9297942718657935556624) (lf 10537361547) (lf 10537361547)) (node (lf 16040681615) (lf 1135001672419442732) (lf 16040681615) (lf 16040681615)) (node (lf 1974385) (lf 8117513223126915891208) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 127005338443943) (lf 1080956277062172696) (lf 127005338443943) (lf 127005338443943)) (node (lf 12618104422856248672278) (lf 136351656640566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 8560226080294565445652) (lf 16712130803) (lf 16712130803)) (lf 963877532305375248)))) (node (node (node (node (lf 1204359) (lf 1597464) (lf 1204359) (lf 1204359)) (node (lf 127554691580040) (lf 1080963973643681816) (lf 127554691580040) (lf 127554691580040)) (node (lf 1794139) (lf 8855392020763685584954) (lf 1794139) (lf 1794139)) (node (lf 16712130793) (lf 127554489745446) (lf 16712130793) (lf 16712130793))) (node (node (lf 13624270987) (lf 1008913530592428078) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 8855256896282189807644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876163) (lf 891787499385962504) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 7305793449980110340134) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 79169669234704) (lf 14161191059) (lf 14161191059)) (node (lf 97926681115941660810297348) (lf 136350717116456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621449384) (lf 666607514862911496) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3195205)) (node (node (lf 121506572230797) (lf 1008885487811231760) (lf 121506572230797) (lf 121506572230797)) (node (lf 131956429430928) (lf 9298239971626505338924) (lf 131956429430928) (lf 131956429430928)) (node (lf 132507124990184) (lf 134149814779916) (lf 132507124990184) (lf 132507124990184)) (lf 3457393))) (node (node (node (lf 9463472261) (lf 878296495806578716) (lf 9463472261) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 14362001432) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1126020867820175514) (lf 1008922871206674504) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16846315739) (lf 13288128560) (lf 16846315739) (lf 16846315739))) (node (node (lf 95117487743109) (lf 1080966176089964602) (lf 95117487743109) (lf 95117487743109)) (node (lf 16577388695) (lf 123155772080156) (lf 16577388695) (lf 16577388695)) (node (lf 7852630117) (lf 891794096455729172) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 1098989367538040880) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 9297861653864642740240) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14430036103) (lf 7895990184446622285868) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930605) (lf 115457848393736) (lf 68727060930605) (lf 68727060930605)) (lf 3195211)) (node (node (lf 778263) (lf 8265123208911926280208) (lf 778263) (lf 778263)) (node (lf 8929206032956583854226) (lf 11677532206) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 111060607123476) (lf 16846315699) (lf 16846315699)) (lf 3391869))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 6420223628153316507676) (lf 26941189316623) (lf 26941189316623)) (node (lf 12839492374438441811996) (lf 119861129461846) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599029) (lf 115461874925636) (lf 16980599029) (lf 16980599029))) (node (node (lf 11745222791) (lf 14228414548) (lf 11745222791) (lf 11745222791)) (node (lf 12550758555) (lf 6862963506918730334248) (lf 12550758555) (lf 12550758555)) (node (lf 16577798375) (lf 93464864096298) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 8117459212916736180292) (lf 3227943) (lf 3227943))) (node (node (lf 10330320810210796666888) (lf 7895981161854204739600) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1486246156182241290) (lf 102266124582956) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 1135039063399366828) (lf 7748515291257270468616) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3359063)) (node (node (lf 1400995) (lf 1008892084880637976) (lf 1400995) (lf 1400995)) (node (lf 16443416787) (lf 9298276001523035996206) (lf 16443416787) (lf 16443416787)) (node (lf 136905641205973) (lf 1098959680723877908) (lf 136905641205973) (lf 136905641205973)) (lf 878287698908119056))) (node (node (node (lf 92918464454791) (lf 13087637548) (lf 92918464454791) (lf 92918464454791)) (node (lf 62125695688721) (lf 9150359765465805717532) (lf 62125695688721) (lf 62125695688721)) (node (lf 778331) (lf 8855419056655101018196) (lf 778331) (lf 778331)) (node (lf 974959) (lf 127557308317776) (lf 974959) (lf 974959))) (node (node (lf 79724190736521) (lf 1135026963804553306) (lf 79724190736521) (lf 79724190736521)) (node (lf 138550948757660) (lf 819747495990444072) (lf 138550948757660) (lf 138550948757660)) (node (lf 66527500509225) (lf 990900776048754758) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424565) (lf 8117513257211776352326) (lf 3424565) (lf 3424565))) (node (node (lf 14698111123) (lf 7822239221555506102288) (lf 14698111123) (lf 14698111123)) (node (lf 130855844003982) (lf 123156845821996) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129722695761) (lf 9003056017858387312648) (lf 62129722695761) (lf 62129722695761)) (lf 3539297)) (node (node (lf 127005875364007) (lf 94562832187416) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134423) (lf 8855446061760190873654) (lf 14430134423) (lf 14430134423)) (node (lf 16577880279) (lf 8560235087493820203028) (lf 16577880279) (lf 16577880279)) (lf 1116982327450206224))))) (node (node (node (node (node (lf 90117) (lf 92369915805720) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 1135001672419213336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1108003719927611542) (lf 9298276005921082507318) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9150697582724241866934) (lf 8707908119275567382548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 92368171745412) (lf 1008900885470511148) (lf 92368171745412) (lf 92368171745412)) (node (lf 11215841098488869093392) (lf 95667980976156) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12987084341976450695200) (lf 9150593986731289870426) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 129756465823826) (lf 2023663) (lf 2023663))) (node (node (lf 936828446616682632) (lf 1117015865977405536) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 581699) (lf 954855485617012776) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1044946171204460618) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473719) (lf 8560235120479169036368) (lf 3473719) (lf 3473719))) (node (node (lf 1286173) (lf 9297978747454954586128) (lf 1286173) (lf 1286173)) (node (lf 53331750363153) (lf 8265096202707324796972) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129454063665) (lf 93467883945996) (lf 62129454063665) (lf 62129454063665)) (lf 3178857))) (node (node (node (lf 1597579) (lf 119859854393368) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1116994970222805016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510733439131) (lf 9150666026733141884986) (lf 121510733439131) (lf 121510733439131)) (node (lf 2040053) (lf 107763548586026) (lf 2040053) (lf 2040053))) (node (node (lf 24740957888523) (lf 954870335600754742) (lf 24740957888523) (lf 24740957888523)) (node (lf 1499191) (lf 8855274910680699322396) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 666609717040283660) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1062947375842476080) (lf 3211529) (lf 3211529))) (node (node (lf 14161436819) (lf 1134986279256260624) (lf 14161436819) (lf 14161436819)) (node (lf 125357547602052) (lf 9298122875837170237480) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 8117233999950018412552) (lf 7181262891) (lf 7181262891)) (lf 3162439)) (node (node (lf 14832345229) (lf 117657408552976) (lf 14832345229) (lf 14832345229)) (node (lf 102158438020455122562727954) (lf 7822239238048180518958) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 1044912086343614476) (lf 7852679251) (lf 7852679251)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 16912449560) (lf 59926403964941) (lf 59926403964941)) (node (lf 53332555816989) (lf 1117015860944044104) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 15570108464) (lf 2072701) (lf 2072701))) (node (node (lf 774704907479523466) (lf 116561319460936) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16711606441) (lf 9150539909450900865052) (lf 16711606441) (lf 16711606441)) (node (lf 15638241477) (lf 1062930883168428052) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 990907372917112880) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 57729796874311) (lf 6863008545114027376684) (lf 57729796874311) (lf 57729796874311)) (node (lf 13429788193594314358828) (lf 801715503818473480) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178833)) (node (node (lf 10335993998) (lf 9298239956233342550032) (lf 10335993998) (lf 10335993998)) (node (lf 51132995624981) (lf 1116988373153153070) (lf 51132995624981) (lf 51132995624981)) (node (lf 8389566579) (lf 129752305074196) (lf 8389566579) (lf 8389566579)) (lf 3539325))) (node (node (node (lf 7305658333200028598407) (lf 1080971124227833896) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 8264898035527627112476) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733455517) (lf 123159932829786) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549869) (lf 111063962566726) (lf 16980549869) (lf 16980549869))) (node (node (lf 26939175854089) (lf 14631329882) (lf 26939175854089) (lf 26939175854089)) (node (lf 138001260044443) (lf 8264916056523206393896) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781959) (lf 120952655151152) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8117513256112264724548) (lf 3162411) (lf 3162411))) (node (node (lf 1261025489527668744) (lf 6715398548333900709904) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14027415751) (lf 8855274919476792344620) (lf 14027415751) (lf 14027415751)) (node (lf 1974511) (lf 7748524298456525225992) (lf 1974511) (lf 1974511)) (lf 3490139)) (node (node (lf 30239321546759) (lf 783718697226534936) (lf 30239321546759) (lf 30239321546759)) (node (lf 16443482325) (lf 1080963973643829302) (lf 16443482325) (lf 16443482325)) (node (lf 1117027414004498644) (lf 8117450179329202356244) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 819744752043212816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214061027352) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 11677319192) (lf 57727112241161) (lf 57727112241161)) (node (lf 16711950549) (lf 1080966172667084858) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515496) (lf 11140464678) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5033271307) (lf 1116999921515298860) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 15101296848) (lf 9298240000213807661152) (lf 15101296848) (lf 15101296848)) (node (lf 8658067553) (lf 134155183489116) (lf 8658067553) (lf 8658067553))) (node (node (lf 3422724115) (lf 1135039058432458864) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 1116985074618269736) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 1062964968028889170) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391803) (lf 9003002015344788996178) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875818004) (lf 8264979093723850162192) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1513262256791027728) (lf 8855401020266358947884) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 111225898279995991730552880) (lf 108861046964236) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3244397))) (node (node (node (lf 1089541) (lf 131954482479128) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 117653516124184) (lf 129204361732267) (lf 129204361732267)) (node (lf 138003407855819) (lf 14362001480) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 115460130095146) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887652990688889487364) (lf 1116992774085738550) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 1008892084880998428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990851) (lf 909804096918732812) (lf 1990851) (lf 1990851)) (node (lf 3293453) (lf 990899676335603760) (lf 3293453) (lf 3293453))) (node (node (lf 1946361877) (lf 6715317483540607893520) (lf 1946361877) (lf 1946361877)) (node (lf 47833655336967) (lf 9150666016837537234984) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906726059) (lf 93467615510536) (lf 15906726059) (lf 15906726059)) (lf 3293511)) (node (node (lf 270351) (lf 136349106503696) (lf 270351) (lf 270351)) (node (lf 118211795902611) (lf 9150404811357684154414) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 9002947933666353479692) (lf 16577896691) (lf 16577896691)) (lf 3449251))) (node (node (node (lf 4764803079) (lf 774711505823563816) (lf 4764803079) (lf 4764803079)) (node (lf 15906218155) (lf 1080987063388209176) (lf 15906218155) (lf 15906218155)) (node (lf 68725987057749) (lf 1135043453861691464) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619436) (lf 108863597101106) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3154255887) (lf 123158389325896) (lf 3154255887) (lf 3154255887)) (node (lf 11584834533905444192282) (lf 9150593952646429409308) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1099008067021611204) (lf 13288333382) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522845) (lf 1098999263142838320) (lf 3522845) (lf 3522845))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 12282159251) (lf 12282159251)) (node (lf 44535120437257) (lf 7896026213243641315372) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057823917) (lf 945830694041813000) (lf 132507057823917) (lf 132507057823917)) (lf 3162451)) (node (node (lf 2214797329) (lf 783712100156669976) (lf 2214797329) (lf 2214797329)) (node (lf 64327672045637) (lf 131953073193006) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131093) (lf 882786895388868628) (lf 8121131093) (lf 8121131093)) (lf 3441023))) (node (node (node (lf 40133852209159) (lf 878297596391964716) (lf 40133852209159) (lf 40133852209159)) (node (lf 130853629149326) (lf 6715389547731715719196) (lf 130853629149326) (lf 130853629149326)) (node (lf 139103322218653) (lf 131956428636256) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056891) (lf 115462277578826) (lf 1056891) (lf 1056891))) (node (node (lf 44533509398537) (lf 16107724912) (lf 44533509398537) (lf 44533509398537)) (node (lf 2072763) (lf 6715398561528040243240) (lf 2072763) (lf 2072763)) (node (lf 1908841) (lf 909834883244310596) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 8707854102468317904964) (lf 3391789) (lf 3391789))) (node (node (lf 6107144219) (lf 8264925050528321617936) (lf 6107144219) (lf 6107144219)) (node (lf 16040730767) (lf 1008900880974020652) (lf 16040730767) (lf 16040730767)) (node (lf 1958119) (lf 8117504215927661133832) (lf 1958119) (lf 1958119)) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 11274616856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443416725) (lf 117659958689846) (lf 16443416725) (lf 16443416725)) (node (lf 8121147479) (lf 8117459186528457113620) (lf 8121147479) (lf 8121147479)) (lf 9664225296)))) (node (node (node (node (lf 1335429) (lf 10939334680) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 1135002771930857496) (lf 15637749927) (lf 15637749927)) (node (lf 16644751572) (lf 131953878499386) (lf 16644751572) (lf 16644751572)) (node (lf 1693423836756607080) (lf 111061815083046) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 11476770955) (lf 13087653934) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322978) (lf 819740898920677404) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1892581) (lf 666607518017028104) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 891803990382477350) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 783705503086870544) (lf 10134659219) (lf 10134659219)) (node (lf 11953940565910847266882) (lf 119858042454056) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1080992019110461608) (lf 76974940848136) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3350935) (lf 9003074078436385194076) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 9664266256) (lf 86322065875085) (lf 86322065875085)) (node (lf 15101206673) (lf 9150593961442522431532) (lf 15101206673) (lf 15101206673)) (node (lf 132507192074449) (lf 120955675049996) (lf 132507192074449) (lf 132507192074449)) (lf 3375473))) (node (node (node (lf 1409392645) (lf 138551552344088) (lf 1409392645) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 136347495497752) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1126020867820241098) (lf 16643981384) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 16980599019) (lf 134151828045866) (lf 16980599019) (lf 16980599019))) (node (node (lf 95117487743115) (lf 13087752250) (lf 95117487743115) (lf 95117487743115)) (node (lf 16577388723) (lf 116558702215196) (lf 16577388723) (lf 16577388723)) (node (lf 7315726437) (lf 1062926485121916940) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 936857579513495600) (lf 3522833) (lf 3522833))) (node (node (lf 83418980732527781374738436) (lf 7822122127965194256400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 98531217821732469624815622) (lf 783720897994670124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 108860778528776) (lf 16846250155) (lf 16846250155)) (lf 3457353)) (node (node (lf 778267) (lf 9298113855443775946768) (lf 778267) (lf 778267)) (node (lf 8929206034056162730178) (lf 8855274920576303972398) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 9932505108) (lf 16577880275) (lf 16577880275)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 92369916067880) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 1135039055815114776) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861204) (lf 131955623329876) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020102025498824900700) (lf 129754318340146) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1187983) (lf 138549404860488) (lf 1187983) (lf 1187983)) (node (lf 12550824107) (lf 9298275991627431346204) (lf 12550824107) (lf 12550824107)) (node (lf 7986798631) (lf 15570108511) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 8707908135768241799218) (lf 3522847) (lf 3522847))) (node (node (lf 14429905047) (lf 6715389541134645952528) (lf 14429905047) (lf 14429905047)) (node (lf 1663051) (lf 9150404810258172526636) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152620) (lf 1098953083654111240) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3293523)) (node (node (lf 319523) (lf 10469212184) (lf 319523) (lf 319523)) (node (lf 12544308438262509879364) (lf 9298167915131978907694) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905641320661) (lf 990873288056373268) (lf 136905641320661) (lf 136905641320661)) (lf 89619861536784))) (node (node (node (lf 40134926082057) (lf 878304193461829676) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688749) (lf 7822194192156302082076) (lf 62125695688749) (lf 62125695688749)) (node (lf 1135028616763703452) (lf 138554572243056) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 134153975529546) (lf 1007735) (lf 1007735))) (node (node (lf 82209907429036952849072140) (lf 981902379597906006) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1417373) (lf 8855220874082240544808) (lf 1417373) (lf 1417373)) (node (lf 66528037642313) (lf 1062957271447494724) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244337) (lf 8117504250012521594950) (lf 3244337) (lf 3244337))) (node (node (lf 12550643867) (lf 6863008529720864587792) (lf 12550643867) (lf 12550643867)) (node (lf 16040648847) (lf 116559775957036) (lf 16040648847) (lf 16040648847)) (node (lf 62129856946281) (lf 8560235080896750436360) (lf 62129856946281) (lf 62129856946281)) (lf 3473761)) (node (node (lf 100616656707719) (lf 1134999473395925016) (lf 100616656707719) (lf 100616656707719)) (node (lf 12618104422856248573974) (lf 138550679928886) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 8707800032884510294036) (lf 16712130791) (lf 16712130791)) (lf 981891930814890000)))) (node (node (node (node (lf 1335431) (lf 116559171977240) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1135007169977434136) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 8855401027962940342330) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130793) (lf 129753513033766) (lf 16712130793) (lf 16712130793))) (node (node (lf 11476885643) (lf 1116999921649516590) (lf 11476885643) (lf 11476885643)) (node (lf 7852154901) (lf 9297978754052024352796) (lf 7852154901) (lf 7852154901)) (node (lf 1876131) (lf 945830694914506760) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 8560172046994641551398) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 9663873040) (lf 12013723795) (lf 12013723795)) (node (lf 11953940565910645915652) (lf 138549740404776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 7231790284410349322248) (lf 1925227) (lf 1925227)) (lf 3227973)) (node (node (lf 14832345243) (lf 1080943082922901520) (lf 14832345243) (lf 14832345243)) (node (lf 1728595) (lf 9298276000423524368428) (lf 1728595) (lf 1728595)) (node (lf 132507124990160) (lf 882782497342357516) (lf 132507124990160) (lf 132507124990160)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 878297595318222876) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 14630469656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126020317460381850) (lf 1117009263874179144) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16846250203) (lf 13556596784) (lf 16846250203) (lf 16846250203))) (node (node (lf 95118293082253) (lf 1116999922454822970) (lf 95118293082253) (lf 95118293082253)) (node (lf 135801968320663) (lf 131951865233436) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693637) (lf 909808494965243924) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 990906273405468720) (lf 3424537) (lf 3424537))) (node (node (lf 116558702747794) (lf 6346436645261274316816) (lf 116558702747794) (lf 116558702747794)) (node (lf 1035945575395639430) (lf 8264925065921484406828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 120955406614536) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244363)) (node (node (lf 86441664369572614215221262) (lf 8855446040869469945872) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8929206034056095482002) (lf 954858784151896110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 114359142055956) (lf 16309182643) (lf 16309182643)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 981891932425502760) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 6715371533333206204444) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709890978005) (lf 123159664394326) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180253) (lf 120959433146436) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1171591) (lf 14228676692) (lf 1171591) (lf 1171591)) (node (lf 16845856939) (lf 774711499716657192) (lf 16845856939) (lf 16845856939)) (node (lf 15638257863) (lf 1044928579018416170) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 8560181070686570725444) (lf 3309863) (lf 3309863))) (node (node (lf 10330320810210796666888) (lf 8264916043329066860560) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12175328519691862294538) (lf 7822257251347178405932) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1957999) (lf 8117450172732132589576) (lf 1957999) (lf 1957999)) (lf 3424599)) (node (node (lf 1466531) (lf 1080949679992307736) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 102266795671606) (lf 14295916693) (lf 14295916693)) (node (lf 139104664461525) (lf 8560090972305744085012) (lf 139104664461525) (lf 139104664461525)) (lf 756694357259911184))) (node (node (node (lf 92918464454789) (lf 954857689941966892) (lf 92918464454789) (lf 92918464454789)) (node (lf 26941055115281) (lf 9297933718055750565916) (lf 26941055115281) (lf 26941055115281)) (node (lf 778327) (lf 9150666041026793046100) (lf 778327) (lf 778327)) (node (lf 974943) (lf 129756331606096) (lf 974943) (lf 974943))) (node (node (lf 114908697059469) (lf 1135026965952036954) (lf 114908697059469) (lf 114908697059469)) (node (lf 516155) (lf 100066832859176) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820840) (lf 1044943972181205062) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506485) (lf 8560235114981610897478) (lf 3506485) (lf 3506485))) (node (node (lf 12550627467) (lf 7896026197850478526480) (lf 12550627467) (lf 12550627467)) (node (lf 130855843971214) (lf 131952938975276) (lf 130855843971214) (lf 130855843971214)) (node (lf 62129722695729) (lf 9003074032256896827400) (lf 62129722695729) (lf 62129722695729)) (lf 3162467)) (node (node (lf 6715398561535624495238) (lf 11543085080) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16577650887) (lf 9150593966940080570422) (lf 16577650887) (lf 16577650887)) (node (lf 16577880247) (lf 8707809040083765051412) (lf 16577880247) (lf 16577880247)) (lf 1134996725959720976))))) (node (node (node (node (node (lf 286725) (lf 107213658325016) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 819750793317302296) (lf 1384489) (lf 1384489)) (node (lf 15101255893) (lf 12482838586) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 9003056024455457079316) (lf 2039929) (lf 2039929))) (node (node (lf 92368641532038) (lf 1008913530458210348) (lf 92368641532038) (lf 92368641532038)) (node (lf 91882494582086001678942224) (lf 7822203199355556839452) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 106390194929471084095471648) (lf 9298167939321234718810) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16779231470) (lf 134154512400466) (lf 16779231470) (lf 16779231470))) (node (node (lf 114358941237388) (lf 1135030262339436640) (lf 114358941237388) (lf 114358941237388)) (node (lf 614467) (lf 963862685005971496) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 1062960569982378058) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506487) (lf 8560280156475442823248) (lf 3506487) (lf 3506487))) (node (node (lf 51129237069837) (lf 837748700360425488) (lf 51129237069837) (lf 51129237069837)) (node (lf 62127843385361) (lf 8855392013067104190508) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225898279995991999184976) (lf 9395634188) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3211625))) (node (node (node (lf 1335443) (lf 123156241842200) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 1135009369000722456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003542139083) (lf 9298239979323086733370) (lf 138003542139083) (lf 138003542139083)) (node (lf 2040041) (lf 108863060230186) (lf 2040041) (lf 2040041))) (node (node (lf 24740957921293) (lf 963877534855512118) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 9297996768450533867548) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990891) (lf 9396019212) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 891820483057057840) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 6198808649475800924176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026937276495052932) (lf 8265123222106065813544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 8559955857719852957704) (lf 16040960235) (lf 16040960235)) (lf 3211591)) (node (node (lf 990878240020267148) (lf 119856431841296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 102158438020456222074355730) (lf 7896026214343152943150) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 1062926485121531916) (lf 7852679219) (lf 7852679219)) (lf 3375481))) (node (node (node (lf 882786900221427845) (lf 954870333855924252) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 59926672416781) (lf 1117009263874179096) (lf 59926672416781) (lf 59926672416781)) (node (lf 68725718605909) (lf 1135030259721961544) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732019293) (lf 15838576688) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 774704907278172292) (lf 117660831105096) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 2039977) (lf 8855401011470265925660) (lf 2039977) (lf 2039977)) (node (lf 16443613413) (lf 516144) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 1062964968028782640) (lf 3391773) (lf 3391773))) (node (node (lf 3691192343) (lf 7822176171160722800656) (lf 3691192343) (lf 3691192343)) (node (lf 44535120453641) (lf 819749695013699628) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091627) (lf 882780298319101960) (lf 139104396091627) (lf 139104396091627)) (lf 3211601)) (node (node (lf 2214830105) (lf 9298275985030361579536) (lf 2214830105) (lf 2214830105)) (node (lf 64327135158341) (lf 116559910174766) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 134150351650836) (lf 68727597867093) (lf 68727597867093)) (lf 3359103))) (node (node (node (lf 1122313) (lf 1116985077504344104) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 8855193845887406506012) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103053766813) (lf 131956025983066) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549853) (lf 127556637229126) (lf 16980549853) (lf 16980549853))) (node (node (lf 26939175837705) (lf 15033720928) (lf 26939175837705) (lf 26939175837705)) (node (lf 1126002723126591642) (lf 8855211866882985787432) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16577781927) (lf 127550328922160) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 8560235113882099269700) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 6862972500923845558288) (lf 1269787) (lf 1269787)) (node (lf 16040730827) (lf 9150422824656682041388) (lf 16040730827) (lf 16040730827)) (node (lf 16175194287) (lf 8560181037701221892104) (lf 16175194287) (lf 16175194287)) (lf 3195229)) (node (node (lf 56628540153895) (lf 819747494782369816) (lf 56628540153895) (lf 56628540153895)) (node (lf 14832803989) (lf 1116992771199664182) (lf 14832803989) (lf 14832803989)) (node (lf 1135041812513980628) (lf 8560172037099036901396) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 837759150552727568)))) (node (node (node (node (lf 1106053) (lf 100066497314840) (lf 1106053) (lf 1106053)) (node (lf 57727649128457) (lf 1008901980485435416) (lf 57727649128457) (lf 57727649128457)) (node (lf 136354475983060) (lf 1116994970222919738) (lf 136354475983060) (lf 136354475983060)) (node (lf 1693423836756623476) (lf 97867675353126) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5033517067) (lf 1135001675037114412) (lf 5033517067) (lf 5033517067)) (node (lf 3959873587) (lf 8855220867485170778140) (lf 3959873587) (lf 3959873587)) (node (lf 876645) (lf 9298276029010826690656) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 129757942218856) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570207763) (lf 702640708586242064) (lf 5570207763) (lf 5570207763)) (node (lf 1663171) (lf 1134999473396187176) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 1044956066809110620) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 9003056058540317540434) (lf 3440955) (lf 3440955))) (node (node (lf 10478164982626875817996) (lf 8855274904083629555728) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1513271053890756624) (lf 9150548925446248644652) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 111225898279994892218925104) (lf 111060070252556) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309933))) (node (node (node (lf 872488965) (lf 136350381572120) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 119852807815192) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410684874907) (lf 14630469704) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 120957688315946) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887652997285959254020) (lf 1116999922186387510) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11437512784544503480342) (lf 1080949679992668188) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990819) (lf 945832893937762316) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 1044942872669356080) (lf 3326221) (lf 3326221))) (node (node (lf 46731190542357) (lf 6862891436130552741904) (lf 46731190542357) (lf 46731190542357)) (node (lf 12027736550504451858498) (lf 9298239969427482083368) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943819) (lf 9127198728) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 778273) (lf 138548129792016) (lf 778273) (lf 778273)) (node (lf 133605361361107) (lf 9297978763947629002798) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 9003001976861882023948) (lf 16846332147) (lf 16846332147)) (lf 3473785))) (node (node (node (lf 2617368583) (lf 878296496611885096) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 1117015860944044056) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332555767837) (lf 117661971955796) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227619420) (lf 111062620389426) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9731956875) (lf 131952334995528) (lf 9731956875) (lf 9731956875)) (node (lf 11585104751532957909034) (lf 9298167905236374257692) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892455) (lf 13556768842) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 1062977062656868400) (lf 3359007) (lf 3359007))) (node (node (lf 14429642899) (lf 9150341744470226436112) (lf 14429642899) (lf 14429642899)) (node (lf 57729259970569) (lf 8043600165833586163756) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104396091565) (lf 990866690986606600) (lf 139104396091565) (lf 139104396091565)) (lf 3195219)) (node (node (lf 6509830169) (lf 819740897712504856) (lf 6509830169) (lf 6509830169)) (node (lf 51132995510293) (lf 136351119769646) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 891794094777827348) (lf 8389566549) (lf 8389566549)) (lf 3506559))) (node (node (node (lf 22541666230281) (lf 819749701120606252) (lf 22541666230281) (lf 22541666230281)) (node (lf 130853629116558) (lf 6862963500321660567580) (lf 130853629116558) (lf 130853629116558)) (node (lf 1135030266232520916) (lf 136354475212896) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056887) (lf 120959835799626) (lf 1056887) (lf 1056887))) (node (node (lf 82208726765350394861289480) (lf 16644595832) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12550774941) (lf 783718698971414568) (lf 12550774941) (lf 12550774941)) (node (lf 66528037642343) (lf 945863680263340100) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440941) (lf 9003002007648207601732) (lf 3440941) (lf 3440941))) (node (node (lf 6107389979) (lf 8855220860888101011472) (lf 6107389979) (lf 6107389979)) (node (lf 16040681671) (lf 1080958476085690412) (lf 16040681671) (lf 16040681671)) (node (lf 16040911023) (lf 8560226073697495678984) (lf 16040911023) (lf 16040911023)) (lf 3375457)) (node (node (lf 100617059377319) (lf 954855485616750616) (lf 100617059377319) (lf 100617059377319)) (node (lf 9003002017000365523092) (lf 123157516910646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 8560181044298291658772) (lf 8121147447) (lf 8121147447)) (lf 13087408144)))) (node (node (node (node (lf 1597573) (lf 13086818328) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 100060390408216) (lf 128104447402121) (lf 128104447402121)) (node (lf 16644833494) (lf 136351925076026) (lf 16644833494) (lf 16644833494)) (node (lf 16712130805) (lf 114360350015526) (lf 16712130805) (lf 16712130805))) (node (node (lf 13624254603) (lf 954870335063883822) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177395601554) (lf 100066027552796) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1925349) (lf 9127583752) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 1062940778772693030) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 819734300642705424) (lf 10403094675) (lf 10403094675)) (node (lf 11953868501719538221060) (lf 123156577386536) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1117020816129425576) (lf 8117197971152999383048) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3547567) (lf 9003074085033454960744) (lf 3547567) (lf 3547567))) (node (node (lf 10537361557) (lf 954842291477479440) (lf 10537361557) (lf 10537361557)) (node (lf 16174948497) (lf 9298167914032467279916) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 127552744914956) (lf 132507057856721) (lf 132507057856721)) (lf 3408241))) (node (node (node (lf 4630618117) (lf 878294296783290396) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695816810658) (lf 138546787188760) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 990912328639266970) (lf 16912449608) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16980599003) (lf 11945787440) (lf 16980599003) (lf 16980599003))) (node (node (lf 95118293049483) (lf 981891933633462330) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282290327) (lf 117658213859356) (lf 12282290327) (lf 12282290327)) (node (lf 7852597349) (lf 9932890132) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 990900775847247920) (lf 3326229) (lf 3326229))) (node (node (lf 117108525670547) (lf 8855139796094808195088) (lf 117108525670547) (lf 117108525670547)) (node (lf 12027736550504384708614) (lf 95669054717996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 111059801817096) (lf 15772246187) (lf 15772246187)) (lf 3490121)) (node (node (lf 188431) (lf 8855401004873196158992) (lf 188431) (lf 188431)) (node (lf 8043744303020015894674) (lf 9150422825756193669166) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 107762072190996) (lf 16577880243) (lf 16577880243)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 107213658587176) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 1135043453861691416) (lf 26941189349415) (lf 26941189349415)) (node (lf 12839366271999406669852) (lf 136353669906516) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067245805) (lf 134152364916786) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11745222795) (lf 138551552344136) (lf 11745222795) (lf 11745222795)) (node (lf 12550824091) (lf 6420241649148895789096) (lf 12550824091) (lf 12550824091)) (node (lf 6912794663) (lf 15838576735) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 7674737355146901635140) (lf 3162407) (lf 3162407))) (node (node (lf 963870385950048390) (lf 774698305577123856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1486246157188948034) (lf 9297978762848117375020) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 1135039063399415980) (lf 7305793433487435923464) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3342675)) (node (node (lf 352291) (lf 963856087935844376) (lf 352291) (lf 352291)) (node (lf 14832804051) (lf 9150666020136072118318) (lf 14832804051) (lf 14832804051)) (node (lf 139104664576213) (lf 1044916484390125588) (lf 139104664576213) (lf 139104664576213)) (lf 107212047581200))) (node (node (node (lf 79791760605864921497911300) (lf 94568939323436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941189333009) (lf 8264916049926136627228) (lf 26941189333009) (lf 26941189333009)) (node (lf 1135030266232471708) (lf 138555109113976) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007727) (lf 115462680232016) (lf 1007727) (lf 1007727))) (node (node (lf 82209907429036952849072136) (lf 1008923977362178134) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2072749) (lf 9150368779262130241576) (lf 2072749) (lf 2072749)) (node (lf 66528037642281) (lf 909835982755938374) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 8560226107782356140102) (lf 3375413) (lf 3375413))) (node (node (lf 14698127515) (lf 819734301850910736) (lf 14698127515) (lf 14698127515)) (node (lf 130855844004038) (lf 117659287601196) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129856913457) (lf 9002956938666584981512) (lf 62129856913457) (lf 62129856913457)) (lf 3490145)) (node (node (lf 127005875314855) (lf 783720896249823256) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430134471) (lf 8855392018564662329398) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 9002947938064399990804) (lf 16712130775) (lf 16712130775)) (lf 1008913528579162128)))) (node (node (node (node (lf 1597575) (lf 116561319460888) (lf 1597575) (lf 1597575)) (node (lf 32438747504683) (lf 102259413696536) (lf 32438747504683) (lf 32438747504683)) (node (lf 104576584825608357357961242) (lf 8855446063959214129210) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2040055) (lf 134151559610406) (lf 2040055) (lf 2040055))) (node (node (lf 13624369291) (lf 100066497462326) (lf 13624369291) (lf 13624369291)) (node (lf 20669939732) (lf 837755297430192156) (lf 20669939732) (lf 20669939732)) (node (lf 1925351) (lf 990866691188293640) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 8560181054193896308774) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 954842291477086224) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182341) (lf 9150539916047970631720) (lf 125908377182341) (lf 125908377182341)) (node (lf 8255283307) (lf 7305577260705321746440) (lf 8255283307) (lf 8255283307)) (lf 3260741)) (node (node (lf 10537312397) (lf 1116971880478736400) (lf 10537312397) (lf 10537312397)) (node (lf 50033618231379) (lf 6863008546213539004462) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507124957392) (lf 891789696731316236) (lf 132507124957392) (lf 132507124957392)) (lf 3506545))) (node (node (node (lf 13221568645) (lf 89620667236380) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 15033171992) (lf 1417261) (lf 1417261)) (node (lf 1810525) (lf 1135023662652096584) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 13959299120) (lf 16846250171) (lf 16846250171))) (node (node (lf 6346382602072256233604) (lf 1335368) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107986125593821334) (lf 136349911810076) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852564549) (lf 945837291984273428) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 1044949469739221040) (lf 3473689) (lf 3473689))) (node (node (lf 116558232961156) (lf 6420223621556246741008) (lf 116558232961156) (lf 116558232961156)) (node (lf 44535120453701) (lf 8855220876281263800364) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429734148749317144620) (lf 127552476479496) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3260747)) (node (node (lf 1269911) (lf 9150593946049359642640) (lf 1269911) (lf 1269911)) (node (lf 1744981) (lf 981880382318772270) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 115458653700116) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3441021))) (node (node (node (lf 11208417415) (lf 1008898686447255592) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 756690504137375772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 139103322218715) (lf 131955757547606) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599021) (lf 127556503011396) (lf 16980599021) (lf 16980599021))) (node (node (lf 1433743) (lf 14362894422) (lf 1433743) (lf 1433743)) (node (lf 16845856923) (lf 94569274638376) (lf 16845856923) (lf 16845856923)) (node (lf 15638257831) (lf 108858027065392) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 9002902928456405270596) (lf 3326247) (lf 3326247))) (node (node (lf 1261025489527685140) (lf 8855211853688846254096) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15772377291) (lf 7896044227642150830124) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 8560172030501967134728) (lf 7584210991) (lf 7584210991)) (lf 3490135)) (node (node (lf 1368103) (lf 1116978477548142616) (lf 1368103) (lf 1368103)) (node (lf 121510330785989) (lf 8855274924974350483510) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618513108) (lf 7305793440084505690132) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 878294295977984016))) (node (node (node (lf 756683911430455428) (lf 954870334929666092) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 62125695672361) (lf 6715398554930970476572) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843297) (lf 9298239993616737894484) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 134154378182736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 114908697059465) (lf 1080987066810892384) (lf 114908697059465) (lf 114908697059465)) (node (lf 516151) (lf 837761894499958824) (lf 516151) (lf 516151)) (node (lf 108807456308923179341512744) (lf 1062958370959122502) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 9003002008747719229510) (lf 3359031) (lf 3359031))) (node (node (lf 14698111115) (lf 8264961079325340647440) (lf 14698111115) (lf 14698111115)) (node (lf 130855441318030) (lf 136350985551916) (lf 130855441318030) (lf 130855441318030)) (node (lf 70926084186161) (lf 81373255860236) (lf 70926084186161) (lf 70926084186161)) (lf 3195235)) (node (node (lf 8486322024707362447522) (lf 1008900880973791256) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14430036119) (lf 9298167919530025418806) (lf 14430036119) (lf 14430036119)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 90119) (lf 94568939094040) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 837765192095219736) (lf 26940786663433) (lf 26940786663433)) (node (lf 16711868629) (lf 954865381221662778) (lf 16711868629) (lf 16711868629)) (node (lf 66528440393833) (lf 9003074038853966594068) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 92368641532036) (lf 1080958479508570156) (lf 92368641532036) (lf 92368641532036)) (node (lf 11216124826914795126800) (lf 7895990175650529263644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12987084341976450596896) (lf 9150666044325327929434) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658067577) (lf 127558113624156) (lf 8658067577) (lf 8658067577))) (node (node (lf 114358941237384) (lf 1117024659922944112) (lf 114358941237384) (lf 114358941237384)) (node (lf 680003) (lf 1008898681950765096) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 990907373118521426) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 9003056057440805912656) (lf 3522871) (lf 3522871))) (node (node (lf 51129237020685) (lf 102264245534736) (lf 51129237020685) (lf 51129237020685)) (node (lf 62128917192721) (lf 9150539918246993887276) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184944) (lf 97865930522636) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3309929))) (node (node (node (lf 1597587) (lf 123158389325848) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 589848) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510733373595) (lf 9298276008120105762874) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 111062083518506) (lf 2056315) (lf 2056315))) (node (node (lf 24740957888517) (lf 1008913531129298998) (lf 24740957888517) (lf 24740957888517)) (node (lf 11437260579116744491030) (lf 10469572636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1925315) (lf 76972189679628) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 936856480001851440) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 6346382602065745772560) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 8855446054063609479208) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 9002677715489687502856) (lf 16846266603) (lf 16846266603)) (lf 3227975)) (node (node (lf 270363) (lf 123154966773776) (lf 270363) (lf 270363)) (node (lf 120410953392339) (lf 8264961095818015064110) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 1098955282677366796) (lf 7986896947) (lf 7986896947)) (lf 3408249))) (node (node (node (lf 1105927) (lf 1008913529384468508) (lf 1105927) (lf 1105927)) (node (lf 1351139264859291660) (lf 1008926169741606936) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 51133398294557) (lf 1117024657037197384) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 16375513136) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 774704907479523460) (lf 119859854393416) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16644489384) (lf 8855419025868775440412) (lf 16644489384) (lf 16644489384)) (node (lf 15906676933) (lf 778288) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 1098993765584617520) (lf 3440925) (lf 3440925))) (node (node (lf 5838675991) (lf 7895963147455695224848) (lf 5838675991) (lf 5838675991)) (node (lf 57729259986953) (lf 100067101294636) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873069) (lf 891787497708060680) (lf 132507057873069) (lf 132507057873069)) (lf 3244369)) (node (node (lf 2214830097) (lf 756690501989793816) (lf 2214830097) (lf 2214830097)) (node (lf 46734814781461) (lf 117659421818926) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599349) (lf 765693303735009300) (lf 8389599349) (lf 8389599349)) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 1134999476013858856) (lf 13745036271623) (lf 13745036271623)) (node (lf 96218677297294) (lf 9150341751067296202780) (lf 96218677297294) (lf 96218677297294)) (node (lf 139103322218709) (lf 136354072559706) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980484317) (lf 129755660517446) (lf 16980484317) (lf 16980484317))) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 1532077) (lf 9150359772062875484200) (lf 1532077) (lf 1532077)) (node (lf 15503777959) (lf 1098976173398679602) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 9002956971651933814852) (lf 3309867) (lf 3309867))) (node (node (lf 1946378259) (lf 783705504831881232) (lf 1946378259) (lf 1946378259)) (node (lf 16040730823) (lf 11543314476) (lf 16040730823) (lf 16040730823)) (node (lf 1958123) (lf 9002902895471056437256) (lf 1958123) (lf 1958123)) (lf 3244381)) (node (node (lf 88858040197222780681601030) (lf 837761893560287256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16443416773) (lf 1135007169977581622) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982748884) (lf 9002893894868871446548) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 89619861930000)))) (node (node (node (node (lf 1138821) (lf 107214597963800) (lf 1138821) (lf 1138821)) (node (lf 1333122667527872520) (lf 1080959575597105176) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 15034138836) (lf 1135009369000837178) (lf 15034138836) (lf 15034138836)) (node (lf 1693419988264583272) (lf 107763280150566) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9597722763) (lf 107214061240366) (lf 9597722763) (lf 9597722763)) (node (lf 133603213631667) (lf 9150368772665060474908) (lf 133603213631667) (lf 133603213631667)) (node (lf 942187) (lf 9298276037806919712880) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 134155988795496) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570224147) (lf 756683904919994384) (lf 5570224147) (lf 5570224147)) (node (lf 1728707) (lf 116559507521576) (lf 1728707) (lf 1728707)) (node (lf 1117024664621465828) (lf 1062970465587028060) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506491) (lf 8707908158857985982556) (lf 3506491) (lf 3506491))) (node (node (lf 10478164980977407000588) (lf 9150422809263519252496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12396716473473078722576) (lf 9150566939844758159404) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507192107241) (lf 114358605185036) (lf 132507192107241) (lf 132507192107241)) (lf 3342701))) (node (node (node (lf 1409359877) (lf 136352529055768) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649227) (lf 123151745351704) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003407855771) (lf 15033172040) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 127554758180906) (lf 8255135803) (lf 8255135803))) (node (node (lf 9887652997286160605188) (lf 102265520717882) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 12282388647) (lf 1116978477548503068) (lf 12282388647) (lf 12282388647)) (node (lf 8929278100447367282850) (lf 990868890211549196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 1062957271447273520) (lf 3440913) (lf 3440913))) (node (node (lf 5704458261) (lf 702640711539064848) (lf 5704458261) (lf 5704458261)) (node (lf 12027664485213765386246) (lf 9298275998224501112872) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040943787) (lf 97865662087176) (lf 16040943787) (lf 16040943787)) (lf 3375433)) (node (node (lf 221207) (lf 8855391997673941401616) (lf 221207) (lf 221207)) (node (lf 133605361377491) (lf 102266258800686) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 91269397528596) (lf 16443662547) (lf 16443662547)) (lf 3506553))) (node (node (node (lf 4765048839) (lf 819747502097350696) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 1135030259721961496) (lf 15906218125) (lf 15906218125)) (node (lf 68725987057693) (lf 119860995244116) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227553884) (lf 114361155321906) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9731956871) (lf 136350381572168) (lf 9731956871) (lf 9731956871)) (node (lf 11585104751532957909018) (lf 9150666010240467468316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7047274567) (lf 14093639762) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 1099005860212703280) (lf 3440927) (lf 3440927))) (node (node (lf 12282159239) (lf 9297915697060171284496) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874249) (lf 8264961094718503436332) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135039063399416036) (lf 1044909887320358920) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227987)) (node (node (lf 6509830161) (lf 837755296490422296) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045589) (lf 138550143057966) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 909808493555744788) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539327))) (node (node (node (lf 40133852274697) (lf 878301994438541356) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941189365801) (lf 774704902646890524) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008927827197329564) (lf 138553498501216) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056879) (lf 127556905664586) (lf 1056879) (lf 1056879))) (node (node (lf 82209907356971112272592904) (lf 16913031292) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980074669) (lf 95668786282536) (lf 16980074669) (lf 16980074669)) (node (lf 66527500755017) (lf 990899676537126980) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359023) (lf 9003056050843736145988) (lf 3359023) (lf 3359023))) (node (node (lf 10537361555) (lf 9150368766067990708240) (lf 10537361555) (lf 10537361555)) (node (lf 13624729743) (lf 1116987273641525292) (lf 13624729743) (lf 13624729743)) (node (lf 1958063) (lf 9002947931467330224136) (lf 1958063) (lf 1958063)) (lf 3408225)) (node (node (lf 96218610196615) (lf 1008898681950502936) (lf 96218610196615) (lf 96218610196615)) (node (lf 1761367) (lf 131953610063926) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 7748569341049868779540) (lf 7986667575) (lf 7986667575)) (lf 954870333050617872)))) (node (node (node (node (lf 1138823) (lf 1335320) (lf 1138823) (lf 1138823)) (node (lf 15637749897) (lf 12214255640) (lf 15637749897) (lf 15637749897)) (node (lf 16644833492) (lf 138550948364346) (lf 16644833492) (lf 16644833492)) (node (lf 16712130805) (lf 120957419880486) (lf 16712130805) (lf 16712130805))) (node (node (lf 11476787339) (lf 963877534318641198) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 8264961085922410414108) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990885) (lf 882780300131205128) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 1098969576328527910) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 837748699420622864) (lf 12013707411) (lf 12013707411)) (node (lf 11953940559313576148996) (lf 131952670539816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117024664621465768) (lf 81372987424776) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3178821)) (node (node (lf 10537361549) (lf 981863889644355600) (lf 10537361549) (lf 10537361549)) (node (lf 132506252353681) (lf 9150666019036560490540) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587536) (lf 129751768203276) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3441009))) (node (node (node (lf 4630683653) (lf 774708756574732316) (lf 4630683653) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 14227767320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1126020867820241050) (lf 981901273039798344) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980598971) (lf 13153894448) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321394720901) (lf 1008913531397734458) (lf 86321394720901) (lf 86321394720901)) (node (lf 16577388711) (lf 119857237147676) (lf 16577388711) (lf 16577388711)) (node (lf 7047258181) (lf 882786897200971796) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 1044943972181000240) (lf 3375385) (lf 3375385))) (node (node (lf 85771907383428) (lf 9150287701274697891856) (lf 85771907383428) (lf 85771907383428)) (node (lf 15503909063) (lf 7822203208151649861676) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 114358336749576) (lf 1941613) (lf 1941613)) (lf 3162443)) (node (node (lf 516119) (lf 9150548910053085855760) (lf 516119) (lf 516119)) (node (lf 8929188018558074372242) (lf 9297996778346138517550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 108861583835156) (lf 16846315731) (lf 16846315731)) (lf 3375485))) (node (node (node (lf 13355786375) (lf 11275624488) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060971) (lf 6346436651858344083484) (lf 61026184060971) (lf 61026184060971)) (node (lf 12839492372788973043740) (lf 138552693194836) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245789) (lf 108864805060676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1171595) (lf 14227767331) (lf 1171595) (lf 1171595)) (node (lf 16845856947) (lf 6715389554328785485864) (lf 16845856947) (lf 16845856947)) (node (lf 16040927463) (lf 16375513183) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 7748524331441874059332) (lf 3211559) (lf 3211559))) (node (node (lf 18143619751945) (lf 94567664025616) (lf 18143619751945) (lf 18143619751945)) (node (lf 1486237360089219082) (lf 837764093523214380) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 1135037413930598572) (lf 7674728314962298044424) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3490133)) (node (node (lf 1368227) (lf 981870486713761816) (lf 1368227) (lf 1368227)) (node (lf 14295916741) (lf 9298239972726016966702) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028069) (lf 1062930883168043028) (lf 139104933028069) (lf 139104933028069)) (lf 734172510832263184))) (node (node (node (lf 79791760605869319544422404) (lf 107213927022636) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62125695688745) (lf 8855211860285916020764) (lf 62125695688745) (lf 62125695688745)) (node (lf 794719) (lf 8265123246295321624660) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 120960238452816) (lf 1007711) (lf 1007711))) (node (node (lf 82209907429036952849055752) (lf 1008926176385433690) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2072733) (lf 9297942731852075089960) (lf 2072733) (lf 2072733)) (node (lf 62129453998121) (lf 945864779774967878) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391797) (lf 9002947965552190685254) (lf 3391797) (lf 3391797))) (node (node (lf 12550627475) (lf 100065222246416) (lf 12550627475) (lf 12550627475)) (node (lf 114362766901390) (lf 119858310889516) (lf 114362766901390) (lf 114362766901390)) (node (lf 70926084186217) (lf 9003001974662858768392) (lf 70926084186217) (lf 70926084186217)) (lf 3514795)) (node (node (lf 100617059360903) (lf 819749693805658136) (lf 100617059360903) (lf 100617059360903)) (node (lf 16577650899) (lf 9298122883533751631926) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 8117513229723985657876) (lf 16712130743) (lf 16712130743)) (lf 1080953530431176720)))) (node (node (node (node (lf 1204363) (lf 117658683621400) (lf 1204363) (lf 1204363)) (node (lf 58827026571307) (lf 12482723864) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510733439179) (lf 9150593969139103825978) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114409) (lf 11408900138) (lf 16712114409) (lf 16712114409))) (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (node (lf 169332575715348) (lf 102265050841116) (lf 169332575715348) (lf 169332575715348)) (node (lf 1990887) (lf 1044909887320743944) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1044928579018031146) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 1080943082922508304) (lf 12013756563) (lf 12013756563)) (node (lf 125358554259650) (lf 9298113868637915480104) (lf 125358554259650) (lf 125358554259650)) (node (lf 7315742795) (lf 7674512142180183867400) (lf 7315742795) (lf 7315742795)) (lf 3293509)) (node (node (lf 121506572181645) (lf 1134986279256653840) (lf 121506572181645) (lf 121506572181645)) (node (lf 102158438020456222141603906) (lf 819750794525327406) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132506990739664) (lf 936825693676109836) (lf 132506990739664) (lf 132506990739664)) (lf 3539313))) (node (node (node (lf 10000375941) (lf 107212853280796) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 16107044888) (lf 26941055131661) (lf 26941055131661)) (node (lf 53332555817045) (lf 1008926169741606984) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846119099) (lf 14093533232) (lf 16846119099) (lf 16846119099))) (node (node (lf 702640716170477700) (lf 1597512) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499305) (lf 138548935098396) (lf 1499305) (lf 1499305)) (node (lf 15906709733) (lf 990873288258060308) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 1062963868517138480) (lf 3490073) (lf 3490073))) (node (node (lf 954848892909928580) (lf 6715371526736136437776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57729259987013) (lf 9150368781461153497132) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314407980) (lf 129751499767816) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3293515)) (node (node (lf 1269903) (lf 9298167898639304491024) (lf 1269903) (lf 1269903)) (node (lf 51132995625029) (lf 1008901980485648430) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 120956211920916) (lf 2007157) (lf 2007157)) (lf 3473789))) (node (node (node (lf 13355901063) (lf 1008913530189774888) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 92369446043676) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709890977949) (lf 136353804124246) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599005) (lf 129755526299716) (lf 16980599005) (lf 16980599005))) (node (node (lf 1187857) (lf 14630469667) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 7822194198753371848744) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911047) (lf 111057050353712) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 8560226106682844512324) (lf 3424553) (lf 3424553))) (node (node (lf 1261021641035644936) (lf 9150359758868735950864) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14698504331) (lf 8043618180232095678508) (lf 14698504331) (lf 14698504331)) (node (lf 16175194347) (lf 9002893888271801679880) (lf 16175194347) (lf 16175194347)) (lf 3359067)) (node (node (lf 30239724216359) (lf 1134992876326060056) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510330785941) (lf 12214403126) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982863588) (lf 7674728321559367811092) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 774708755769425936))) (node (node (node (lf 79174032212100) (lf 963877534184423468) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695672337) (lf 6862972507520915324956) (lf 62125695672337) (lf 62125695672337)) (node (lf 12987084341976450695248) (lf 8265123247394833252438) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056439) (lf 120960372670546) (lf 2056439) (lf 2056439))) (node (node (lf 114908697043081) (lf 1080987068958376032) (lf 114908697043081) (lf 114908697043081)) (node (lf 516143) (lf 102265856147496) (lf 516143) (lf 516143)) (node (lf 108807751456828358694338600) (lf 945866978798223434) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 9003056051943247773766) (lf 3408183) (lf 3408183))) (node (node (lf 14698373275) (lf 8855256889685120040976) (lf 14698373275) (lf 14698373275)) (node (lf 1712209) (lf 138550008840236) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 666609713886167052) (lf 62129722499121) (lf 62129722499121)) (lf 3309923)) (node (node (lf 8486285992611741450374) (lf 1080958476085461016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16577650839) (lf 9150666024534118629430) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 8560280123490093989908) (lf 16577781943) (lf 16577781943)) (lf 89620666875928))))))
set_option maxRecDepth 524288 in
private def p31110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1433e44918efa12423bdc77b09211b4e3c084908da31dfc24841bb8da206ea367c6d303751b3636781ba8d3b1b340dd400b8d3a002a34cc69900151a5634a800a8d8b072423b84850ede1eec362816903161ee4316864d0eda1f1c384829b059d0b2e17d82ca859f0bec16742d185f60b421f8c47b07e10fce23d83f286af0c141ab435b860a0d6a1aac30506a90e8e18383a2a06711dc241447f88ee11fa240c47709010c9618483249fb7075c7ed432786120c9a7f1c1d91fc53f7e1878fde9f4b130c7d24f9389ce3e4a7e0c5231f813e5e2dd8f969f070c347c14f6786023d9a7bdc2fb1ef50c8e1848322a06301043584f3989863ce2799c4651e653d160218f4484670764119423783b208da11ac1d904690c861848320863f0c2418f43b3861e0eca100c1d7040107f60eb81fc8407075c101423983b208e2793c0971e4d0a460ed8290852b076c14a43bb861e0eea1dac30f076907ee0eb81fa86770c2c19d429983b60a62149c1db05250a5e0ed82968477076411d4361861a0d821dcc30f07713c861868f209fa307647e84f7783b63dda817c0410e7d150e0eb8542a05b13042ef502b8aca1672814c10700b207fa7b1c47709061dbc3dd86c505f605a47b1818d0192409e0508100a04b0574811c7710d771eac35d40ed838e029407681b1031140860fd820109c209aa80fce470c8e390208cc119027d40762b2826aa037099c06c80d100f9406601b8318a02f0fac2f0501589821444809c49f0bbd1b7e3d586de8ebb1ddc3ae47018f561c02808c0590385403e2b28598a01b0f9409d500b8a8a152425750098d0a09940e1500781b20354014431986020c62802c4a1003a07fa801c0d11ea940060b4818a9fff0f247714ffd87a20f247724ffb819a070a7fcc4bf0a293fde347844d1fd63fd60e48ff38ef2062c365c7150d9510760b6862f073a10727ebcfd71cb236d41e18e5a890f11dc2434325807a0c927f8c4dd0a293fbe2b0855f095d3fb63b887a98f561ea27f5c477039211342414fe99c023bb41e38f0a9fcf19fc3344fe59d6237641e38ec69fc70c3429a84ae9fc31484044849104461e04374c7130dd13f7e08c83b89fbb3f647edc05504013f6627284e10d090ede1878119076d3f5e7eb8dbd077e36fa7ebc3cd078e39fa7eac30f076d1a963c3876b0d49169e01d8082854b134c2d382a51fa712440f586a10f013f4629a809f04713f3e34385c70c993f3605d81049f9715b42b484ae862b0c0418a422583aa02241124fc993262a9c0528b669f8f0d3425b83189e83090c0448f409f4f14840ea80891f4e089437186a89f8b3194639844118d53d0618285231e823f027e1c0351f7d3f060ea808d04493efe25d831a8e3f1dac38f4fbd8c460fac09d82f70bc13eee26286630bbd3ee633283e30bc11ad638986b49f6f127424f86409f6b125424b86409e5b139c7964fb38262062a7d8c3931f5f034c1bc4fad81a204127d5c30109760c5a7d4c0e7134d3e9e044802c9f4b12fc72f4fa39f161a127d0c08d04453e7e5bc853918dd3e7606981029f37397c25c8e609f33081c7074f9782460eea155c2fd05551a8e35187189f2b00c418b4f93855e3cb27c8c14d005205bc0e146ef8f8e1bba7c7c76f1f1b1eec3624f8b8c6618c42574f8988862dda063c0d1020d030e061800f018d07fe0eb81fe9e5b075c7964f87898218842884f8581a6041a7a3c0dd1e8d3e0e04a83609f0318e41d684368eeb1ddc3ba4f7f807e3df67a480289ef718bc0b682ce9ef3157c342432380860c8a7bbc5bb02460a527bac0d102011a8e3da86a29ee715942cd4f718c6e1a123acc7590f8e1ada016c02d01ce02aa7b7c667029d3db616c81c29ed70c5c2a08f698e361e2e3d1878a8e6f1cdc3d987169ecf12f401b83d106353d962c786849ec707240dd84830d9a1f1c3b640af830e02ba7b0c1470bd63d7e0b08f5d8c223d6e35f87770f5d3d661f5813a9eaf158c2cd4f558aca09b27a9c2fd028a17b415686111ea31bf43e387a4828318d421b413b8282004409d4f4f9a26091469f4087812602f2042c087001a021230cc6190d09150e26e8213056a0174100453f8a86123429f4f4d9e9204da7a5c51f0a813d2608a811303853d1e2b783788f2715bc1be46dd80be00a2350c6a10db91cae3b5872a8ea319f42c587c50f8e1e4a391c7b30e6d1a4e3498722800b001400084d103d11b8e3d986e28d371a6c3a84785899e0cc234bc6970f091c9634b87249e8b0c241f483209e871cec3d1874e9e830d6434f86e69e7f150479ec7370f661e2236bc7b50dad3cee26084c31cc11cfe18484c306451a7e34f873e8dcb1b5c3da86e49e730fa479bc30906493cd66c484c31b291b563d986d48d630c2419145598ee615563cd86b0829b05340a88028829f156424a85548297053c0a580289e6718d4798c175086d3cbe2cd84bf0b393cb603082009e571c243e387b68bcf01e403d802881db02940764229845209aa2f0c5e7092e1782794cd851c8a090c70f4f2783ae097c1194f259d223c8e72382451b313c860b8817506c10a3e0eb849f051e080a769c8e3073a2372750cea11d46160c7694ea18afe15e47504f1f985e0e1c4c94f1d80b23c6e02e81c2864f01041934f19807e04fa78bcf171e3200b46be4f199a2e3c5e01780331a25) (ReplayFast.packedGroup 6 0x5142f682aca2ab36541228e42a2a73e7c635515196d627f45c88b4f09e63d4a8a7c4f3165d453629c8652a297054c20151498882277a8a3c62b207545160e68160a28717ac3065141828a051c5a54121828a44ba08ec121023a070a89fc4f706a144f61d38414a27700f40415139848a3a2289bc14302c144d6521844f13a544ce0a2814717d544c600780170105298e5318a7504fa2b22897c68f21030734840512d8a722df2895c00d002e0312894c45f0915427e037909ea15f08dc2b390aea1af052486b50bba1760c5a893c52b046d449638482d0a24731b4890cc71223f0e04619511d935631b41c38c70a23709ec0528d848a3305ac2238fb28a2f145c2498518a0fb073c83e80f4a23300e405e5021838e04ac03786af02c5038e23b81472042121a070c16905f6071c071818901c20394885c6cd0d760562071c6c70d861aec34e80e302b11b86370910b18e1445e26285dea22b01240f551138496053a86dc56f21b544461259046a21f01bc0b0510d8a6608e2885c64305e6053c5be827f0a723912370c6e1135544260c581af02b11f3609581c503151b8663886430dc20b9c061814f0f9a09fc5be51058c56193a3e6cabd0f9a2df26d2c0c3029e3692370c6e1220a2af2883c6bf0e0944160e38a4117e230540958145051a18b40b4815d059e440e38586b8a0db41b40c85101825643fe14690cb8c5a05a416790cb03151b8663882bf157a2c6414081c7148204ac036816318661af427b86e1041d43f6636844f157943ee34586c4a1f300ec03f50f79fc201fa87ac16f026a06927bdc28d1ef543ce14682cea1e3112c0e690eaa1cf052487350ef822e0a42876c28104fe2b9a875d03321d340e432650e788f60bec2f7828d05564396383867ca1c70eec1f6503b8d1640ea870c26d03de07dc16350dfa00e09b286ec30f061a10d286dc0dd04d943660da80f4a1af17bc15550838706420a077c555030a03ba86ac07f21a7006409b50d18b9a04c47005049a0920622867c179038543360df8378a1971b2438747c382d218b43e1818ca1931aec36650c7809213447ee50c58d961932861c03f01791b1622786c4a18306fc21c44918d2e1242823c0dd208d42fe05590bd8d5a1c820b3c00b0dcd04a60948166a17713fc85cc6970e3142de01d8fe1005142d681c9032a16706fc08350b1807a0c82857c53506f142b602f83fd09c60cea855c54d0b351d6e3ad8770a153052c16350a782de05c42f350a5816e3e42851c06502c142860b781710051427e0a281608d5f1abc07a5023890e408c0b1478f8a821ab43c7509d8bf21a1284dc5b50d0942660a282aca12f00d4056509580ae01fa849c53304754246227868b0909423e0b4862d05a142362958234a1131594068859d2112041a845c7330ee5422610a8f54a10f122c0d18faca10b01bc07a5083839e01bc840c4872046058283fc041064115a6133826d0ad208e2357c6bb0d5d41f62ac8486a0f701ec05c8108a0f318fc21d416782ce062a83bc54b095d41d605c80b3005141ce21d8439074e11d2838c497052941be01f80be844f089c135506d8d8e1aec0ae506b8ebe1b0a3e1c64f0d971b2c3e150698286070a833c05503fd40ee81d8484a0cb13740ff5063898e0c7a235c46b091541860ba8438a0bf139c19d505d82fe18fc21c505b825a062a2c6c2d1043609aa2c4c58d0cde162282cc0d104d5415e7c7818ca0ab034480e505389821452828c039209f0254062504d8c6a10e2825c18b20933e3435c479d8eea1e727dfcfbf01e9411e2b7826aa08b13747ed504389b61452820c4c3063d40fe34d871ca07b40cc81dc64f20731e843b750378416390a81ac6e90da5408634e876c9fc3014402981c29fbb002c3684fc7897e14427dfc6b30f3d3e9e2b1837a9f43158c2cb4f998ac616727cace37097a391a7bcc68b1ed7113c8194f63878a372a3e7cd17079235023e6c539014a3692388c7110ef11f2e38482ce8f93048c2dd82968f8f0dfc05081088f7707247b147b983aa3f823dac3011ed51ece0eb9020854b074c15247ab83ae3f723d1cf991c6d120e3478482815f00cc057441d88f210723cdc2431f4d1e160188fc68c6718cc7bc477786023efa3b5c3011f291d8e2918fa08e2b0c0c3c2425d85fe0972110c1d50441088e0ea8222890b11dc242432d86060cb2199c30306650ab617e82ac83d7074c0f541e983a607a20f3c1d303cd0d66182835885530bf415442a785fa0a9a166c2fb05990c5e180831686270c04189431b86020c6a1d0c30707410cbe181832e86630c0c198433586060cd21cfc307073d0e9618383a48d9f1c5436747118e2a1c42383c7150e0d1b0638a86c08d671c5435941bb8eee06ea3abc7770ead1b263bb86c88e6b1ddc3b147138eee1cd235fc7770d7d1ab638986ac8d4f1c4c353400b8ed6002a355c76b0d551d4e3b587528f331e6c3cc47338f361cca370c79b0dc11be63d586f88eb71eac3ad47318f561cc23d0c7bb0f711c2e3dd870a8def1eec37b46eb8f761baa3bec7c70ef91a763e3869c8ebf1f1c3af47098f8e1c2237ec7c70df91e463c887a08ed31e443b447678f461d9a3a3c7a30e8d1cee3d1873a8de71e8c37947458f6a1d123bdc7b30ef51d2e3d9874a8cfb1f3c33e47c58f9219f23c0c7cd0cf91dfe3e5867c8efb)) (q (ReplayFast.packedGroup 6 0x11521a9c03d0086345c1f085a3077a0d4c36b4e739a760e6c16991771a560d8469a841b0a460e8c7a18e62851f0abc14782949b7315c48cf475389ba3f4a0f3c2a303cd002e01e80430016043468b400b8d3e1e3401e800b0a36168c69a8db90e9e1cec3a98e63811647726dcc3bd007a0e8c20d87528f9f1c2c167400b801a00440158043007a0ef4005475387c234ea005c00b044b34bc14d8d16801714d429484a5093a168c1838297052a0b2468b8d3f1a5604340ea8089044a1b9c1578753001634a41d0804f07de0cec699478d807a3502247c48f07451b5e0868d351a76022c20d83a30e9e1cec1ab46ab8cce0e9234fc02d063d140631a8432874b14ac1258556866314ac2a9432b8bfa12ba18ec2af1e6a127c10041678a6a0d82016c041007a010c18884c9098e0c7426181670f9e0034007802b065600b41e48d98805b0034007802b06560f0c1e48e8f1d223a2c79284b1005a39cc198820d1c8d0cc6258850106c6122473484cf068e012c198872d0d261a9c3c1807509fa037c1d245019cfa0d3c056c0e70212264a016c02d0d3e1aa2016c08b005a02b473e8183091211d43218f3e874b15c41cc432b9b82345c2588d7d0656370c6e284951b720d8420c8e630dae0f046df85a309261aac2808789074a1e32731c20d1b651aae3c18787074b1a4c3a586ab066236dc19d836307de36ec1d280090059140625885011b760d8c2448db71cc613fa280c34f0af214fc2e285009fbb18d43424f4182ea10ea731c605082d393630e86849b0f1a1446bc4170bea103a195c32b1b851ba61518294865737141e08dbf1f821d0439186ad0f12147c04586d7065615040568dbb0c86060c8cd46d7848a36ca34fc7231f8113be1b781c28657147c2bc853c82cf00340b3832b1a2e35f46e184b109260c1c7a08dc51b76168c88a8db706760d8c1f78db90a3e3f0461488d70e7a1a7c3c8869b0da20e7c27784190836173c62a8dbf0c86102423646a18c8e114a195c497092a12c4249802b0022003c006810d0dae168c3508d3f1a260cac3aa86e9053634bc14b82c905a60894695432b860e0e841d183ef08320cec1b08d331a6a133c045851f1852235c1958fdc8d43125c2588d870d42168c0868e110536124c731874f0e763932198c4cf068e0cc2726cf411c9e30a41a38e4b06c639347e0c08b0a3e0d62731c3a107de0cec88a8e4a9c230a6c72946a18d42168c0868497092a12c42499071052e082c88a830723fe1b9c3a983a107460fbc20c833b06c23842350c4930962168c0868497092a0c1c14a82970d421d541d083a307de106419d8361222a38461648e671cc60abc1698e111c4a235c26882431f811a8615186e90d4239548ffc2af0592386c11282d31c1108962908243044944561a38c289b0f168c1838d870f353f4e15782009cab134488a4d87852a0a5c6cb82a3055e0b4c6c08d8303a6134410580490a423f4a369c6a10da51e6e14d8d868daf1b5c6cc44ff899e0d1c27f46d78f363a4234ac6d70d291e6e6a08497092600440068f411cfa043461483471cd20cec1b183ef1ce6022c28f83590e7a1a6c1d085a90f3639527a0c34f18511e6e14b82c905a638cc3cd8f411cfa0d8c7394f35855e0a520b3cdc11d1e00ac0088e8d092e3cd408683071a7a0a6c7288295052e0abc16482d31c3238bc0e980490a42090c0448167044947f6300914a9e7f022c28f8f3f06b10a160f4828523f71bcc36c51f9803e03128fbc41f1fbd079600f80c083c7074c0f181e51fb947d63118fb8a3e700e40624111822216a41d151f1898a17928f7c5290aad47b631185e2a3d7188c2f051e98d421c828f3c017018146c601c91b0a3cb004400f80bea3c70c6c7b4853ca3c3007c14851df894a0a4a8eec41b06b50cc60258330a3b3133c8ec51db80ea1a9427e51d98686160c27e51d7899e13f28eac59b0a1d474e30f850ea06b00c418c86a300e93f0629190351f81474624e8556a36b08d48da8232a39f12742a751cd898a1774252854ea397051c8a191c99eb605728e3c4c50cc217728e2c4a50bbd470e0068019027947061498291093e46fe00c8202a37b12241cc51bb8a6a027c11d51b98a460d628dbc4e700c2080a8dac49d002e080a8d9c5291f0546c603f91af802e02fa196c4cf065946b620f8f82a3570fd48d4c0570675469e04580aca34b132418f51a38a52153a8d0c4c323190c9e26183269e73010c79c519f8c86153a8cec5b10525466e2448474a33313042f15197812608ca199c347099e012c19943b787ea0eda8cac3f52327136c19d51918b5204441d0518f89920f9c192518d807a1ac28c5c55922d9462602a81faa30f0e547d3518585f618b43be518383b2075c134509b8b72426a154c5ed051a0aa2327c62d0c9d08a60149007045146062649030a2ff0e5c245517d8bd618228bdc52b0a9d45e62f5814707e51b760e1811d0db945de0bf863f086d43ae34590eaa2eb07340378383204545ce06680cf005145c60b4862d059d45be3458441090945b60e78383090d05262f78149055945ae1748568a2d3051c2f583f0a2cf1c0438651658e161f128b1ceb706823ab28b0d0390ca5457e3b887730f521e6430886790b09457624391570e0e1de27bfc09303b23dfa8adc093018945660e4816b0886415e82b9032a2af) (ReplayFast.packedGroup 6 0x15f469e8e6525060d0472e84c91d1e4a2493a804106420f8474392290c8e2dfa944c57b0afa4a1c2b792b71ea64ae2941d2af13f12d5e95d821906ce077416282bf092e4af44fc8b4516de455c37f86f7215249d407d92851ca60a345ab82eb05d22dc453785c702560a82854c56f25112b5695d84b115aa42a42bd808501be03fc6ca92bf217a132474783651cde4a0c79f52a38106005c9518fe0a17b132c72e8fb91f7a3a1c6e083cd015e42f47e152bf81fe365407e83671cca0c0c24b849509621a0416087ab250a386472884d52596132489d8e8f002e3f842d292a3046e38bc12a87b8a5474afc93050a99d1a42a427b8adca1531a0456d84f504122dbc70d82c10f552b5695d849909264b242bd8d3d254649d407d8b67259e4b4472e80412582070c8548017012638bc9698e1924c2081c12a8ad4a5a70ad410052d186820d9c73252cf892e0b049428e51259613240208e8f251e0a6c6e052cb8c46132a951d2c90af634f495a92cb25454b3649d827915a94b2e037807312754b2695d8e8d1a7e083456d836725794aee964857f25754b2674685831cf54b1e24486688f6b00c43da52c58db21bcc14152c387c241fa960c091032e031295fc2d90ad14af674692a91a7d4aee2bd8e78a573244413c89f4a56f2cc413c8952a4b3003c92c5289a512255295acadb05022552959c04b20694ac61eb91fca117422c24352af96de3d4c5a247338e661eb2956c2d9013615a2955c2d904714aa61a38e66a54f2e440e692a58d1e481a949c68125254a8e488828113c14a1614a829305aa046c0e1512d8d02034c0838393225a2e6c33482f705d610f494252a1834204ea94fc1c9240d4a760498266a53704ac94cd025090d4a5e1758296a1db43b44af529582ba06bc0c452938b96171c5c2928b17314a462bd8b7aa4f71a042e3927b17314a3e0ce8f4ca50f15bc943528d83820402352c6a500e94a2e2338668a51309e4599528792be09e459f5285972629e43dd8b64a507171c5be5281892a4984915809305d2031293fcb890b8e2e1a93ec19d026e007c05e506d82560714836527b8cd249e60d180c2a4ef04741dd527581a60402903d207090d49ce0978a72924f0a04493527187c6105a937c5ed0c2149b62f690e48d4700c403a86a30ed549ae7f68486a4d30d0473352678d1a17b4932c5850c22498e3d48796a4c30344133525f8ee61e642c2525d8c4a145a92dcae515ce13cc56d5259802e01fa3c1c1bf020113f601c80c0800b13441a484fd0f061e1c36a871f000a0c5a1a9c353062d495624a849324a9495e3d2860ca4ab09840ff9253802e08da928c2610469493e13b8b6ca48b125c24982af1fa6006414c4229a30608a2811c1cd2045038e0e680e2a1c3036487047b984861ee23dac4bb0f69486625c92188f1b1a1c3c651478882451a8aad1551d194536344914ca1e31a2c878509f8396427a868c45121a1490e92292429adb135c6b6524d806a0c6a241c4770905492e3478f528447090c11148218c02208272ac20b1ca90ede1ed83b6a12307248484fc386023f0a3c2c3010f091d8e0ea8762a30f034c8c35249837e0412923c0e901d6344a922c27504e2212a921c7db04de1f7a90ac4b724294906020904e844702242908222a47f107c1b0523d8ad208ca91dc03b027948e626b84d90d093b7e2318edea46f17b41554efb8126023c1354edf874e3cc276ac6830d0216f47f74d73894212642874d639ae60d3c1a18d629ae73bec1a28d729adb149425f84ae9acb085c0424d6180b6070a6aecd5d07060e044d44d5d934e0e146354d5787960f446ff4d559aaa355c6b683471ac9355e6aa8d611aae0d0c6ae4d559aaa35b476a8d649aab35846aa4ed59ada0d3c76a4d659aca3b7a6b6c34b1ad93bd677a833f067a3c1a77aceff06923bda76dc4d103d135b61a683411de935961a783451db535866b28d6d067e35826b2c349067a359274ec34d06823a7291ad09b052d452e06981c290430f648a5481f903e208425752338ece1d3a561c9dd025e2b0a918c39d088e37da14fc28d053d48be2b384aea45b02742138360a457024c11c52298d0219a22c6c165037e1632913c1c9031548963479142a447110452140f5850203d2731c5b10bbd123e20d848f1cc5483e01e920ea44308447ed521f894a125c2ab521d812608da396c6a70e59486e1578292a433191c2e74c7d8b9631f2142c2550509485e08b8136a42b0d343b552138a5608e2908d0bd062d483e108920d80aa020a088c41b0221482e08b82968d331a6439d8fc0a41307343479033240f3fb43085205a04a40ca901c51f0e9e1a6c39d871d06b6000c3bb520185ee11b28ffc41b0c8e31a28f1c51f08360d528e8c49323a147762639030a33f106c1df8c4ea2cb00441da5149898e44561f0831e949f16c414b4a4980860fa409e445588aa293c523844f1491293e2218449149d1e763ce858aa17318bc8b28f7aa0e312942ab505f84aa07a27cbc30f1f2d3d0e12780c29ce7147c25d91e293af018482f478d88ee112c2e284830daf3fb4306445593ae45244ec4353a17213f2005c041007a010c008800f07361a7c1de878d0b46002c68b810d044a0f8469d81871ce60a5c2dc83531a6a0d8420c843707463c843a7876708aa0d9484d44559a6e3e744988aa70706))) (q (q (ReplayFast.packedGroup 6 0x2bce70d82451b0124f6579827f04e609f449e52f98a163e9406992f702094a0e3418083058e00647f092cd25054bde01c90aea4ab208416350af81064b047f04fa5810a142a73dd2df215e1b9404982e92231001673d82451b1200146c04e7b9cbe386c002c20900091b9673d82451b1d142e11184950dca4954261925d0a1615bc0698e0d020e0dfc1b392f51f4a090493a921d25ca388c1a08e24a5eb0afc97a8273188e28c462092a717c54bd65df8bc314124bce9538b9ea5e314e461a52efa5da2c241378bc0a5db09cc13e8aeca4ab1b949749254a5d70d1c6c552e98432124c2b782bf253f4a7c93a52e182fe0b9292ad2e10dca088c24a92751f0a495490e836725d64af4584525584461b949708f8524ea03ec050849525d24bac10d92552456024c13382eb05d2070c0a192ed25aa132c3118c7124fa28fa976cc49155a28c40e2812b02ba1ae47c686eb0dee0644123864705414bae972820d253b4a7474652e9a5c22c5a973c06103fd34a669482091a794b4e02e92d2a5c34aec111827d04e61b9424a92750ade2bb490e92e2a5ab010406252538a722c6a372c6e5044526be6e0857b1b851b9697089af06fe156c92984eb0982189428b92d513820afc48f897f254e0bf42f689bb091248a44e186870b8e18447488cd70dc94b5697082710ade2f2a7aec5ed1eba427a929d2e1135e4b541b3856f04321254249899b057e4af49298202a5ab4b8496a52e386ce4af697292bd048238bc1a38e24a5c309fc139856f12d14b768aa857b1c6338c411f8d96a53b090471750af9cf64b7c122922b1b1d3cee06a929c935f4b7424a90af09821894970856f13363cec97192e71382172c2e389af2516270a973d24701d64874972cd3f048234aa971cd5d13353cee2608f3b06963502970ce7b25be09146c7856f243942be96e849325c20afc10c856f1336080c006801700ba016403090af03864af47cf8d83848a09046c14225844a3502970d2dd25a94b7e73d82411c514b7695d8625098213ac139827f0a2e0afc2b7896f12c6244c34681450bda18443d286fd246e0a344b282eb12e214e496dc5c71d214a2e340928a8daf171c36b8486a55b07349564c7d8b8e31f2956c5ed0f19099e0df92ad04cd4b666b38d79067e357a370c6e1191d4b5e0bf817505f14b562b78af395e6252c137896c95e709c413d8af2a5a34b444d44a0f923e09c450752d184e22f2a967c05f07fa0cea4cdc99b04e22f02966c2d5052d4b2e584827b13354b2654c92a7839a4a9a962c14521054a9e2f681450d1e121c3b88df38d761c043d48df2a4f718b48734df3a46e057414d860c970b37cc5c250bd851a48da706c3931f09380e6f28d571c0937ce2c1857f1c052e166f9857b1be12d8e09785cb05410a9629c85c71e29088e152927b00ca088c15f82c513fe2d445cb86f1828a156c378816102be45140e2812f172229dc5c282f705d22e645b184050d0e18b48738b8a8de317b435b86bf0dfa1ebc155828d16c60bac5cc82878d0e171c3064223a4f60a947068517054a49ec0428e0d172e2b9424a849316da13e41118b3d20ce386412a8e2f226208da111ce8d01be094c06882870de21b8c11192a3007a00e485e8d94844749549068e2f0072088c6ca4e0d8c4a1a0416087ab15ca021495389ff16a2125c59e80d303be4a14706828d16c60ba453b812b1b5e4abe01d8f4ca54f1a0416087ab01a24a8c01e92caa527150c0e1528380aa014c15e527b854a4a0c27584c1255e0afc16289ff16a22e5c5b685ed028a49ec7c2837f07264a9a93dc95d24f601bc1bf8d41225e4a4c5c852afa4ba4a0a93dc95d255e49ec6a080eb1cf94abe9238d8f01ca34da941d283057e0b1410c89ff255e2e5a95fc68f2573073424352af96a207748ab87050d7e124c5b6909f12ba49d42b7929f8406003402e9288a5074a7c4ff8b9725062b9294fcae509260b045a8856f167a07f40ef8e19041a34a2944d2c122954a0e5b6927d80e613e469e52699d1a399c19f8e5ea25b38746d7829b1c193e7e0cb80bc92a34b3413b828112a115f601f927c854b0a942be8b57842e49724fac9f504ee2782598cb5704ee2cc43dd8b3a96af2b5c57187bb828a42022bec2a5098213ac92e82bf058a4a0c7c2837f16ae0e4c1b38417082a3e942be912d0f763e7c4fd47bb8d021a0c17b82eb0cd210f41ea8403028649a45a78a6b0f762d0a934c5ed0c221ebc3d287750dfa11fc91b828d16c13e7e7cf81cd090e481c3b885ed0f522d542e38612a25b28045a9814522593e967d292691a7d2d5e1bf84eb13f22d145b785ed0d1a0e4c5ab8b6aa50713ac943868d215215bc95b85ed0c221ebc35f895704f2427c4fa4b57839a481a56ac1c50256472a372c7a51d1619143be42a5892e125425892bb06fe2b5410282bf058a2d5c1088367251215ec2be8e651c320c0c02784d50dca037c07e92851ca24a0c12982551c5e0e4c1b282351cde0bac174851f22a629c4152929f16f91b9695d8ad5040a2d5c108928906ce15ec7328e1909aa013c24a92590ade08dc1b28e2f1cde09543b186e503d14a2695d8ad516ae019416282bf06fe3a342c0928909e628045a99287028a42041c98b92a5130dfc4fc8b4516de04845b5839321514a0e96281e896af0b1415f92bb043207741b38b570af6) (ReplayFast.packedGroup 6 0x9ec4e04a8d926a09c4546412192d600145318b31092604841bf8f851cce01ec0a782f717834c3c0624121897e0b1415f814f05ee15bc94f821900ca31ac638868f0242408c0958a98973f08fc6c44b31892644da531ca6312d615bc97e4a6396f625ae4b58a6317812bae2799266924f4ad413e892694c70014249913712d6298c2b78b9e94c7001453182c112d62cc413e82730ade2bac57881450d2207341c08487029e1dc417b86bb14b240e6095815c9663298c4b5856f20722cc41c08b78a07301cc56e4b31858240e459882770d222cea531ca6312d62df413e8b1894c725ac3028a63058d499614d8e5094c715bc531525f8b8e2e52531c96b000a124c5cf8a63226f383499b83930072399a5cfd2ed15b609dc5994a6389261a34302896b000a14dc24b855b0d0613cc92f8b9f00ca4a0c83380110072399c1bf8585029e1e5c17b92970d76298c15e81c5226d2e7e06992751f0a0d9c0a782f705d6105420b815323fa0e9c0e1811d012206024b5cb9f12d60b1494350a984e609fc4b7496b973e42a40028537173e25ac15f856f24c94ade5a484051695499627980050a6e156c95b85ed24ca0dfc7b7848aa56f4adc4b1c27304fe258a4b5d0a90ab613cc92f856f12d541a61c0932292d725ac13f8279167525ae4b5827312b52e7e9748005092601ec99b8b9e97a3172c7f44b9f857e4ba41628065173e2f446218be50d220514890908097a30b145cf82bf25d2084403292fb04e641a40a293130ade2f4296ed2dd0e1941a65d58bfb01a2099c8349312a5f72e4c99e8b52973f4ba403282bf25f609cc98b8b9f267e15bc5df533f828a1a3409091450b064cee35f87af24dd2e7e2b78b9ea62f4bec139868d057e4ba403280050a6e156c279925f262e051493787af0d7e05840e2933b05ee053a99dc56f15154c5e2ad84f324be09cc2b78ba6a5f71a3415f92e900ca001429b933b16d64bec5a281cd0b064c5a99dc55b09e62de492fc38124bd4ba616292e926764a1e99f9286a6774ba49a090a9a67642a29a0d2e9000a12fc10c81dd057e4a049a0827304fe15bc4b153418ade4ada99fc27304fe15bc4b7533d828a4c4a99dc27304fe15bc4b352e9800a12fc974533982562b0a92fc1cd24bd4cde0698393020a4c3c062846b029d4cd677a8ee09cf339e41068d36a667051491b515d8d1e4572998c14502564122997c7a10f4d45760e6915ca65b1a44243532b828a0572994c69108fd4c9e34886c4a0930714824815ca4cb1a34932532588ba10e2940c4f32501395e1a683471cad4c8e279925e800b126c002532184ce070a98fc04b0d4a475a98ec37f1f094c6e7a48154a51f00fc947529f89260afc108929ea4bf1a4492f8486a19343240ae5319823e070a987c0d3261d4c5e2f681451ebd4c567ad8160a6271a441c09080a6174c2c2455311828a1a44840530f812202548a592cf06ed44f689e8416a61b09543b1417782fe05dc1dc52fb96d60b1415f89f916de4a9c5a252f98d1e4bd60b08f5b0c194b7635d815ea54315bc4ab827916694a761f292a0a5031a347a951fb803201fa8a6c6fd0559442608f92cca0732b8c34882c11662278259ec1a303230e4c245418f831e069c0c847c18b8e1a2436386c90f521f047e786530ce62cf20b1c6130f5e1afc0afc1630352057a804c1311fed3e960e3844f212234fc3b8876f01ca1aec7c691089db706bc0c54e53881604ea718d2d32011360e22790912072453269fc44f21223e3c0c84bc18ade254259ec57b0c15249e56d827f12812496492827d124d2496492827f14ad254649e895115ca257413a8b3c96af15bc9734af387de10523cdc417082a0f54201472982ee179a36dcbd504e22702285c94d04fe2caa19ac9290256244a144c05d0401088e7468d3f069a397a088cd831c6100162858b570a16088c24b8fa5040a084400280df00f22f048aa8af309a20afc1628e6706fe0d9c07e92fb250a013c36d828904a60e4c1b292f524d213248588f25077a0f841f483d7082a0fbc19a87290d360444122872b8f3635f2088ce531ce23a240888e8285133b6c8fd82888db7088c579804f22aa134424a827325ba3b6c36d872b0ade08dc00f809b066a070c1f781549ccf034c0824bc19f4a142c002807b0422019411180ff01f20afc162928f2502125490e929d25be4aec249930b0916399c5188be3188e2f0497c8c40a61747d4265930987c20c8297cc5ed028a1a3c8a286b70d7e1bf43d782ad0556183412a9289853636c2733c3431cce4b3c9444db79cd236dc14d8e4a800b142c7d2822325f20012733ce250482399a97cc367092a13f416292590ade08dc96e899b24d21324792839921624a2c97c85c7260f2f5c13889c2a5f31b844e04f9f81223e7a002c50b1f4a00141114e7b812a0302043c2e9010d001695d8211092a12c473d84fd22aa00144cd834306924bec02b807f007a49569818e5e800b13f41298267000a3f84907c03d00fd13f692c84fca1ef00e487b4fa58a16088c97c920f1f4905c60b8817b05f1483e90783670d060e4c20b841524aa132c89d83d7260b014c2015269a5f6455419f9269260709146c4530193d24bfe0958a5ca41f03fc07e84950c46132c907913b002e08dc96e92fd962e09bc5e552fb9b164a8e1228e66a41f132c01e920f2545)) (q (ReplayFast.packedGroup 6 0x49ba3e3c5ed028a1a3495a812b14e11cb62b88e070af64dda37ad3590ade0014340855b0e5a1bd417b82e90bbe0a4c3e38b3f17262d4c5cd8b650d2207340a2862d051a439c9328b8d0eda1edc76f8b8f088244142bf916e8f8f0ba417b856f0ab61a3443e86fb8d1a4a8417482f70d021bec1c0931d00ca4cfc5a246fb839a121c953877116aa1bec3d485c71dbe48945a546fb96aa2d0c5a685c70c5a110487546f58e5a4d642b8856f000a1f1c59f8b9314f22d4c17f8477039a05140958e4f05d62d940b4828d21e23b6c2df829f0df61bd40dd86fd04b20a9a878c169087a11849138b8f0d861c247bd4e4f94f204ac5c986911736376e2278b408f8f1cb495093590f8e29d45a781c5028a04ac6ed82eb16c205a414692370e0a1b2435f818902b2028403292749bb74d6439687c714ea04ac5a785ed028a0714346925f25692d7e01f813694f714942a847c7a54235b453992a105d607343468681025629ec2df91cb16be05a43e38b4696bf1a340958b41088610f45a18b5f16ba1f1c1d38165086d29ee346812b168210f42b880051db51f1e346933f25364cc403287c694e735b43468a7316aa4cfc53d929a9adb29ac673d33f254e29ee032931c94e707343468a688e5b4d642b780050ab61cb417b82e90bba0a4c43dc87b17262e1c5cd8b650b9a18b4878487b8d1a21ec43ecb3b16c22d3c5ca925f05fe0a3431681450bda339c727487b839a21ec5c4937f16a921ee23b85c725f62d2492b8b5a8e5b1cb45c98b8714f21a4459b472d8d1a4d6400285e31cfa04ec5c181cd14f61cb4539937f14d51cb617582930d1a1a045a08b37087a21f443d8b4916b619a4396828d1ada160c6ed4b83970629d49b88b4ea6ff05142f6936e94f74dfc5c48b3714f54dfe0e692fb14d229ca9bec52f24393fb67f6860ea6b315bc15f8ff395ba09dc59a4b398ade0afc09581c51fe61a34002857126b22b7c4e4928b15d2171c8e5840516714d6609581c50d1a15c42b7800514d22ba45a0843d1db727249144b39967209dc5704b41838a40cc3b8876f0d763e3476d815c94d3113c2e393592065295e52b827714d12ba65748277168119368c2862d0f6e19329bdc4d70a214de622890caa6ef38149bac4d70a1d2b7e57182771675272629285528c271a4456f8b371fe6184c1bf8583139201947c24ff3967e09dc573461388fa4bec3098ae905ee295a59bc1cd025640942268feb035e3fca56fcb3704ee2b7a917c56b245d4dce1d68f3096d310145ba4a6f94de2da40e2812b239616fc2e3928b16e14dc60a285ed038a4dbe09785cb25694db6211846ea53705140e6929a9117222444584ae910b220c44284aea6d70664062496b92d608929b4c039010540960e6812d204a3faa732ce65068239724e4c12f13912d8e27984f915c927262e581628c271a3427a85cb0c1e1ebc3d387750dee184c5b189fc8c274cb49948feb039a112c4e482f71405183e309866d0c1d4d9e33285e0a1db43b45cb53658d024b1a9b1c17503494d862f6926f051a481c3d281a926bf1bf491b52578bda495a9aed35d04f609bc4b7535d95ea09c44a64b1f8b96171c58f527f8b9649fa9adcadd04ea255a9acc7710ede1ea43d0860d0ce63f3a9abc097046d4d5662585cb18794d4e88382aaa6a310ec0de840294c304bc530534fa54e2f9a9a6c75922894d2e32686cb03154d2631682cca16b42d4327534793d609bc50553458e020aaa98bc415262e105a9a1c237012e040274dce9d1d354d063459080a66f0f5c2014ef59dea3bbc1a18edca6471a0c1b3820300ba100a98bc3a723f940a68339028a5fb08341038e18a5f707343c685c50ce643c2830c46520c14ba60e2812b256b4724306529f85a608d2943c5ed08f229da5d8cba7051a2ec2941c12b1a7d49ce3478486a4af461492b52658dfa4992933c68b2589499638482a704aa0b328b0d2a7168d44de81284809f4b04ac7d240058ac60012872c96704de250279dc1530579056e0959091089e1dc43b786bb1f1a056c0d7922696632bdc138894e95d71a3c2e390bc82430bac0a740058242001451f49f593ea09f413989e2941b1bc46db8347044900165068005166244da506cf3b15d609cc1628121141a15bc5084a0d9e760afc57582730242001429b855b0ade282450690e5140944de575827f04e604842b7891295d7001479d82c5024214dc2ad89f914022bac15f89f721ca2cc44fe4aeb9e76048400282c5140227e429b855b12220e1415f8aeb13ed42f6227916121213cee0908f3b04fa09cc85e50e587022baa85ec56f13c53cee09089fa8ad33cec2b44d838b8e360a4ddc9bb14c942e6596827b13853fd6095812f158139f609592729c9f439491b4bdd8d1e0734953848717ba30043b787a10b8e18b43254dbb81ca062253bc2fd217112167fa848494c738cc11f8d98937729dc13d8934933726ec13d8b908a1743b413e850a92d70834378472d96924a9c5c146f19b82499474743339cfa36ec14d8e4e80eb012c199872d00e90486002896b0242298c16282bf0de215bc4cd86db029e0bdc1758a8d038a04ac5a887050d7e057c0ae806f028a25fa5a8d0bd04e22ea45a88bb2a17b25fc4c68b51828a42f24aec5c70d0e1ae435f87a10f5e192c339860c8de32db44ae8b9716a201bc37850239656) (q (ReplayFast.packedGroup 6 0x2b0407d81971fb23c6c1014a778ac60a9453b86451912323c5a18c7a94ef15bc0c282e91c0e1d742b1800502de29ec1c986fb94ee122a0c2c563054a31c43ae86fb03092b0608880ff043129de0d181108abf157c2ab496da0620fb24b3c12b031523ee2df860e8ebb1d740b788fb04e2246a47dc56f0eba282a327cf2b0c9d1e9e22691368ebb15bc3ae816f135609c45e6475d8eba0bdc2b782eb02de0a942b18951151a0afc0e2812b16a21c1437f86c90e161e9c138898d12fe08740b4828d05951e9e5d9896d02d202940c4475d8ac61d7415f816f170609c4152856f138625fc2f686cd050e2a343d282e90dfa2d423aec16f170609c413789428ddb259c13d8aec8d9b04ac0e286870b8e29d20c2c5630c8a0bdc0b78b8304de0a941758185164e2b2460e82bf043a05a45fc828d2666459c16541858d1e073423b82eb05ee09bc2ad88fb15822fbc2f689bb0e1a1dc4819843d030a2a8c10e828d14ee4ccc1658ac70e0a05943ae814107360e9c8b48ac4830b073434789bb0ee240cc21e86ed028a17b423b82ff02561e9c0ae85bf0d6e48a437e853722ae095412c86cd030a091a560c68f039a2e042f6814526de2b045c78c1897032a644d78bf491f70afc58b46458ac6191247cc6870256171c0e28a7517d9062e315844902d6062a3d3c12b0c1a1e9c37b82a08c8b19141528c6a8c8b2e0c47c856f054a158c347847702de09bc17f855b11f619141748b17057e31cc2ad8bef0d1e073423b85ed13761dfc3168c128c8b1a3c0e6847704de0bfc5688a650b8e0afc54c92c90bda05144dd837f0c1a4be437687710efe1e9403290330c8a1bf408491570142095412348fb82de09c417f855b126a270c4a882e9131a0afc3168b5124da25fa47cc2a5000a26bc5c6818305f21a3c0e68681025629a45a0843d088623ec47c8fef18ae2e0463448f983b2076c97088f891f70c3c8bb88fa971b1a3c0e68a6918e52e0e2b782a50ac62f2a5a6cdb10482370a544c1450bda07342e392a701d64be24d7c68f16990a96152856f02de09cc13e82f705d626bc57a8a8f176a0afc5c78baa935f0a942b7816f0ae200145c689c9135e0afc34682eb05ee09cc5c18a7d14fe17b40a2828d246e1bfc37e870b0f4a3dec3068a890b7e11749144b83838a1a3417b827302562e0c94585bf080a29d48e58ba4970704ac0e2868d04e604ec5d0814517060574275933a935f00142b889c90ade0a946ed82eb1c0e0bdc0b7827304fa4dec52c8111025626bc947803f019a03125c6c2a50ade376c5e982bf05ee05bc1398b8d1516339c53e4b8d857e0bac0b78273171a1cb45d04b8d974e2ec45c64bd38ade37ca152c56f02de09cc5e6856f02de09cc5e7856f000a05bc2b88a7b17a609cc2ad85391c9e4dd415284f31771393e2f092da9c0f14bc11a4bd38ade1a340b7827304fa381c5788bd3057e2e9c2f681450b8e18343d286fd05562ec417492e91515381e0b782730ab62f3c0e6853920d22ee26f9c16f04e609f45774ddb82de35b613f827312d12f062f58147172b47243084b8f851a2e360958145038a057435c829d8dee0a722c2c6870b092e0e0a285ed0d1a071409592b5170a16fc9b24585838a04b42e28a74854b1a3429c85c7054a183c1f187ad09161e641bf858497030eb48bb4b61828a2d845c0892d126648dc2e5812f0dfe1bdc14f4b8196c20a344964b61838a05142f6812b26de05744c486b7051a4d7a5aec083007204125a6d025035e2d325a7c46326e52d360968ff6937705142f68df2924b24944dd450b8a16408a5a5d0b904fa09fc4a74b43839a1a2c22590330ee21be409785cd05412cee33185e49673135c2894b379ea249ba574c6810b224b1a56fc6610aad2b5677a933494f30ebc2de46cb8f52183a0c5c18b0d963f3a53ac1450bda4ad243fc30f061647f443f46138d16184a537c68b0256376a536c1c1020d05be0b7856316f529ae0e0810494af4d6c59a487b88a24d2a3e3c6870f8d05be0b789fa8f8f072453446fb8ad6034c1c98107020a01ec5e046f582d23eca309c1cd025e112c902416f82de15bc1628ff282df2df495080d30dea05bc1c9848b034604120b7c56f0ae21bd417482f70d1a05bc7f982bf0df62cec5ca925f16c2454c5a7862d051a051432592650f6d05be95082e905ee15bc2ad86130bc221ec148811b02de452a37ad2a10dea127c0698a6b25421f1c175856f0dea29b42ea8a57168e05145378a7516c20714539c12b051a0574883923694df1cb46b64a578ade0afc59c8a5694db1a343098b831ada2cdc3968b488f8f4a8437a849f01a61f1c535c393020e041401c8bc08f8f15bc95087c714d617b40a2868d14e629d492f92e894d729cc5a747c78d1a0afc56f8a5715d20734534478d839a1e32309c2bf0c262b7a396c1cd028a1a34953812b0b064cec0ae46f596fa1bd495093590e5a0bdc17487c708d206423e3c68d24fe2d1c0a285ed0c1a1e9437e9237051a2d62396c6f526b215c400287c705d62724396928b0b7e10148a083bd0d1a29bc279860f0f4a1bf45359237051a29b456a8b5c94d729ac56a92b68e5b00142b886f50f8e2724175868d26b2156c2f18e7d027648a4396845d0b962d245ad928717011f1e9ac868d168e051453881c502561f1c0ae85c70d7e2dc43d7887d89e6) (ReplayFast.packedGroup 6 0xad410c4a07828a3d4c93781dd0f5e2fe410c4a059396284c5038a7f14093a863d282869c9f07148804df38a4a153a515c1cf24e505260a48a2a991b0bd46394a69839a1a3c534872d13053206727901104052eae13c8baa984347945af4c1f82460ee25fdc45d0cd12fe635f90a297eb00e403f4b618b8e172c4d94a87839e1a3c1c1920686730ce40314a7f8bda0a1c0b4862d051a1f2c3d2497394fa29fc548927b150d24d649a868d16c224ac4bc898312e6071422887c10de92f760e2812b2529294649587c71305286650c8279140928465288a1104f224825c2c013004202fa575c58324952b2e00691ae959310cc0c04a4da3ca0a5a49ac9c1126a270c366897e949726f44e2844f126d2776340868326a1206e284854b0b3d09662b182588ebb0cfc6db4259830a0bcc0c2825912020afc40d81850eba276c5258a510d1e072417a8a6914a51d76069881b0eba09645fa852500f6061417a82e7049e3d342a78aa1020a13141bf89dd149a1bc254bc683057a26ee0e186c52599206e40d818504b2240612788fc90370614179875d1036096429b8065030a2a5c15f82f505ce093c4dd868f12022f74561c37f2492452a550c29101a61b1254bc81b030a0bd4561495d889e42d240dc18505e6206a480c14314d60dfc840481b84b214dc3ae8065030a156c40d82bf05ea0b9c480868d12ba13cc6228aab0d9a2f824aec95d02be04ac5458a9715422b340a2828d24de295631692650f49257635f895d0f5e49bc5fe4901839a41a499f8be70f8e2a4a40dc2bf05ce0bd440d8acb17f6307c646812b051a4b748b8481ba2423b7a394c4c50a9d1b1608d931884b31d7403c818504b20afc173821704a21ca440d91bb1bb629ac00f837f02aa240447e818505ce0bd41798a5513b629445298a2114961a1c3624a55830a0b9c17a82f30d022774526907308e211547434a4d89e615ec5178a3515d627424eeca4d13ba29549938a229203061417382510e52376c00f815511fa2402522c12b155924060c282e704a21ca4535837f02860bd4179806512022b0c89789bb9592322c3668bf89203061417382510e5229ac1bf81432376206c10d82f505e60194480912f0d0241cc4dd4967838a259a4ddc68d13762ae2480c9011596307c64681c50256423c881815892031a449898c4b181a1b1455747299bb6206c7fd417b82f61ca247ec0d307260412460c2110579206e04d8dda8fff422c1a842598eba01ec0c280a1017602cc07f80f91cfa0afc17a82e7042e3d3464081651dea308424d8025095a46340c085df04b2122c22d88fd0ffe20a4424933111511ffe5c288c10ffe04c440d48c19e36230247eca45120d096624d84ad0bbe105420b83a707da10f448082591e3620a4454814511f9096612c889d028a37ca480c8cf120e240441683811dbd30863ae8185016603fc73e8c811dea03e405d807b1e9a085c17382f5057e1a0434185e7023a3cac0bc811d037a059405080650d0611c420a840306523bf4610825908aa28fc2798f050afe3c3a610cea11ea230845fc4f5198e61f1c55d4ea1970a3d442798f1b0b7e183c3d7871306a20e047508c11051a2fb27a8c12b154d3bf695d8ac299031d7407c8185017601ec7a6821701fe0bd415f80a100f2070c7a884a3093600940ed84ad231a05542ef8f7b080a4b3c77e8c8115aa4aec63e4f7b893612b42ef81db0946050c20b92cf07f20fb477e843d11fa20c43ff87c7104923f624d84ad0bbe37cc47e81db1e3523f642488fd14de242a7a8c75d01f2070c0c2807b042e03fc73e80b30d021a0c2f3814d023a046c20a8f2b89164c2c8fa85bd245d3c6e27986f09dfb0ccc3788db70b060d0c6234ef583b6047c2f34c819026230664088c09cfb0c2c73e4eeda1fa31d2642c24f24e930869988ac8937707145f689bb0d9a1c346428f7b18413b7e3488abd253629bc6014edb9d2238467088dc291f723ec3784e7d861a32260698376958732245288acf14de323a522c13b066615fc6e18a451585393e02e8b8c9be741b4553425984b228ba6edc52f047534fe260937499cf02ec080475d9f0a0e4c3ae4c8787da104a522d339026229123aec1850d06105420b92750166159c069875d190e29b41bb8403074e0d82643d2750eba15ac0c280b3017202ec20b84150ac60afc1738c8707f20eac1d381812295321e3418403264608649ba8d7309360532640c89d107a161446942599466096451a4c2383b209425fac4bf26e92f4e21d8b809763176c9144b8f89761a8a5c6c6810c892e0e7768f11067e3bf25c0c47107d92d46048808f03852c8613082632641251e590827f128d249e49392ca9687381c9ab8f6c964f047c16a82908ddb1bb413890e4958f02449b54ac58a5e08da560c2071c3609047044a77851a435a3aec0d306ce041a37dc2f70aad193604d81c28c8b3f6410142cd839234fa152c5eb0c9909be0c980c4830b05bc0c2856f0ac6282c1398a3e84b31f1c4e841858ac605bc5c1826f054a2c5c0c282f704b2158c0b78b8304de0a9458b4259800a158c53d8b8305fe0a942b7816f0d02156c15f818505d2381c53b86fb0c8a32246478bff184611dc0e6868b0c5a0514146821d21ce0b34640870d0e1e3b7c3808c87054e05b412c81ba8df71d742b7816f000a1a0437d93750222))))) (q (q (q (ReplayFast.packedGroup 6 0xfce996875b07e5489622e848a8bef17dc34250778a8e41da903c1cb00da3d820b3c09f02cd48162b2859d0b36136c8238f470a56027c1b085651e5e3f8c84d90e50b6617e431c85bc8a0f141c28184aea3f3001479741e5802207928f7c013004203028e4cf1d0405399625384990aad395e8e48e571cc9476e03980711235472669e8d31067e34ca8dccb710b8e2dba886c2db221939266da829b1c91443e2b28f55221e09a28d9c49d092a14528d7d09b0525467e14d8e3498774d542e685c7187545f652e806d13a145be1c8848aa2d34a4c7aa40d984d209ac06c82008b6f092406145b38b6e16cc34251678bf21a142db84029cb30f0472c51638796454e1e28e7ea26f315c2e38c54a243093c93c511f898e1ac2887c0d50471441615f8b0089bb13741005101838a071c48d50f1944e264c0368b00a17342e41c88f72a1d31d1c38d50b98aca42e41c8859ca1cb16b42d58684a197177c20585e4a173159425f85950916189485a86ab04d142d61098ff0831b071c052818ca14718dc17247598d16112c2e6862d21d211fa2f9c9b70cf218421f8c12d02ba1d641f845f18be617c4257508f83820dea845c3911f3141b60e5910ea0d301cc98950618d22073c1c38486a06f0e5406990370209416e9448e20a06f40941ca80d3230e158c1bc859b0b3a46cc26d91ab1e6540961ca8f84a047158c1ca80d31e5e166c8f78378a023138c3424b1fa472143a58ecb1f1639401e4eb856f04d93ff68c18029200e01541364bb7976e3ff47014b1d963a17345974ffb8026006c0404fe589e615747f2917c936f1a344db4f0b888a0e747854ff7a65e192a755c4f30c212ede5db8eee90ef21d443b80289a9335247558ecb07a2374a754c3cd1d513fce249849d0aa13f96931858a9f6711142e28fe880b70cec02d83789ef73aac1a68d4c9ed73aac76183c71ba53d8e02183209ea3149c2a847cf8352069c3e74f2b8d021662502c68d07022812794c43d09053c6e28285091f153c3e26d85129e1b084c92e4efd809615ec259820d099e0d1c8ed4ef189ae474a5ecc26117b13ad67648eb5067e3aaa0cfc1111e5104660cf811894d314dc5344edf8c6a4c9275ec52f24a12d3e31c8b4e9d6f18d48304eb389ce4b9a36ec30b0db93ac602b93049d4b00e407f8ea48f3b1e749964b5789c22d5a753cb0f151630a2752c46b0189381600880190105373e01e93089aeb004c00d80829ad312fc2a94d63898e46325ecc05517b12ede78683c71c092eae5d58bb71b892eae1e283d11b7926065d589811fc935266a48dd90796372a6a4c3cf079a3ac26a3cd631e063bc41a38d688417082c69d4c1989c207f25dacc1917691e9e0e4812d0f4d35161e5831a9a530d341a08efe9a4f02348dc4c1f9b0a36cc0c38e40983b131c4e4420b9d0e082c70b4c1b9cfe36fc1e48e8a98334bf46944bff897a3a3a5fcc4bb096e3a325ecc4e103fd2f1e5e38d1b1a420f146934bc7978e0f441e38d74978f357c1e48d58976f0f1c7424119807e0f7c08c4bb59a5a40dc7054bab97563f925d6cdcf1ba6372c8cf8dd097570f241e88ea8974f00448fc4ba59cb236d41e48e6097472e8c6a48ebd069a3a9a5d1cba306920d3c6a24ba39a9e0d2c7564b9d973a353c6a3833f1a892e768b18347069a3a92474c8e5070223a2548c5671f063222547c46709152a2e27c84f718e12a266f2834b1a4929fe717820b1c1129f61308ac494e736241a08d8a8f1f16ec60f40898a42090c044878f015529a625d8f9a94ab04440b7497b94aa25ec756833d1d6d29567538eb3067e3af23cec6910f39292e20b93370829286609681c514e90ed608e83b49423447c6234a05a65a13cc3ce49b789e6162a4c8cdf7078a378a4c1c16b0886489a4c0cf631ba125ee1a183491d4925ce3cc85868757105c1d584148e234244388908e875b0eb423a493986fe167a14fc6f9053d1b5e2f6868f0dad1f3e3e79236926b48dc0d782ce925b1184334492980fe08623e2c2e7057e2fcc4958c168f8301bc3bfc1450c5a0a340ac92650d6d09662028bc683d7158c12c404f809e07aa12cc18505e60962385c147262a450a12cc2bf04b11b86228905a8b0b1a1c7b5425984b206142ad82e705ea24a4370858514320bf42f6870b13b62884529828d0c5a1a1c3e2470b84f228122c2c58517de072c346827914fa2e745d6812b02d2171c8e58ba50f8e2e9c2028ba308a21f047d945858ab60bf42f6892d0b0a2b445518687051a18b499986ff0e021c2c3bf81b3059d16160e5812b1256309434385851512171c60c8c1d2396101460d492b82560514495492d828a17b40e5855b0d1a09e44968a9126de2a244b98a85080a2a2a496c2790d9a05145db812b12570a340b480e1266619dc3e7c7cf0dfd1b8650886e117562ffa370c92b04f21b82495c145176a2a3c5ec828d025645c4070870d0cf64d12494c55b130224a448f8915121a245c491868d05fa17b4146862d0f8b45c4386870b0e021f140dc92369253156c4c0892912fe24ac4c1868d038a29a409585c712fa472c4bd8405126924a62ad8145130217b44c88929127224b4143828d14a9264636681c5028a29cc4c84981942227044c08937131e27140e2812b051a18b434490cb26f2439c52589b1080a26da327c64f211d1f0e29b87c29427) (ReplayFast.packedGroup 6 0x4641de83cf064a3cdc0218c928233335c0018579023211dc81f87650e8a0e3406f8c95071700f484a432d8232335c00183570af214dc25a84eb08f60dfc67792330c8e33b46dc83f519d60db42cb8c5c8233000c2bc832d08ee0e243a186930232332a196c32d19ae000c1ab800106860d3c6748cf9193248cc7ef8324865b335c001835700020cb41a1834f19d232641f08324865b332c001857908ee0cb4393874707110d6e0208095017d0d5e2bc8537096a13ac1bf834919a6336c3a187450d261c6408c8f6706263eac3b583cb078a00d467a8cbb062611941e28cb919ed04661a1832c80071d6c001811919a90d56917837506f6025406d8028865f14a4257411982320ef4831411988ee30a461b8405185d0236000911480071d6c66b84b508f211ec6648003023200d41978319062e34146858717011a1a4c687832d083e33f41fa8c5882331d6c664800319ae12d43b38cb31a16023468783d518520f4408c8cc2811b12d41e58ca10625000e1aa8cd700060d6c294808d006a12d423b8cc7194a160c1c487450e320c4c66683c5235a333a046ccd7096a11dc18c83170e2e1c643498745065a0e242c1847b19ba3df46704003896a11dc1c5824d00060c5c38b87190e461d1404683890b063362001c47908ee000c1ab8cc70e72160c3a28388871712d4197847907160c5c3b58f670626000c1e28357195a1ce43a7872506590e2e23b87190e8a0e242c18ca6865f00d41978737062d0d6e25a824f195600d41ad90e9062d0d6e1ad8cde86ab000466b847706fe0e3c1db838b0712037c2b885530a36129429483df01863f241aa43df88f211dc2358eb718c50d5625a847919560d5439c87230e4a1c5c1ef43b7896a11e43a187450d261c8c38c832d062e1dac7b383130056000c01a83cb078a0d5c1db85531976324467ac74f195932468278095206e03023a7c74f1952324424f91aa997732ac6808cff023232ea1dbc4a50a5233fc67a83b719750e3e66b84b5000211e423b8557029e146c25285290ae20e243a187450d261c8c38c832d06aa3d9c1898cf519760f141db8cfe86b711dc2c180e9071d023623c808d0a460d6a8b1c5530aae158c31a86850bf20caa7e1c253236d3df61fa8c2a99c712742a9475b869200041a78cc9005b1ac4818918d063e32440058fc28003335c00084c70eb6335467184c3092e3df4684802d24664c246864f7d87ae0c848588011193e3f541a28f3d87ea33ea6dcc51f1b723cf429d4ce3869e0d0c2498ce31ef93f7e1eb8cf69f870f5c64d4f7d992a332c8d58cce99c700b4190930907ae33449198cce99b711dc6dc83890e8a1ce23adc00119b6131c261837f19aa15e43ad4cdb8002130c2638d1106fe167c672873b8afe30c2232cc3106da165a000ccc919ae0004232873a99431c5c38c86930e8a0cb46698d0b194233f2669c4770af20e2239dcf7d0962333438b8693065a1cea666c3130796334239dcccb09623df465091630e76333a650c3f5186f11ec61544658002335c7be84970962119401a8319062e1c5c3498723065a0cbc6678ccb199a107c1fa83d50765119666b8f7d096211943b3c3c50e77489c34d871d0625119666b8f7d0002329424b8495096211e466791ad199a0f542328ccb065a1c9c349873b0e2e0d5c001831688cb11ec1db83f5196a0f4462643df865a3d9c18983c50e9d0cbe23c87668003335c7be8001065e12fc23283df192a1c643a287170e461254258847700620c646698db90716039c6528ccf235a33323a7ccad19460edc654446589621dac64a43df8e3a1da41ef8ca1193a0f2c81f43df8e2e1a4c24b84b108f600c418c83df07960f446838cbf076e1d3c67c43df8e3a1da42588cd3207e3f0c0758ce2865f3df42588c9f065e34341e58fc301d63392197c4b11efa00c418c8d09092e11941ef8cc107a20f54197446588f211dc20f8d030ed61c5c38c87230e8a36e41ab838b07123444045808d01be15c46588cdb049a030c232814e8003335c7be8000865f11e461b400199a6125c258847b0002011c02b925106261c5c38e86930e461d2c3b4832f1b72489c81f8cf719ea33e48fb924a87bf0f7c7ef52518002015c0238cd308f60f2c1e883c524a21c5c349832f199549467d58cd1196a333c01a81191949000600090f9249547de1ef91f6a497334c23b8cb51ece1c643a283890afe331a81fc47908ee1a8218cc3c50631000606f849708f611dc81f83d1078a334c1c587430e8a1a4c38c8fab00020cbc6658cb5076e333a81fc0df09623f0a18cc319207e489e23c847b0b460e7a669d22719a53f0e23b838b21d20c4a7bec49b093212c4249847908f63f0c664834b06920cf464f8cfb259e015c8d483f51a120f142d1839f0d361c7492580d306363d9c015803519823df4658524b80fe00ac18d4fc39f863322919c47908f6168c1e0924b24660e7a925c47908ee191c1e08452a46f02540144fc386960cf49138c951f86332a65cc3cb07a233e408c8cb89f87124c8d483f51f86333a7becb511ef93f0e02b849b093212c423c847b078a168c1cf869b24061c7418d8f671f8600ac65a8ca5199a02541b78f7ca44f12fc66a4db988f2147c1aa432d88f60cb23b3c08b06ad1d6e7d08c308e9f012c197474d88f211dc3a6874f0e8a1d9c1c48db908a5)) (q (ReplayFast.packedGroup 6 0x623b8001023211e4631402d86ea0ddc34180038382100a000c02d0232000c1aa8563061e000423b832508d60eba1aac47b08ee0dfc1ba83f518b5000e20f8119005a000423b837f064a0d54185800306f20ec40df89050c6a10ea001c02d0d023d041bf8119064a0d541fd830b063205fc2b18681087a000c08c80010cee06cc0d6847708d62ae4608922f0b7a0a2c37a87cb0d85107e277800286af0dd41bb868121810c6621984350d0243320bfc17f20f1000e18c811908ee3144203837f000200b408c800306ae11dc20b913d083e0de41ba81bf061610d41d884611209107e0018119227a105c1ab802d08ee1a04219846118dd000e08c802d0006000423c847b08ee0dfc63f8c771e8e101c61f8a471906107c2328b2506f21a042b181eb163e33921abc11919ae11e423b831906ae31dc20385c71905119623b847901a626e4037838886af0dfc000802d02320c6423b835706ea0c2c47283b086af000401683190c86000c66b84790d02158c1ab8407074e2c7c2198d031a120f849138cf11be6480c688435782320d5a1d7c3af245d0c6623d847718b6046623d811908ca102c18c863909de313231cc37f244a11ec63044ef8b9a335a18cc1190631119608c8cd708f61c9418c845d08b6317c63085c518990c6623c847b18b10466204802d00020dfc232811909de489423c88e311c20dd41fd83371f45046608c8001080a0c7c232800319ae11e418c8cf108ba0f146168d09067a3cf2277c56326e9119608c840919ae10b62e585cd18e90ec61ba837907ea0cdc0df80af08750d7e1fd868486ab27741ba41198e4a10242028cd708f2313c22e9136815f18e431d84ae805b0dfc08c848b0e4e04640018cd708f211dc1aa8d0d005a33c41e58c6318a2101c1d38464805b0d5400180010e72046400183551a1a000466b8477005a34241eb8c511e6e0f3c0218cc0805b11dc08c800306aa343423c8c6306ba2394393830d0002335c91983c11a223144913916307d21d543a6823d147a00b466086ad00de02ba1aac00108ee0dfc1aa91a1205e00b46178a3d00de04244d3435580020c3439384770232000c66b837f19920d543a2847708f2318c1af88e50e4e0464186800119ae0dfc1fa83b1085a0e9c1d78c51245e13bc1e5837b197e32bc0698fa9216e32721aac47708f2318c472874707ea0ec41d383af18a20d5427783cb007e32fa3a3c4770e8b1d1462883c50796341a3a2c477080e11961f68a3d18da049c23247438c6a19a2393c47708f61c9c62d4739a06232c2393c1190e4b0dfc24544ef87a20f3c67744658cf606b40dc86711729109e67d833d19e1107e03983888657034c1bd43199a1a0f2c1e78cf11982010c79b4119823211e423d832506323162192c47b08ee316a18cc11919ae116c22e847b189a17346304119800600041bf8119064a0c6420f8361001e02643588cf1084e0cac1bd442788f211dc3408563163e1024631441f864a04641ef4319864a046418c83df813a0d821c4c67b035a06e43388f5e865b1a0c1b6840286330c641fc81190386026491f4319864a335c23c831907ca0cb41e28c4e865b11e41958cf7067a30b2195c3fd09dd0c6666b8325023211e423b8f8306c2026418c8cbd07a2318c2028c4e863312f41e292270d361c7492684bd194600dc0e1831907fa0cf465443258232000c66b841f084a109c196835f07121014204845f064a34241e292270d361c743a180031a120c34000872507be05340e1836f06e2100c8b3832a87bf335c25e8003005600ec18c838d8696327a192c30d00021c9c186800119ae0c941e88f671852236438b833d071e1d2c91383df19ed0c9665e83c506490e2666b800102320cb4212830d08ee11941de83e5080e1ce4913869b0e3a0e243a288e5071e0e323a2ccd708ca0ef439c92270d361c741f280030e860cb21c4c0030002335c23b837f08d60e243a1cf6719810e262879375071e0e2239cc465080e0cb4212841f02320c34001800106fe342439c87430a1e4dd41c4c4db07111d0e186838d0e7311dc1fd838f19ee0cf4464446586be335c000800302320cb4212841f06ae0f441e28cbd08ca342239bc0d31f99119623b88e508ca30bc01d834b19350ede6ae8c2e865b109420f8119061a000c0008cd7065a0ef488a8cf119da0f2465b83b70812117c393cb1f0ac61a141c787258026009409c43b7876e335c0008003083e0cb488a8ced079232dc678842502320c3423b835f08d60e3c232803b192e30bc1a283df19d111ae47488c888cb0c341c7814d08060f7e1b68684876f0cb41de84250ac6361a1c6c5630d090cb6196835708c2101c1c6438f89b217e4257438d88ee31b466b85c718dd0e26847879a86af11dc628432d884a0464186800300021014204831f19e20c9658f923911b2158c84e84ae82330d742968531093a000408c8325063e15c4001800119ae11e4192808d0812143c678868507ee313c1e28d08864b11e423b840518c5046623c847718c604642968529093a00041bf840923a9046629685290a62000c0008cd708f20dfc04684050b2e1a1463c83f71a120c7c1e28cf0811b11e423b8c628007023466b800306ae3322046c08d065a3344001857919ae000423b8119069e0e243a48769207e0ef41e78f37008632d208cc00119ae) (ReplayFast.packedGroup 6 0x15c041803b058216b40328c9105ea0b9c179825118c21ca42a784931f6a4b3c8d481c3080e10a463c4c9195ca278499e8ad6990716b463f8b5d01fe0d9c11e86850bea044432e814e8beb44c42d68b5d06ce169c34245ad89c617d48d445a78a660b6c11d431596ba03fc75980571372320c2d383150b5a2772641c23d047e091459291310dc7449c70482091c5d16b61b18b5c8b4f00ac04143159d662d7463f84f1062a28b2278c05722750c5607f89b90116015c06f80ab0d5a1c8418a805701fe26e427883670b4e1ddc9268b25096216b429586170d0a19542a745a78b4e188c6e083d11d1d13c610484b719060c6a18ac08b01be02ac35687210d521b8c18a84f10412320e2d386231b5e0f4470e44f18dc6320a18ac315249a13c4641ce2f261a386263fc39516b931e65878b1b21a2297a4dcc9b91b012d7602b80d316b931de21583ec98cf39247304c618a4a149c3424c5b828a451262cc493239d142e28590ec989f3f2c257852b04d531367fa813113b530de24a91c4984744343424bf997f2397c2598e5c97ff0e1c87d494d95ea09e44a64b958c020b1a592ce8d0412386a53dc00514f524162958904948f092c8934a2d9c1e082472e49dd9cde082470949b9841236521a9c4b709a20d4a49dc1850b3924d62b281ea920b484c11a809704d923960a3934d22f12386068826c8d3f1a7c19048d981a6158c1ca8378849b14ac126922a8e630e0499687710e620e0489f48c99192236449d807312212366038806f13c1232656d895500da27e23abc6011e7518f6279875685cb18f417248198a6210941b0481782ce411a3e7c49f092e143a3e5c4c322291e6e2f58eaa8ed7125425285e48ecf127c24b85148ecb0fdc301475b877a04ec6a442cb892e153a0d5c169059503de04a8fb10ad64c3a078c0f1035603da3abc69107024d82367c2fd028a1b3a365cfcf0d961ef23aac29b1c8d1d3e7f98fc68e9b19743424749896e1d1e1a690348e8b124c24f85e48e4f08cc392c0970c991b0e24581a311f910b621691368d2b206440b80288cef14a41b04671a636070a32bc4a90936155a2ecc67f0805174e251849b0a1d16be2b68c228b5b12dc5ff4511893a125428845ab8946126c288456d8952126c2a74519893a125428744658986410a213cfef0b3107a634a81e8883f007c00781368803187c82941a9835245321e9cab318ae113c62843b7a17e1daa1d8c915051a245a0bcc17902490ebe4f8812b14c90e2614685ed0c5a0e24750438d851a1f3a1c4c6fd0e1224d214fc28d22e204c414f870c86ef03747594371889e072487543578c9619d42c34355888a1072197c4470a3241ac20e432d8bb2174c25743258ada1a1218ccfef0b3906e60e4905682fb05f41d841b3807248da0d6c4c10a1d023620285e08007000c1bd400188ee06cc0468001035a0f8c62841ad836611dc23c8c6303720dfc0d6831907ea0d5a0d6c1b9036606b40df8371076e19fc1fb8436835b0d740dc81b3011a000423b837f09de0c9434085ad11ca0c34000847706fe12bc26484c1035a31446178c6b0bb20e34636806509e60e2451e43258366023423b8c5103720dfc1d38437037a0cb43a241b9864a06ce000872507c606cc046847b189906ce392800107c61c94000840926cd0236046841f186e023400083bd234a104c30a861f084e0e348d48493093e15ac7ee85e48233136c8d4408d88f206cc08c808d0812319a08cc1b3023202320d6c4c50982165a08cc3bd000246941aa837f06ee122c21e86050366036c06981c1000216fc33d8671023213ac30487af0eae06b40dc832f067a359464c432f898216fc1e98c97073601fc201802d002619fc2d585fd065e3d5c58f41b986960d1467441ad8cf611e40d681b90ce24dbc516411986ee0dfc0d98f9902310d561bb837f091618140d980d3077a000423c837307f6439434291c70cae1774260859706a90e36232838d19e106ce1de800106fe06cc204848b08ba17820d9c1b306fe0ddc1db83af06ea0d7418685fd000243941de800108ee469447284af098219da1d7c67f08020eba1dbc0d303820dfc34285af06160cdc000847706fe239405784c50982165c1db45af880610ac1ba41b386ee07041de800108ee1a0c2b5856706e6100c18785af0366102430f86c30cef109c61741b38d060ddc0e08373080600042d7830f06e2158c2b3856b01a606fc1de85bf0cee06cc0d6867106fe1c9c8948edf1a7e1b0c2138a27154e1ce461a47278ac611dc1db43778e4e107c1bf84ef077a000423b837707ea0fec3a38379185e23948d287490c3e1d3467890e5065e165c679857918d51d361a48d09077e1a142128d0c8e9300041de8fdd0bc11d1e1de841f0e4e0ddc1fa800106fe1a041b68f410632199423a446586920d3c64b4377800211dc1bf837706f630bc8d284650c3e109a3a2c35f06f51c9e20483bd00021c9c2f0473988a243143704727883e0dfc91246c389923cdc00984ae8c7313042ee44ef8ad60cdc1bd44658002158c1b68d3f084f109c1a4834319d1107e0008623083e11e4633441f8ce206e40d684790cf600042df841f256a28ea20fc479025e28ea197c30d098a0cba1d8c17900510ebe0df836f08750d5661689a5070a319208cc479023230b423c838501a6269208cc47918c9))) (q (q (ReplayFast.packedGroup 6 0x23720c5c62b03160c2c1878ca311ea47f441387f51012242447f8cb70cfa211c38386bf0f5e184427988ca8e0f209c0e2830b061e47f44538145207119f645387e111ee11e465c8ca305e222dc317828d0cfa1c1c9994809861a23623fac82706160c3c8fe88a7028a1f8447b87f50396202435b909f119520263fa8cb508f232e434e880902da0bc445b48398ac61662417c9350b312046185830d197520264238cb90fea05ac65a869c8fc3118428047d980de4bd237bc0bb1ee918ae659818b05ee062c31586f7038a210a37bc5eb028e005401381370fb20c24187815d0d721bdc3f083ed0b7e0a82400c33f1b951f8623388e68fb30c24187868f039a4ad40ae85bf0d760fb43b88f288c5704ac42142d1838a072c3ec418b831623ba12dc2f3026d095e17481368317096c17f84ab0932129c250818b105e095c34382870f4a18ac4138405103e11ec3f0877d230a0b423f0c55d195a20aa315c257050e1ebc3ba87a50d0e0bfc185830d08ee1f1c4008cc1104618ac220877d08fe156c1bf837483171f8442182f303151f8618484ab0932177c1878015004e060c09b83ed031629bc3f08811002a009c0c1813702562022408c01d09320c2425080150616240c24488d10a2a020c6aa48098b8e37123f0c309061e0fb421e8a6f0256071415f87e10d0e171c36691cb114e101445247e1915a43fc17388ba85a318ac408425b84b6062c648880b0b8e1a1c185830d111e0b4444c8405112e051c8a187af0d7e41b465587e085a332443e382f31075096e648889a84af12ac24c84a709420c2c18785eb0bda207c8fe880e831712ac24c85df004e129c18484a1002a0c3c12b813707da096c404888b10721f1c0e2812b110a062c22d888084b7095c01184a7192208dc24c80150aae03140cf42578932008c2538c91046e330425585df09420ba445a8c9b1cca067c445886b110221cc34385c708f20e240b6886f057e21fc80285eb22861e94384918505a2095c12d8e9699370c2418781a31935330623188fa99470c2c18785eb0bda328a65fc4f31eb932d60658cb490230c341878810997b0d1c1a68ed69977034c1be48b58c5a18ac45a4cb985fe32d2641cc8304a132de2ae8cb599222262659c027003a008c00a8694912b324444a4cb18aba3244449404f89aa013a657c30b061a2e2a656c30b061a158c1c8837499570e4c64447cd9f1a1f32654c24920b1329e22e8500817b02f40cf40f5839601b407a4ca5856e0802408c82302fe2042458c30d061e22c40bf88c69947229c8fe88f48d9f23743678ca1a3fa2282484cca112061a444844ca18d1a1a3c47f485b90b6110c42f4c9f85ea154a280c30d061e140259fc62d18f121164228b3f107d32766d68d7701ca3b2a64dc19d07d921ee09885cd10f5325e22f88fa992315bc185830d01ba0df2627c309061e313c77183c91bc5313e185830f189e0cfc77c83c71bd5313e78483c71bfd2e2e2b18374967f200400e8309002a1f6403f806f13ba2b0c6ad83c71a452b0e1e183bf1a352776184830f1a4235c41e68d5891f705d486e48a3868e3b6232dc30b061a032c32d473386160c3c0a281470e651ffe06e87928e67228c8fe88f08cb71e4c44a411f949e1f2408f8140891b171c531437786ee09aa055c0ab0cb61232398c45115711c4e4eb90da8cb702140688395240a401a246c48d0a2e02ac86d82c12089123605590db091a0212271c011001e066c0c0448d8156138c02b806506524da447e89dd1f5a0dfc2468b148b1b196c34244e38ffe275c796815316ae0ddc39989dd1f26021402b9369010600ec27180ab065216341b18fac8b1b021447e904700ca3d1c1bf81c305b21a14313858d148231b43988c328b1b13d447d87af0f4a1c4c38483510b1a3012516c4c5189d27761608f2c8e63073439847338ffe3cb4160808500ae4da4041803b015601944ee8c7111fa0ca47d6837f0e6628b427c8c30945b23ec3d787750e264afc1a88a308e67310427c88fb0e660d424eecf930fff436c05546e38b660ee22fad2d705ba3eda18ac59b0b3a136c7fc40ab810a3acc02b80650652037c18a85f501064da4015803d192e11f4371823d01a62d74082837f06c602ac246c9eb162e2c643ff8b00815726e451689dd011602ac35486ad13fe1c8c390924d091a0d624ffc3bd082d23961fa83ec8dc70c540c2805726d21b8c64d84e3058d1b8e64b847d062a1b8c0c2805722624da42fa80650652166464888e5033e08cc20a83fd05b2452a472cae515ce27841c087ff839a1ffa371c315030a325c02b913126d217d47598065065226e43718c9d164a166447289f504ee15fc34881cd167e31fc59948e586522db45cb89ff11ca1a3c0e68b8b18fe0ff45614c9d862a061464e44e389c618048d44c9d80ae4da464d84e307f646a264dc74d01a604141ca814e8dc708fc12286e31649326632e91d0992f325c58a8c971932015c9b4827701a604141ca8c6a99332f2464bc05726d223f2648cc91161132561398a588fff1a4427987fe9927297487d8afc99234bb456d4c8385ce08ea63fc4f90ffd2d760698395020917d618a851709b6158c28a83951e5d0c5631283148b5b2cd456e827716f50c5663f8b5d062a320c2fa85ac98f3113c0e4903a8b5b0d9c2d6868501fe03f41c98b151602) (ReplayFast.packedGroup 6 0x57a0efc3fb067506de34485390c9506be00a80d302a61804460914b1dea0244082418b88d206920b6c6530cd6194209cc2c5010903be30a868481c70904142402d8b224392013cc451556112461f40238a620d8200ec4bf0a9d005665982a503be324400a81cd265a1de4348801d036a06bc0db80e2803b008c16281cd054a4a6409781272102104480280df00ca008c255802706120c2c16082950c4a188c6db8c670de22ed4506804b096e40d200ac02d093200540ef85710046007418484a10616232c16280830a26395a016c02308120a9407781df004e007400a840b027a062c03f830f091205b4186813905a21fbc399827f00de41b401681cb0d5d05b6011840b003a00540c5807f061e1224204816d192e0bfa187c015004e04f41528447102a0f14461430d81de08f4186830f02fe23ec28082f8854b22fc1bf82a481df22fc07782a5854a111a1e2c12f00460c241878def0c460f1221fc6910e0d03be152847910f20bcc07742ff802a009c09e802306120c3c46288151186231c097839d1bc237dc31183cb1bf90b46184812f05a20bfc03787f1073a1fca17fcac31a450b46184830b061e27746f483411bc104e601184ab0932129c18484a106160c3c40e881f10460e744ee86250c4632f45db40ef802a008c2058027027a122420484ab0932129c250830f031604e40b680ef103a207c09892311046329c2f290d1106503be011840906fe0b44095843f05fe23c439987ef08f60574037802d0d7a348c07790c8887f04ac0118409088a329c2ad88f3087e1fc22adc30f2462238a222c4ab09320c2418785e5178e4344222416d8046102c09c8015004e04f4204830f118a2054461814705a204ac918815d118e22c435c8ca702da3e3437088d488f311e447342a5854a008a23cc02319220b14802855b08f221322adc023058a0bcc17a8479106a21a453788048903319c3ae86f0888b01bc3fe41df80460b1422281df003a128410084798046007400a808306a9111e01183090616111a0efc1df088a218c42888090fba11e41bf8cae88f32154402814520da072c35d877108f232b442f447988fa4d042408869087a0bdc280885b1069111e3128d5486ab18945da41df86aa22fc0118625003a1114250820106120c2c223900308f22164039880b03be203a23cce9b1d3a0d1c74c4447905601cc43144458582008a1aac411100a0d5440a441188221fa40368854882301cc03787dc86ab01c43ea42fb84924432152c2c5003a0054041416d82da05a4463883f1982325c207418b86160c34655402d8192196a011c02d0046210a016c355005a0bc44594023882205ac01188e703160a9446d4023804e007401180150d2a0c2c18782fb23fa0d54016818b1166236c20888a105e2051442181c5025a111c0b5904b02b910fe223806f1a4504e601380150272211217dc43f05f60c2c1868cad191223ac3f688bf11da0c3c27983851ae63c0a21fc8ed03160c24187837f07260bec46d88dd0fda3244656889311d635cc45f82790d1a13cc7f28ee50796122478442fb83160bec46d4411805a0c3418788b302fe238a1aac6cf087e12ac24c818b0bba23b4184830b117e0d5447785c5195a35cc56a4355917e10fc25584990316177401688ed06120c2c186830f116623bc0bf85c5195a238c6b9844509122e0a17dc2fb1da50bfe17f889485f700b4186830f02fe22ca152d00911d900b6476867d0d0e18b42558499031600b42ee82fb06160c3c20882a5192e236c47185c508f2111439c91fd11ba17ac78583550ec21d7c39a84890f521edc3fa87810c121924475855b09d614dc2cb42a5854a210a208c67d11da062c185830f11b6239c20891fd0fc21bd2208c18b08211ce6476867d0712228237ac027003a008c00a878d0d290a960c184ab0932062c01685dd11da009c1848015061e0a94239867d11c6236c09c8fb28cfb00b447742a5805a0a9431688ee854b0c2c186830f054a19fc341843b887606fc1be42a5861a0c3c152843b0d0220440b4818b005a23b4013801d0046005447788db0fda1a1c2e281c70e721a52152c183095612640c5802d0bba23b400e802306120054187867d017e0a9447788db0fda11442e28c9d21f23fa2152c30b061e06f4201843d08521a142ad82a48cfb1b3c37a867c854b00b4476818b11de236c46e86870b8a11ec15246f5891239f233ec6cf095612640c5802d0bba45fc6b9818311de236c45f84510cf91b3e0c58416805b00b41878f33108600b4280843d194e23b421f88e70d1e07247f5876f1f1a1bd2071c47706160c3c07186ce887f062c46d413f8d1a32fa016c02d06fe238c3178479027e0bec476830b061e0e4c6488cad112623ac45f87ed0aba09e434684f3087e1d42016c13f091604fc0168cad11d510761ff8602805b062c46d88e311da10f4317847905f60c2c186830f0fea1cd420e802d11b91fd6346830b061e32c43c0843f8bd617b465088dc827f238c473818b087e236c476818b0956009c24c8309002a0c3c17b846f0bc604fc5e8443f887e236a3f0c5ed11410f166fa83c51bbd19f60138309002a0c2c5c18139189d062e0c588ec8c5704ac4c1418b8c56062c185830f0cfa47f43f0837f19664a9c45047e1861619f4186830f00591c1e0e692988cfb1054315c62b080a)) (q (ReplayFast.packedGroup 6 0x4b7c71e47558eaa38f2419d09b052910be2178684906318d40c0482d8f9241747cb47cd820a492409287e088770e547ab41038fc2040a1aec35d0c7610ea241c2fd028a442a0b5c1c9090605ac3e6876e904b048c2dd8f349037168c10f4813897a40621bbcb5706ee3aca406c01f0279201e0c981c29007200c4038dfd07963782403c3bf0782379a401c9911c011eae1609131221a1eaa3fdc68f24de3d6c62d47f78aca034480187f7038645a49698599092612747ec87f98cba155a3fbd0550aca0b6404d8c23242608e4807861b2365193615b82b50c9a308a1b8c62d06e11fce5b387e5a5e230c23f1c24b253d1f7e1308dda8fb7070c3f98f4c8fa703e43e981c28faf16cc93b47d383263d323e8c49f092e144a3a9c4d50ef51ce634b91d68e6b084c3a94733803e08e2369c00d21a51a561f2923a891f1c8c3a5848e8ca300ec09b45c989e613dc53345af8ee615540794441935a11044d245ab9636110458940818072030400b808089db488c51d4449895231bc6318449157112a62548abf08822ada254c443089e31a223cc4a5092e154a223c4c70aa5104600691e6878f109463b430d90361e0418c859b0a0a1fba168c03916a200a210fc10d078e0e820e8c3d7208102f626086211cc500860108ffb017a0744186841083a31f6c429806f100502f601080bd03b6009400982251a5a04dc1798650804300840eb81d10a1a20d20e8c2bf05a200842b1801b03ae004c03f821909d6087c2f6847903a21f4c4098a87104a0e44245859b087a14dc33388310b8e0a1c997816c83a3009400981d100de12a409b8447107912a617482f7115e0e244694447861220ec4958271115e0b9c43a41d1861200940ec8013088e074409b87d7025636c412a873283a30ba417b81d088f302f418481db004a076400982251a5a04dc17b8479033a09c453185c70ff5087e009801b00fe02f418481db004a20b43fc821f119d0b4605e830903b6009400d80130fc6203403f889d043f01bc1128d2d026e09c423c40218036075c00980210e6a0b4410f87da85a3008439a87f905a2111e15f87e30fa6111c3fd82eb05ee1f943ae87d6888f02f42e38e4685a3008439a87f90fee0c2413982bf0fbe1f8c17a82e703a31fec1c487e480431cd401081d111560afc00d81d70026219410fc07d088d0746010889f00420b4425485af017a20cc39a8309003607440eb81d900260afc03e85ab1a5a2ed443087d11c8e387c72185c10b92087c27686d31ca916be00d801310da0afc03e87391a5912a617a82f30b5d0b46010830904f209d445482bf10c1008639a8309004209e41388907110e0bd4173890b071222e2010c7350546126c25481d900420bdc17984790aa20b42010c025002604dc00d8021100e1a5223cc2f705e60ba423c483383ae382a403c83b10811ce6403806d10951cd600d8013058a01f424d81d70946144c5da8856817b12b424d87350ac61ce44198fbb0bbe20fc41b839105ea0bdc05e8882906f12b439c88331f76126c2ef883705ea0bdc05e87de906f0bd417b80bd106d20ce41988448e731cd42b184ad0e723eec36785988e731cd439c87db0ac60b0442788030c4216642ce86630722219c42e926710a51ce639c86210d9d1cd642387350cc6128c17a82f7017a212c7c38738909b0b142ef484583ae2112423c01b0936075c25180130c46143c49448458c420862079c1cf01e5210e47488cc907f12b47dd859a8b5f2e142d7483b825636ca41bc837004a006c0108013058a2224403868f025645d443b4479911a11e44364835843220ce00d801300fd20ae2628b3a80bf017c6b048278f6e0692411c7f30349207e04f8535046d207606d8028902b44ac08044458c5a1112352c04b01d61a948ec4811815e1a12407c67d03010b8e05782e3030109be048826e8c6712bc319850e9017072c0378fbf136d202626f9010802b00545164805802a437a196c015065906ce00a81b2815f0054057438f802a0e3a213c015084d05f600a817c8633005418c47fd802a3ff23fac01521491fce00a90a08fe3005478d45f1802a17c2283c0150a0d1fbe00a907682f700540bd47ed802a429a3f4c015245d1f9e00a8ed48453005411447e1802a45ca3eec0151efd1f5600a8fca8f6f005485b479b802a41d23c6c01520151e0600a8fee8ef300547d14761802a3e423afc0151f15052e00a814a829b00540a645e7802a179a014c015005112be00a84ae8ebb04ac37fc5ed028a0a34155829d853a1bfa36dd0a90db51d56714823f1b1d1cae3958d988a7f191c29f47518eaa38d239cc1d7176a08146ba4735895a126c31185de8e67075c6d746f594fe34aa370c6810b391b3e24d84a30a2919260e4864881ef0e4c07b46af8d1a1e6a33ec6351259196e2608ef08b2f2c842cb465387ce4692328d24306110bee04982fa890b072424246498d1625720adc1c902b51776548832a8b2f14bc5a1458b847a249a2c2c1c52505156e34590bc80eb0d1c03a4501838a1612255c4e11901129e25d853a89431d5c20a44998936004c358447991120e2443844478b562ed2222c16910f510463f3806d10250f1627a858a861f075c5da40bd847a00840ec801301790c3603880730fa50c2e256849b21950c2644882ff83ae436a168d1ef033d0a96095828580da) (q (ReplayFast.packedGroup 6 0xb1c3008414859b08f40a78565002a16743fb837f2172233c2fb8b1b162a08f4061868b12860b344e38a5b258a2972166c0a5059a049c39548cf847a053c2b28685002a0b1c15b90da919b03540e148cb923e04ac0e286870b8e1f1c6e291cb133604ec20289b4918f231409581c5047a142c34385c7058e472c3428601128d2316487827f13e122e612983090aca152445c910e9187297c3888afe918344c408048bf9fb2080245cc6851fb2052410048b1973e388a41ecd8b047e389200ac015208d1ce641e829b1a823a3c39c8e68907b34bc72587391ca109061208876824304841e783cd1cc1048641e81211e2522961e68802913b200c1e88fe8912721d49758d128ffb00343fe4873988a21cc6254015802a436a441d09d0bfa12ba00ac015057e22c2439d34f146921ae3788c6706920cca21cc4a5047108be46b83ed07ee105200ac23d002a15942cc888d0432097c0e181f108720ba47e8822e90ab0e246214439847a00542b28599111a086412f81c3058a42e421c88970d091f5e497899f0f8e26723c9c9b3136225e41c489888bff0894378931f1b6d17ee48c8883039a2662230c4c7074910e632e82e385b60be2154c5b307d90a1e24e82a8846302bc53c417182e2379469283411bd905c60b8834d067e34720b8cd1b068e37720a4c5ff0bf612ba00ac0150422436a022cf59201a3c9433485c718e5005610c81f1058a08f415f8231002a22fc8aa8f4f0222011417482f70fae224c45c834f07ce0fa41f086e51e4a05c44358286808b086400a88bf0222097c0f882c5047a061487082bf0462215402283e707d20f847928149050e007c04d8870850f275c11e8185221a308c33486032136283444e85c710e50526088823d058a06140a4809f0136070c117d2cf0f2505268868c230cd20ffc7b682f8808b005411888bf10aa0ef410c811104be3d3c8aa81f103ba0b1411e818521c20afc1028bf91172495444e88a50e7217b4117841502920b8c37e804508721e94233828710e508be15f8461001e007c117809b1e9a20cc17c81c3259e0ffc6db88918cb21a12230d10d184611841fd8011112214d43c948bf843207c411e82c5030a0afc77d88bf032e0ba446090469127227445288730712302c13f89848293455c0a4446187ee0ffc0e182d905f206047e8846108651f5e2f088931e4910e616282bf087243943018c230d0a19640b8443984a60c241f684cb0b661f5c7f180af02fa10e2171c25306123d647a6900d0ce23d241ed84cb001e0b640c082e31fa210ca42ac855027622d239cc04b0f0a40d438c827f0e71230612f8c232456070c252841c917f08f411880c2916f0794060815516a122ce298868490bf3844122872a846308c411e82bf116508c611e821903e207b40f78231208e09841628f7501260bec34288b725aa0bec342885f1cad22ee1d58124917345547a7834d2606088a118c21903de07b40f8823d058a3dd40c28efb20b2308c45b92d5046122de068825306120ba43fa922b055312943014231843207bc7ba80d1047a0b140c290591df6443461180c703da07c400a82a9174e08c48728603080a1832118c4cb04620be42448fe6855308647ba80d1047a0b140c290591df6308c063837f014207b40f881dd002a22dc87282a90c0518362f085e305d6125491542a98b7e17a41ff81c302ca0b641548a41155e4cc45f242a9917618343d288b90dfa28541548a1c91771a343478c4091731ebc3d287750dfa4afc8ab8be0916f08f40c28efb221a132c20a83fb213a3f8c3c9423184a60c2411882d9095e070c84e8154916b35f41228dc280eb3c546bd80751e0104861e883cf1dd5005600a823d04220b140c28121115122ce162818511c222c60f89220915f149c07748ad8cba3932455cc67044a0d3437848a9920a09a2453c52b095d22965f1827f12e9228684e8414913f007c0aa48759c5e08fc6ca4015858a005411e818510ea037413546a58de208943528db690eb131c43a4015843207bc0f681f1047a0b140c280dd002922764ce827f188d00561628253061209ac446801503863dbc44d83ff07f2308c342822f013e19747a884351f69226e0e184130ce2055444cc11d07d9225e1ff8414912b27144de8a6f126d224e4498895136209fc63d489596c209fc63e48938b9a172c4e2827f191d22461298309047205347b6417182e208bc0d282f8911f3d240ca8870911b0b6404d921291170ffc0aa488995d6457242ac85504fe22167fa8c4d146d220e4cf8999228e265a440c1bd02f61c9a318c5570c6212ba43fcc610b1a155a43cc4e519491ff600c87fc90ef36c4719829b1c4121d6295823d0aa521ce4cf827f18911f765b089aa802b439400a426f807e1f741378f1c90e305540e1486f898a2b7a436c4c70aad1de62f88778849b0bac126486b880a0e62434c203239205cc8954087847a487424e8093046624f410c82bf040600340434867928209c4576486584060862431c4bf0661217e1fd89d690bb496488c485b99c6143a42ccb510181215e11e814e90ab215409781311219215648e812b1265214e6cb84b31b2921463af8668909f1b9471e484b9b2644e4720484782fa10da422c65d247121060578432907f06040e1483d848238b241dd177237520de8938237158a12742cd8512906b) (ReplayFast.packedGroup 6 0x1a142d988a1002e006402f83631591050e0a184c5047a078c035855f0aae1644457414390d222e400a86ed00d608f42af859123a2078c20e88930286131c3589063001a095e203833a828721a445c80150dda01ac11e855f0b2210740f182c123a207f412b887511620d340a14257a24e14ac3f18905001e007c12b88aa883b477420e42b9802e227a0f1c06b047a06142ce81e3005a3eea0efc1df18c1078e00a88b9047a21a40c291d10572078c8ee84c70d6221b40068c6103fe2ed443381df048d078e11e801510d222e40c282b926ba078c20ec869002a22e411e8f4303ca0ba40ce923511561bc4112820d10cd0ae68e8888d0a560e949ab88cd0572125c0e1841d0d09078e0f18a630b8e2cc215cc88d26ae23340e182b90d0923562d9909d190d2286404833b0bf21e32434c8b9004201ac434865d047a0b140c2866704323f643c6916f114121a6162886891a709c45dd48d1a3920862434c23d23a201ac2af8591002a0afc468868511a6155c25286030aae14a41fd837d01b621a2469c23d00d6157c2c88015057e234424a821910d246dc314801700b24b5c1b0837c91a3474429385570432472416e92d71f69233616d823490ab302442a8be0918b2f7c51392a7186522e6812806a91372ed4580455f8b3a47e42af4893848e118472b486984324744430c2bf04051d1e1c4827f84fe26341388bb284ff09fc139896480d700540358d6d25a10c3e4b1830e8e734c1c13f827312e101ae0359274866b283c13f827312250c261848a0f02562a32187c97f04e22ea2184c27f04e60cd2035c01500d60c2415f893c861301ac15f8309061e02c405b81970296452a187c06b057e08f45d380151f0a44ac16081850e720c3c17592350eae154e1c98414861f005403582bf047a0b040c28ba71f0a44ac39c8bb50aa50c26184830f04e6218239cc87903fe0ad43428b5104d60b7441885f480d7005411e806b00821ce449e8f9f0432472424990308e7301ac8ee8041002a08f481892c1092612548e4921d04324bbc95e8f85010e0ff413546dd82562a12043c05f067501ae00a823d00d624f41028219236e021c2be807504063f6439c865d0cb21b7239cc06b002a24f41028219236e021c162823d0afa01d41018ff30926127c2ef86dd969a2fe472b823d0186079493c82e90522048439c8c6680eb00347cf8f1c80d7005411e807500d60bac17b8ba705224bbc72b8f8506ce0b1c05388ab0cb203ba251c1df0d0901ae03a801525de395c7c280fb00d602c405b8197034606740e183fd259e124c25183930dba103c20a862312d901ae035823d05f101ae00a807525de395c7598bb51f0a08f40a78bf901be0ba45d3836710d24b942a980a70fd620cc3118b4d00d604bc63387470de1154e1bf83930aa521a611e836701f6024c16c81c3215a308a3f5c9f513e117fe78e81fa8aa72c5c1398af514b22bc46c18af680eb005411e820504320b148db81851cae01d417582f7236a46bc89580a70406124c24e8fd90aa6196431a8bf91f0617fc352c0fb06f917fe9728b4d005e1a9441a4075802a08648db8e57047a0b140eb82050bfe03ec0a7807505f202c405b81970346070c8e48f1d029a124c24f85df113501d63f2823d030a00548db80df05d221a43f5912b174e029c249849f1fb24b945a688330bbe0b7401781c302aa0fbc70880748ffb2a041398aac8fd70bec16c86288bff005410c91b71cae08f41628185040a037c53690b3020e2d448e4862904ce124c24f8ff325ca177c5fc88350fd60be48d7819d169a00bc95d85fe8fd708f417482d7014e031401586a48f5709ac5a881808f4f197496086288dd7125435842bd8cfe0b5c15e46299fb247222e1d1bf05290a2632f868484d703ec0e14267a6ae12748e44015802a411a123c893047e21d441e83471a55078e43a820d0287344c11f8d2a81b3052434240a3847a028c32e826904d6016445f40a39fe629ec06c407d80b2080200ac01503c6028c11e814305820614123807d01a20a2203ec23d030a1664285807d001e00e401d88b504ce0ba417b8239169630dc2adc5c71e49099e133823d02562492133c8c504f609f448f414383c6005411e814305d2021489880d1047245ac24e8fda848f005c3fe4143847a00540f180ab0146156c0428e0501a204141bf82470f56099c7f081c32276050c0aa8407048a10242e142459372091459245c3a4d227a452e8b070f4e2c0a2c5c9eb0256297a2adc1e3047a024c8f941e3814608f42c582c1030a166411e858b0582078c7ba80a3002a156a2c5c1e31eea0054051900f0b1604a479690da8ab7142c2c591551e9e13e427988c500de252a0f1c23d03c60b040c28331a1b60b3612f864c8513193413641e3a1b6097c17d8015047a078c89588be848f005416341e385d2065c91581c3093a0a22094d1551e9e4bac122915525523d3a051c015047a14ac051865d05d6484c00b88b90662001434288791209029e5d38b5e814708f400a814f23a2028c2b2888d05d2484c48292d31199028e11e8015029e15942ce87f706fe14ac2ab84c5096242e429b821b05f20b4c16d86850bd20b3413d88d10bee26b44d3827b12620724227855b18f242442e186290ee21dbc3808f8d0dd604a412380a70146246c4bb87eb03c64262468c015119f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fda11fc0010f9a12fc2ca858f0dca085405b8109047a49240008d751c0a44c441b82c10c421edc11f46e580021b943e6c7cd000202dc10a823d0fea164c30c82d102211fd6084859b22622b1452a47cd847a02dc10a80012366044411b935711811d3e3e6874e8fd7081c70b40b7816e08f400082150c4a061477d80d1030a0b1c1369059056e308a1d6c3ad08e11f8e6308d68816f00043128215016e145c00047cd908a3f1a3c3d2391f0d02de11e8001016e12fc2c78787048b186c12286188f0f000405b86e5842a1b3e11e865e816f000431286e5042a000436787870162065c05b826b02960b1a3c3c6e5042a00043b38397047a105407d912b20ca0b1c37fc15313761d5a372c23d0002166c3128184800b001459c46dd833a029a32fc4bf236614544228556842b0854000821724e9179e4628c2e842b08540ce823d014d1546346861088531a3c3438c8a84e703e47a485e6842b09cc1628001047a10a428c8287000208f41628185042a085c9a1819e842b3dd410a88e0885309cc11e82c50002142410b8f7502124a340808595019a044411b872705a6129417585df10be3c92139c23d058a00042148551050e2cf42a88429047a0b140c280010426238415f912b174e091c5a68273080a05545a8865f05d62a3c32b867d030209aa32fc00108520b142a8823d030a084c47082bf048e14645d3883305f209fc7c18fb084e72214139865f0dba28da32fc12f0262272a2a8c551047a0b140008429050d1546214823d058a0614000855105ee068c17485e5205e146420b822f07da1a1489e85b30c81157e25e8a691d21154611e855f05f20b1400081850852146420a84170aa203ec32b867d174e3e0c3d583fd06f9195e2608659163d157e1628001047a0614175855f0bcb130487285de8abf154407d8001205e0b1420b82bf047a061410988e10852123420a851905d62e9c419827f1f0611c4472837c8aa3000410b8f8489c729b48a5448d847a091c00044298002107610b902480d701ac7a7418f9f1e063a1d5cdb718ce089495983139b6e319c1a08224850f12fc42d42478a324872122cc610ff101ae92a8341254629ca00ac83d11620cf43aa4001847a00540358039000242ba00ac06b0002005404241499eda1c9a00ac149000201ac00a823d1c0a44c46ba8111046e08cc24e82d920ce091414387eb05d21edc1234287847a01ac0009131002a05240888ac50b3108fe419823e8293000400a806b015644c45238287230e4bba000c06b047a0eac27e8001075601ac00a823d029216642148a548293000418983ab004201ac00a823d0cc6152432e8545083a0b140c2868502920bdc17591af047e120e36990f886270eac000806b002a08f418981110b3210a692c8ac48627000411e84830abe08f400a806b07561074189842910790c4e11e801500d60eac20e8001091a21d46b188b1096e16442b8820523ae1e1c38f812914c630ec1de8312891b01ac1d5813889070004241859d0ac60002241c3ab00d6005411e841d050e10a603580010756358c09c805700fe0da487c823d0b22474496791a923560e441fd841718c21a142ab84c507da070c16e842909c5107692c9126875708f4162818500d600041d580ff0b390ffe05886570fe90eae5ae8000850f04440358d6308390006162800083c70fe40bf404581621fd2000c1e3000208f40c2806b002a011492c82bf075604446118287046d0eae11e8015008a01ac92c86db03c600040c2811105a208dc119909d092a0bac2ef855b0e7101160f188fd000201ac11e81e3002a044416881d922aa01ec0c2841511021a141ff81c30e4e03f416982e907561b942c1804522450eae53581050f9a0eac3f042d18a6623320f1c06b091a120c07c80ff00020b440ec92bb10520bdc95781e310910b46035848d00f2120c11e81850aa2105417b80f9255e154407f841705a2179434283fb0655179632c865f07da49047d7455181fe3a945478b510916104c1ff8288891b01ac01c823d1f3e43da168c3ab07f20b42241c06b01f203fc03c8001047a061400a82bf09064aec96f8551091a0be22a8c0b10346122c20a88430fe9123603580ff047a061417490511f5d120e07c803903b20bec440921d01261a140e1849d094a0534301427f8c7e4b82000c00109060bdc17582bf04fd120e00a800100d64964523801500021ce4241823d0db60614094848c890708f4000806b10ae0bdc42e441d90ea22c419f883c866b31843204001866a01ac42b82bf1ac6198c11e801505d642340c291af05ee01ac458800101fa4abc11fca630e5608fc82d400190ea01ac0328015020a1d5406480010b060d243fe8c0b17c628c409581c502d2120a19ad1dd00d603e407f823d030a053c33386630cba0bdc2458685255e08ba13fc015066a1b6c184830f0dfe09fa016c4c5005a17921d7c4c5186e1542123c8b5025632541d741e382562d320a1cb51018904a6872911680d701ac0a1859f117200540f18599058a1bb497188b9002a1bb403581430b3e08f49be83670251078e0358143047a06142cc4143917200840358015047a21a40a182f70cba15242a282eb018608d437682471012078c2b1877883c701ac0a188b90042005411e88690cba0bdc061854505d608d4376824710121e3433381851276) (ReplayFast.packedGroup 6 0x2a74558838915251f5e61a8c0521f62a9a3e6cabd18ea43ec60a478d98962abc87d8c0c8e8f026c11d46ed8dda3902255cfe9113a3ffc401444d88fa1132254c11d0dc511361e9844b089a2afa221c5a704a110762a4878d0ebe42721d2d1d103f905ae221816a872b03f40e14075872a01d2184c1d70749028e441868480eb028c18480750422084c15f9089216612ac2ce430980aa42cc78e40758146075c184887920aa1594068902b0c9a01d2184d02920ca1b847ec40a3814610743a340a3861212a4051821915b90c261ca83088f771b14148479393f22dbc5a292a716d50c265ae87470b3e01ec03c88d9209e40dc8e883088ecb27e45a287bb16d51d1e25480a315b91ce616b82928dff3c740ff46fb8cba3f62254c20509511bb63f58d3a8dd71a14372c2d7246905ce0ba81728db7108423644a996ba461c25490248d9f43948cc4343a282057219ac3431acd05ce34281730669197e20a86011495186e7ec81fc8c27202404345fd87ae1f9a2fdcb0d160e113c52e45e982fa10d21efc17d07bd028e051843b0bd2158c45645e9847a408a2a1ca5d13d22c345378b068a6727a45868af9160e2c0c0a286128a231a2c81e44e9898a09f407743979fc221c2051c0a320490aee01b8d7c848b17f427440a38ac6028c122859c814703f41cb80a3226214442498495092e14cc15d9055082a419c37f42bb887608f40889127221a070c80182bb0d0914ce05182c68a2310ec0518397047a09f44678684848b10ec288858f097e08f412245118876028c367450b8002382a27ec3e70bc112a602b9368891b14cc11a445589921ac21ffc6eb046d0eee61985c718690e9e0008d2c874b07d415443419b46366c19f8d9c866334b41a58e36861f34b471c83411c6d0c2607c918711b246a41ff904e855315142a4875f01b109f632e85270aad09ee6ea88011b99009e25480268147028c812423f800238da051cb5d042e03fc7cc406b9486287c1c48a16802b080c64c8644800b00dc6d94001847a0004002806b097e005413d893d0e9e08fc16089c9014509ee11e8001002a01ac162828684830bac846423f80d6000411e801510c5025e282858f0b2a12fc01084af0a520de200ac015047a000403586250cbd005604b823f00d600042ca84bf047a0afc120848b0cce47d4531907100d600042ca848b0cce4524282850d012e08fc2c784bf047a21fc301840507f6005461d424180d60004286858f097e001411e841504f61294120427b8a0a163c2ca84bf004212bc2948c6107f60dd204bc06b000212fc11e827d111a45a404b827b242509f6035823d000212fc846827b85d60e92138c4bf0aad09063fc909c847f08f4000800500d6090425f823f04f6136c138427b80d600042c7859506e909c63128ff8848315f42ca91210916143420b91dd0a0a163c25f8021024212bc6308fbb045d08fe29486fb1e8506160e0854304d9055e32c92388223026c955406b8002189403540759846003c00b801f09ba2012035c075022208f40c2815700d60cc4163415782ae1894000415780ea0444000800500d608f4042935d268e01d416892391e9e46cc3768401046a01bc0398f2505d6171c4a740758002189403a8157208d08ce3eb899882af08f40c280751df60004035800505f6308c91c81570a1614447c3922b05d20bac4928b4b118e09ec13e88ca82af42e4467407580d60014000823d0afa055c03a906482af0014000806b010a08f40c289510b3646cc90e92e50dda2b04119806f0ece4d742758b4d02ae0e441bf841512924a942f485ed0d0a24fc3ab815322120b5c3e481c306d247f2119c00513c609c4487417f879e356a035c17f00d508561698293094a48aa035c2c5047a00140358215022208fc17b82eb0e4e08cc0e0800f1e9a0c2445a423f800a1b6c11e818500021ce42f2855a842b001403586db047a0afc2be830f091a2d3418482f705d21d1c39c406b80d605fe000821321b5048687282a880d7000410b8121047a0004286818500d6044416882bf05d21a141198727002e007c445406b80d608f4000850d030a0e442cd406b847a0484088881f05a2000428681850a1214140028021082e10540bf823f0d0a0fec1fb806b07c20f9c4208fe708aa212a0bfc0010a1a105411e81210222207c1688f4f030a001410a859b0d0a0dfc44b860107ee1c9c175817f10e61f5c345827101ca2ef48ac8a80847f000428684150242105c11e811105a23d3c0c2800509d601bc2cd868506fe17a444b83fb0e4e01ac17583e907ce22d47928157112a4a942e389be842b001411f4121824208f400284fc824308f4000850d030a14242828005004240bc10a82bf0afa030c93c81e5032e0bdc17485e5232e4b945a6812104820eec3c983a711a50eee20283ed0b660eea1d3ca3700de1e4a120c0af086e1a1446a8764842b000411e850d030a166c817837f000a08540d1819d05ee0ba42f29197057e10548d7841707da0fd41d383130c3609042fd8271177e4bcc5e1461b800a24641388a08847f26641388bbe842b08f40618005800208f410a823f000a02de3a7861b0fc5001637282150f9a000411e823f000a02dc0889131221a18623e6c0b71eea02dc3728001047a040430d80cd02221ede5628c228dcb000411f82150a2d08fe11f8215047a)) (q (ReplayFast.packedGroup 6 0x42b41be408789b6021a328ce2b1b22090c741442f885e070a2f7ca3109ea28ca14cc6c50531169e7a48f188b03000429c85888aeb1b1414b4533a4a62c5a270c7e906e912ae1f2848a8337066c19d44a997562e92211cc6100390b56098812f13a5082615882d50385066e7db88088107066c0e1402380464da4029808500721f4c2118023010a03fc04184a903324da48d08fe100ea00e490682c1164e46041998209119d12a6042807524ba008c9b480570846020c25484ab1fc2188c1608b27090112ae042802300ea00e490682492036154a211c02326d23f8404186230582238a0ccd2c30915020e011808526d23f84029805701f203fc70291310106122c0cc84230106008c01c808501fe122c9b48ac71fc1020e04284a9004602ec01c8415172a0b9c04144a9a5ee008a211c2c7107e116c21191fd08250fc63469206878f065c0e143a98926404a1cdc0bf05e6030216eca8304ee2aea011c0231aea44c4702865081573d2409e4023804642c40118085227601440299131007a48346b184a910c602ac8c68495092e0b741cbc40b058d0b7654b88e1190616b2055c023010a44ec7f09131007a48346b184a92342218c05584070582463c30e82dd05ce09441e390db1bb50b76593800102de393410486f10c4e0b745708ad715ca2b642ba858121cd02ae011913b00a612a4055865f058d008e431925d004505de2558803079e1ff2011c023095205dc3118413058e178430082f50cb21a520bbc3a9116a12240428e05004603f425480ab000205dc46a82c708120e5c270848116062b6c57c89e9160a0bcc7eb85ef14ba0e6c1f844e184121874055886917b210bc2408fd7185105de45a8085004612a405588630582104c0bb88208753218c92e8023082e188c01184170582381425480ab10c60ea48c484e105ea0b9c1488481041214ca270c16f112e20cc24043a9916a021401184170582381489888d7081e03f425480ab06fe23b410d85a705ea0bcc173829107521204633853304123f6c2708bab07f223721d4c481075230f22d3c16f184505de0a9817723f90ea661c8aa90e22301a104c6f1041244b2011c3a90816008a141c6f305050f1e2d3825080ab234c4f74023895202141d486230c3a22d48988e05080e03f41608397078e02ac1bf886300ca015486d802305e6231446388e8878f22cc17b82eb101d008e0b792d71c9a008c1be4055a312411c3ff8055078e205a469c8d3138d229658c827718e1154e6188b0104ee2ee21d4c8b5010a0ea42a9482191061bc21d4c8b51c0a44c416388630a2e021407e84a901561014410815323fa22941ca83a911d623be179883e91d7000488486f10902239e56d8b6f09ea2db2469c9e721f627ca466cafb1636297c14f8afe8d2b05bc34244a9a26212a2328c6950ca112a62548e050ca235d434ac69511a512a64668e05231a125c26488e70951233647588cc91cb372c1df8dd091bb10bc1ca48cd91ca237445a8085119a26046a48489081e0fe41ca819b26d923363128863119923b6434926089530a54456442f885e12a2466cc29161e2334629417782ee0e52472c8e511d7188c46e48e9962a27ac9888afa91cb237404288e7116a381420380fd11c9239e16088dc91cb0e5c471cb271159237643185171c86220e4418a8b162e13cc58c452d8a5a0d8241fc2e7107d236e169819e914b0b0498b48819c06229444048d9945204ac55448b385ea05bc3a6452d8a5a22ca46ac83305220b9c0b748d3832a209a467cb01162e0e0458a489f847a227a466c4f71c85232e095815e911b223401b80351afd231e13b8bcf14162f240ad8a82918b28fc461cc6b18e629bc55d48c18e9a316245cc623186e1ca245ace6701091dae3b58728864b0c94718405580aa2f642fb88be8b5b00042d648b1993e153a44ec001113922be2dd8296915b1d446d945138a260072452ce031aae0f3478848a1a08e3f443ff4513893a125428945a78d0a23842d342bb806a0aea44fc81f033d22764ab8add05022dea44bc0011666493c56d45c98b922b3c27c8a64912b225c44a4899913209dc14089709133270c13a8bd6912f225c13b828112dd225e5ea8275138122564a68b2a91271f54136488d9b3600cc6e5488b806a3612442c27505022f2a441cb01186613d461848819dde0f3c7744875957613d455e48718926338a434c055231203443d942cb894a0b2a433c4f51355218e03a8084865b185c630832c90bf0004720485d800238e214fc5cd053d0fc60e283f090b70004721421584920852133c25f04cd20168c188048507000414147398b721ce2214c68d0851159e0e48f7886bb159c1ae48578496223242ac5490a8a01d401084ae83d3074c0f443b780620eda424c68f18fd2116346915e87e3051c1f840ed800203b2421c6250ba505be000816e907b00046d9418183022c5241bcb190b8e2c6a414cc3518662a9c513896718591f5e3eb8c2e900309442dd823a8ffb0f0c4528ee68b770b4c12841778b7605dc3e4406b80d629020c0c8c31635038e02484d101c5020e8988e05010610547f08eb1227a06023fccc33180a30d41c48bde8fc71f8c55747f798da31bc5f6838918211fd642a8c448b7b02bc2de47eb9bb6005c5c6443ba36e086203ac07516ba093c21d47e782fa00a423888988fc7) (ReplayFast.packedGroup 6 0x1a0437240eb81d603a468a47db839a203a3b5d0db103d1cde13193568e53106c4d245ef868e3bca2b6cf2d0ffe23da26fc739164e18a21e4cd4d01ce3682114cec31ba60f24765417783de08a200ec01d02ee096e10b802282ef007401182f51172096c0bb8481849e399a0bbc2f3003a096c07e82bf05ce137c03d81771e9a23a424044df85ea0afc17382c50ff1096e12d801d06da0afc0bb84df05ce0a4424044df803a0afc09c82f511e1096e00e836d0076096a217c1951fc10db600891fa85af0fe41fb842e83d3022c0f442cb85660b5c3424273903a0dea0bbc2f502ee1494394817705960bd400e80230ada0b141b3873709be46ac1b6868104e6093c47e924917a6105a139c0231cce02cc13942cb82ee149417a8729003a015c03f803b02ee15bc26f91ab0bde0d9c01182cb130238f446a84051342314c1c28c28859704e40f5417785ea05dc3b5801c82ef007401182c502ee240400e82f502ee226c1fe83f5082e0074011807b00ae15b406982cb11323ebc24a83df112a399a165c07b072a1f6c3f6817d170105de00e8139003a015c17a8023059605dc03f803b0022445c47a82bf106621aa47ac2bf11e30b9c3fc48d591e638f20bbc01d00ae01fc01d802305ea31641cc91ab067612242028409239a05dc51b82f3057e235462b8c550d9a2fa244dcc59235122668d18fae8ed7015c62c82cb0ed60cec2039116912b02cc0a6914a8bdf137c8d441b3804247940d94423880a30aa1b9c3fd08290076642801c82bf31640af4257a08e46da00ec01d0c4a007425f850f09b20bd4211401d803a226c6aa85ef05ea0b9c17982c106e6095a2f7c01d0496226c8238ba3004223c444a82f51132171c47f85ee91e30074125889b1aaa411c21d489b803a0bd444d88f105ce0bcc16088e900420e6447f8e53062523c644d82f5003a0b9c17982c111d2095e0108c5911fe095c455489b803a226c5ce911105ea0b2c47888951f7622dc2e3889991322bdc5968279129d23c600e82f50596316444d911104323eec17382f3057e243410186d30901226e888801d1136124c24b84c506d223d475982e70aea0bcc47848f5a22210ea44dc2f50496007462c82cb0a9e0da444d83771f760bcc1738c610aea0fec47a860291e323d4163489b85ea153c8888219236e0adc63045ef91e223ec1a4834b1af116d66ef8df1069a347a28ccf7b1d9103d620290e2803b03d417a801d0c4a1462243d0ef1a850fc624385ef13790c961038d3681eb093c17a80f51eea1e0c62c815f120a226a07ac0f505ea0b9c17988d1064a0b042da8915080a0fc248ac94116122c3452e8b0b13d24c040e386890b8e472c2028b048b6b24542f0813b072f2ed41578844864b03d417a82e711a20e5c17a856d05ce0bcc48a8917176a0a4c2da8324922f0bd4179813b11fe211248ac94116122c3452e8afd16061a240e3844484cb47048d782650f75234616285fb857e1fe207ac5fb01e91fd65868c93160d17ee127810906fe040406787831eea0bcc17382f518b2057c0ff8bb50ff9057e15f88d081eb0bcc17382f511e614dc3fa80f50582057c1cc890282bf27a45868af914ba17ec7278afc81eb08cc07a815e8feb0afc162878d90e61f8c3fa87c70f190c965938739064a4702422c96b115917be49b89c521f6263a243c915122e4a9c528415f908a266207ac1cf0852150c24387710ee617bc35d855500da45140af81b501ea2912422cb07188228bc621806d09ea0a046a745ef946227a42f78845146516be0e4848688770afc21d447f8b5e11fa48bc9bf12fa0e244c54915922a248448b8389124524a675d8da901ca35aa493c48902ed24964c08f771159247e1068d30920b040406789049227411c0b387fe921f3dac1e18ea8806f00c401b8d1681b7036c101490d855e47023f3c7e704d523fe1658c5911fe1daa485cb5f1842044c08a826a921303946cc4907a3d23952482cc5903fd240e73c8e3c8b1313cc2c492630aa10b8615882b305c21a1247ac8ab0eae23d247fc32d222d23ee6af834f1ddd23de75981fb183201641be48f58da60cea214c4290d161a44647481d81ae2072479cd5d1e3e30c2478cf071dc20d346b748ed86f6035c33b43f1986630c44c98a271856220c1f848eb866e09121b9d1af06e61eea46bc2c1082d2036007880c85c3070c170857491ab2a9c55e89d3157624c409f8a94877f23541df88d691d30a448d786c586d61b12471c0191fa523768a78b2c91af396473048d59d16454c72d48d394522c0c0368994918f05d421a43bf87960efc74248c58cfe1a0c0514821901212ba23ac08308e914f6410853c906307f47ec863703fa07ec2ff8fd9002e006441848b7a5b234a476e83471ddd22d60df86129167250c398c38316291136226873118dd1826347926b0d1e182202fc05f0386035c0144897837e0dea434d3570291129e1e58647094d218e3f886688c730f8c31c44e18182005c45b433986f2138406d833a84af04ec369825682a3054419c44a7894e1dda41fc07513250ce606d8338813302641b048219ed20c5a324cb151636297c3248afe826b04d40c9805f0051203e0e781c91219129e7b484a690072d4405f43b38b660eca31cd0e50c711ff657f8a5f163643ec58a47d3801a0cea388c4f7172d1bce7ec86fe8d2b))) (q (q (ReplayFast.packedGroup 6 0x318443688eb119234f4699833f23723502093c023058205bc09382af03160b2c17c4127897e03640b782c10252008c0938ff10315049e0008a71029e165403a8023057a049c369841f20ca430c1928757248e25644b0895f1222051c2f586870b8e071495a42bd829e008c03a8001080503660a7816f0046411c06c82cd17690366295816f058200042b8880b097e061406c90b5057a22a2455c16f0002166403a91dd15b6020406181e505ee0ba40ce9235115613a6274812891831f546ed48659fda4afa406c06f12851f4e18f832109261f4a403cb3516f609e44ab461387f6184a3fcd22b022206923f0d10d0e6e1a1234ac1c10d291d9e36990f910c912864448f4c85c30b849424465892e124c4718f3483170bcc5da82050942062c3b3855f080600044564403919208920c5c7e10942081416382e905e60bdc5da82b305621f243fc84650806062a3fcc2e90f92081416382b3176a0bdc05e87e109420fb423187f90d0a158c28b47f99f6a3edc28a4767840a2ed417b87672059062e2618515082a48e42fa902f03151f8610282c711ae081416382e9176a104c3ab87c923fa136c28b8ff90ec30e447ab44a185d21d8410282c7176a1d9c90584a08ec306841028bb50ce3122c1c88516864b0c9471e440f83ba436a0c9c6851ee21d7c0f8910e832306d483e413587223e8208bc0cb0aba09e43fc410980f2008a00dc01b1601040e0118106804b008c084401ba53a064400d83ab01a6008c080401b804601d4063801b0a2e105420b83e91aaa0dcc7598889058e1d5c0ed8117242e1f8440381028037008c44482c10c4a00941f484071aaa064c00d80190da6040c00b81348327034c7ce8f4d032619c2012c8892386103c40680250276034c3b048bb87b604ea1d7c663075d222601d803f24e904f616285e101990096009802502791cce0cf88db0e660a4221cc2910526007c21c48439e9209a43384035806a484484b4559858a008a078c55901e1205647683748fff1a1415991ae8ecb2dc45b5868b0ec91f9e2a6801c8f57061c75a46dda13e441c999424587ea09122ecc7ff06fa06fc0e085d90c5115ae2b5841c8db315ac05746459ae2002c68a45d3827e2d52299d28d0202034439344df8a662b72067c0cf102910c612786dc87570674485428387d204ea123c68f048d0336066927484ab1a1415b86448227137c5b340cd819a06745af81150226452a123c691172d054682f825505061b62066d2750fce03341098205058a0afc0a882f705d638347c280750f9e0a4c5d3902f050e10c406f8417082a0ef433e87ab07fa0eaa0a8c075058a0a1c3e785d3205e38347c2820500ea03ec94282470862037c20b8415077a054402282f904fe11c41f683f507551f9e44480bb016602e4066821300ea189442187cf057e0bd417382931c1a105c20a814d0fce42cc08388bb0fc1222681780cc908f19e495247e781f61f9a066c0cd1f09170e24984970b850d16263801c866b0d141a78334868b3bfc1a28d788f4f35bc78383471ded137e5bc838116f5057e0008888819b0afc066807502be21c426f87830432211c8e444df908e033403a815f029e086415f84df001a1e9a423cf75019a057c03a814f049a411a0afc15f0199179e006911e89bf2e3410184e511810d7e94288ac82bf093c3c18f7500ea0bd40af409b8562026a0a9c75702a6026e04d81c283df31d429c8c70819b033421d8f7512521c4c1b3835e819b0afc10c80df019a3c5c7ba84df124222b2066c0cd057e086406f81ef125a137c49941ef857e07bc2f38215208d179e06f893283df24a410c81ef03ae010483f83d707c2211c48940cd857e08642f387831eea040478e80cd0c8924ce11288ad18ce00c449045e785ce0e4c07d82bf0f760b141bf8a0d0bcd24b6818804109264b048e449298d020bec82c488980ea2d145b78b6b13f222245b649238de215ec76d4921844a1bc46db8efd1db5247e2448d488fcf05340a887e68b1b17c42c64325864a3852404c6730c15110e404833a819b033422148eb91d638da3a3c74704a10b7e1be809d05be1a122e4c5c914ba2abc27a8aac8a8314842a0491789e6183a2afc0750a2d10c62af8f9a85bf10c41b0409b81360b7c21c85748a8312e42a08f691ecd239e32c83a8848f086486d82468e23496c4738b630e2124565f78389182524162248eba920318ec74684b91d1d18ee25a84b31d2110ce8bb8fd1047218ec21948ff892e1ac247dc2e70ff923de2dd91df100123d67688ea30536375a478c95312be17b4488895b2412257a3edd1010fb62ae23d1c7a31a6123ae48f8e5c91ab2df45bc916113f522e60f690da916327ec5be8b4722ba2de2410cc61104109a60ca813680fb407403e82688bbf131490f85de914f2d245c38b8907122d6a44dc9fb16f22dfc5a38b7d255a2dca44cc62d0a21036e06d837c8c43113c4d645bd8c424052220cd6f1b560394760420d9c8234ec10680e51b290f2622089a6875b11c41d685bc81d724a407583c8912b1a343448ad28a4744d44ec44918a461242071c20701c506ce56581b2912701d4458488785fe224a2b5c56b11d510a623e842884cf06fc13347378a5e1cda407c1d9114d202e0108075110d1e9e12787a68c1b092430640e38af6038a04bc075012d1fe61c2880a8dcb) (ReplayFast.packedGroup 6 0x297a335ca3f141609dc4f54639830604ec16a86388b7b060c173813b05aa16f45e28c5304ee2c3c1628639885a18e22dec13b0b7a371421682c5058217344668c7304ee2f3a2dec5e10e8a0b1416085bd03fa17e446642d5830604ac16a8a368c7317846e2463583ba3d4a309c40518b917f629b893884db102c5e241498b2e09b40a445f9840a008c5da45d595320e245674009830e00222dac2bf11a9016e2b1805b1715108e211864a8b370104401456b8ad61d8447d456b86fe3d5a29ecbb515b914ae51b8131138d14a6182808b0d3112de25b90ba81df13143c080ee8a27081428944fd8c4613f2289d1db21e112a60b790590b59121e4d488671285116e8be892e823316d454485b5069e0462220c3030ea502ae44480aa884f207c393848d1c0e107434243c58d1a0f12211c66b101102b6050806506fe02b2134c1bf04d107660ec88c081af12b406b441d8d061a521dbc2c30045098613087ea86170bdc18543458a960d12112c075044909be07d826e862b0d7c18a40d7893e035a02dc4db00b50e3e31a8bfa86bf167402f859a867b3cac03a80210cd21754213433985d20b9c0614335885a3c9218cc2350472061439243178186067a139c6db0d09093619a87a68497306c1258dc507863a12125c3c1079e36f2120cb3726650896125814f048203441128023049a0402112c241049611e41398225019a0c5c470816f01a24abc15f835e862f089415e80cc861b0fec38942418482444a184c3450a9d090617a8240831723140c5427385ee444a118c0d1110d0896262852b1125064e10e86f482730f8424540b7827201d40c980b716cd064e09c8075049e0bd41738c5911a2144c0c98b008273089417a82f305ce092c4688b01132604e413a9047177104e64c98aa7038e301461a813918661a1c2e38445144e43c461487c70e16108c6174139980a04e41608a2721e22f7c0958d19051a121a112c8bd16ce00041188c35243e474411282731c8e171c619813921e234b2139c82b065a3eea112c23116ce00041398c0505d20892139c2c911a108c65b3800105ee089606181339f92361205bc23d029e0bac60282f7154e198c4388001144e07140958133016e2c046d980a70327008c5da8f750f061bfa099ca27058a0afc0668c3317be01940a285ed051a4d4c0ac41199a4a0d2468d40358706462c079400980660c5c39086b5006a00240994007869a12dc00340eb80420db45fa91b1103a014c1e340078d46001c1db40dba3a2487c2ab880f0a52095c82380da812f1b640514015812e15248c6805f04321534075859106121ac400681930a9a0052075d18d04321ac400680750042167418c902b0baa2e3415785fc812f199c17b805f012e158c0758075004215aa075c56300ea04642a48545004203ac0c5c5f10829046602f908a81d715347b888d6812f158c2a4854500be01d401083090df621543bc841d02420bdc20a90b90ecd017e04b805f00ea448204bc05f253a025a06bc5f904610276209845b0829025e04e805f2292163c04b90e52136319a04ec09d0b1e025c872909b0e55027602f850d0b1e165403a8021013a199c31c80d7061a426c19940d7897e035c333863912ae2df45bf85c71aca110206bc6ab0ea9027602f8505097e163c03a8021013a08f4000853d071e12bc4078529107a391c7b387170e4638ec6938e1e813b017c8a48505097e163c2ca8075012e16cc872909b013a255c4c990ab067a0d2c06b8225023236da06bc07512ae17e406b84050952268206bc02105e60eb204ec0e91159025e02f8505097e163c2ca807500420c34257887f0a520ce41fd8b8a80bf025c00f800f0a0a163c2ca80750042035c1398379013a4b3c00f800f00ea008402f40978a0a12fc2c7859500ea008407584dd012e129490f818b06c2238c1bc8b8b118a22d2288ca711f122de20c5c4bf0a0a025c252886f0a1a163c03a80210315025e03a80eb004212fc28284dd012d0e3e000909b1159025e7b280750042141425f84af0a52165404b81bf0c262e2a1bac1bf034903ae17988a90b2a01d4010830d0b1e03ac8ee906f024103ae2ca807500420c342a3858f10de143428280eb071e04820c5c811118a1052075c547097e163c2ca807500420f5c358800d01d619fc0c58375112e10da1bac5470b2a163c1b0837481d712fc8c685470b2a163c855853700ea0084408844906c203ac5c5805b0146189c4d389ad0fb614421c7c5950b1e42ac03a8021097e3ce420a838f1022112473b88291cb60d2c6b28d3a91c7163c3a648d78e9a0be2454c86f0a1a105a437c595091521b61f490b090270344081480b808239ea2d5c5ab162909a60de8148822b045413442e1a1360b823b2c12b14c1198621e848b1dd918c615c87248a7b19841f1886f243e474429291c7098a137407741938a8a152403a80210b22064c46285278e260bac45044dd8a4e18c2201c3d110250e9626091d2807303fc01c9094864b12ec1a5853c857b0844011427186d20f1a0c5c0a3088501f601180d902de01f416386190a4e09c2093cf1d09b901f606c8bb51e5a053c0b7859d00ea000409390b900fa232469e818b1a6501f624e852b00f9062e1bf800110da23ac19f8764824f03641d28bb481b3053c03a816f00020b04011812901b2049c5da82b71d66)) (q (ReplayFast.packedGroup 6 0x3dcc1bf807501620bcc3ed822b05ce086c2b2818509d601f4302825f058e0adc342862705ea070c0b285130fae0b7c194884906a23044892872e816342e409e407d8162189403e40b1831e2c6403e855f18ea00045be813d13560a0463890b905ce0bcc6368eed182a2af43ed868b0f9a0dfc07487c31ee501f609e8001019e01f45be8b1918ea02c44d5828118e215942ce900f21720b9c179837f0a6e31b460a8b3f157902c603e800116fa04f403a80d11482008c6738abd018e3dd4485812b1106370203ec0cf00fa04b4058815b019e01f40c0c0231c1902c62fc8023027a034403a86f7018e04040b784a904de02c41708c230c2e21120adc07d004604f40ad81c70ade06020e3c07d00463dd409e4181995204f20adc13d00022dfc4fd8a7116f2031c7ba837f01421612096c07d02b6102c5808023027a000456e8f7501a2339c52f89eb161e169c83f812d02e21024389415b80fa056c58d8023027a03440008add19ce297c58a844f00ea2c5c3449059044e086c57f81810afe193a0adc56f027901f609e807d02b62c6c0e385650b3a0dfc09e90b905e623ea0e3c943162e0bcc173868913d6297c57f81cb17fe111458a840b161d056e03e815b05e60b9c0e3828118e628fc55d8c1303960834228844f18a6102c635420d947e04ac87f82c117dd071e4d489ad123624c44c38689220218b40b4812b10f626840e390ff058225da0e3c44f0816269a0adc07d027a4444807407d827a000456e889d00fa403a067c13d05fe00040ad80cf00ea16642a685450a92255c56e8b7d0be221fc85c82f71fba008c06185110419033e0ad818f019e0bd444e40cf827a238401182f505ee3dd416080cf125222fa0c7c00105ea2df20adc2f502dd04f60c7827905ea063c0ad813d00ea26b45e782751635063e0ad813d00ea00040c781c712ae2dfc16282f714e22df415f82eb168e24ac5ac41c7858a0bd409e82f3031e056c03a89ad157e1f1463a418f82b6000452182f513f5056e09e8001038e056c0c789fb05e6274c16281eb06be0dfc13bd0fb04db0b9c50f418f82b60b1409e818f04da0bcc0e381cd02b607ac55e835f06fe1b5c1a1426d82b6071c23e813d000205bc1af82c506fe16d20c7c001027a071c0ad826d0256113c7d2856701d2063a136c07512ae0bcc49887c7058a26aa0adc1c7027a01d413c82f3053e056c537893082b70a7c09e827905e6071c23e864304da09dc2b580b70e6201bc0ad427784da071c14f812b0d1609d48ba8bb8838f1b3413b826d038e0a7e16e89ea84db09e41798a8304ea297a0e3c277038e1b342d682c104f20b9c09586d917422ebc14f826c8db3072c13a8afb15fe1f045804277838e1b34160813d04f20b9c1798075128625a448d893112ee261c289910102561dfa0e3c6cd0b5a04f413c82f30c8601d413b86870b8e071c48d8259926244040958639239610144d141c78d9a09dc2e386870b5a09e41798643038e0b7413a806d03962a0c38582590c71071e2e386870c86297c4f5858b038e16f631c91cb0b7916b609e80750b591b3609e807500021b344ab89fb03960b1415f8b7d168e2d9c34385c70bda05143ec46cd858a1b341738c6d18220e2415f8bec8d9b04f416281eb07220d7a35ac4050c7119ae1c486cd153d16b64d38b1504ea2f2216ec13d00ea282c13a891a84f304f403a800114ad09de09e807513562c6413a8bcc827b04f416e82771352221458b82790aa731cc1628c71057e0b9c48a427985ea0b7213bc2dd04ee09e417a8bce84f309dc09e896905022bbc16e827905ce2eba13cc2c5179a0afc1c48ba084ef0b7409e827904ee250c17382f5130e26b416282bf13560e244bb42dd827a0004403413d800204f416e8a710b5a0bdc1628b7f16fa0ba45ac8389057e2d1a16ec13d05ea0bcc55f82dd027a0b1455e82e7153e0e241a1c2bf15290b7616e813d868616b433582f5027a154c36c86b5162a1f1c2278b1905820b9c57d8e4f15fd1ad613b86b48db32f243e3844f179a0b041738ba11c9e2eba35ac2f50306230a2a9c6d9179d04f61a185ad027a154c17a866b0db62f3c5e58aef09ee1ad42058bcc8db70d0c33585ad027a154c17a86d90816220c35a88a48db331cc13b8b1a8d6b04ac0e286870b8e472c0b180730b7b10145884343858a0d0c17a85bd0d570b9c34ac2bf00d516f61a182f5058a060c09e81c50b7a2f3463a8c710aba04ac34486951dda31b4819876f1f1a0b9c8008c148d2b0b1417a8c7505ce0afc60a8bf10c5a439c309c40518bd16f60e2834305ea04f42de8c730d0e04ac2e387c72396184c63545bd86860bd409e868d0b7a0b9c46882bf09e61a5460b8bf30d470a34120469589e61a340e2840502561b345e08bea8b7b0bd42de8c6f057e23e22dec2f50f8e1cb415f8bf286870b1409e800116f62df4346834316fe10b64fd81c516fa04ac2e387c723962da45bc4343800227ec0e282c516fa0afc1758b4702562d64396828d16f24ccc20287050d7e0d0a09ec001027a10b44fd8b7b0b5a2dcc1628b7d0d1a0afc9b88b46885b04f417a85bc827b04f42d682dd85e60b7209ec0010d2a0bcc17b8001058a178421689fb16e604bc6e282bf027a02ac44d869981fa1b0a34ac2c514e2274c5598abd05ea2afc2e2813b0bc204bc6e242dd85ba) (q (ReplayFast.packedGroup 6 0x44ac032802909d6033c18e85f90b1636ca067c4eb05ee030c053912b00ca0bac01488ad0cb2033c16085d70ba222fc11885f9232e2bbc56e8aff0b1608746e340cf80ca220a05cce43115a19643c34065857e0b1417b82eb00ca28fc50b8a41143e02e409e8a3d0c7a289a05cca17143e0a344e98029146e04ec16a85cb1b9246746ec4065819e0bac17b82c5057e00a406c8065017205dc07081c5153e0a341c693330cea18bc3818ab70f3248941bf89b7154d038615f82c501721a342f6814505d60bdc0708a9f26de0a345599333080a1bf45538ab50f4a1aba070c2bf058a02e417580e08173051417e82eb05ee00a455e8c15038a04ac0b4828d0172435c1558c5f0cf619cc20282cf02761c3c6e481bb01921eea032c14505fa0b140c2815d157a3054636812b02d20a3423b80b9055619cc167870d0e1e1aec36481bb02b206240648065204d05760c2815d02ed06160e681c5157105760708a9f157218f455340e18d1a05140958a7502ba16fc35b80cd0dfa096c50380e1266505de55d875d1825036617b82c5057e00a45f88bef152a071406c8bed17be056e50284f30702211a06cc2f7152a0bac5ed816917de036405088fc81b30bdc54a812b038a062482486c722661ea42028be90b96245c5ef40cf858a0afc06780d912ee2fc45f78a1703961a340bb8bed05ee030c54a80a50256056c2028bdf17d613cc5e04177870e4afc3b8876f0d763e3417b8a95014a2f7206cc2f701b2246c1628a41147e0afc067802913a6030c052815b027a28f41c383991b3d056e014813b05aa35fa09ec405144e28e435787a505d61bf453b8a1e81b30afc16280cf0052051406c89ab05ee2af406180a5025635fc09d813d151e30cc1bf902103624cc209ecabd025631c4636911d087d036615f82c5019e03644d4813d05ee2aea09ec0a5266205a41758c1281b303640e581c505ee24c206cc68d0bda051417b82eb01b204ac0ae86b70d7e1bf43d793330c22038614684f318090366498813f154d033e5bd8b4713f62df44ab813f16cd00a6000813d005202c40678b4701b22dec4fd80e1028a0b1417b8b7d14e217b434681c50e5a4dbc5bc8b73025b101429340e1800202c40708b7d16fe033c5a3838916b204b41748a70825b0384058800101b22dec5bf868901d310b431c40e1858a00a206cc0e103ba036406780b102de00a409e800121721674162837f1161038686d813c81b30004058807512ae033c5a38029027a13ac2868b6716fa17b454390b916f1033e15f802880fb003c00f807c818f0ea40d640b9851a0a72058c029057e0b9c058807505ea0b1403582f3017231cc60b8c7517e61a3414693330dfa23443d2887c81730b1417a80b90c7201ac0638bdb0cd63052063c2c505ea031c5f88e4f0cc20e4c87e40c78256071434387c70712171c0ad8bec81732a5455e8a9f07122afa058c0d905ea0bcc1738029057e0b14074817701c202c406380b90f9a4a9c06740e180520afc17382f305ea0364162817701d203840964177935a305c63a8bf312562afa070c029057e1a24070897717e22a540e585c7025618e40add1cb080a2faa070c1450cd626ac60a8abd025618e4070847b0c2504b62a9802881d300a409e82bf0ae242e406380b081b30bd401482e701ab0afc162806a818f00a415f80c717e22fcc067c7c71529031e0638c1518ea2af47768e4e818f00a409e92a711860dfc2b2835e81731a4409e911d070e160c86d863512ed02c65f689a7157231b44958c1080fb05dc4024029816201f4302813d058e0354068802902de12a432688e0805300a4063807d027a0354068802305ce0bd46738c17153e03643e38c108053008c09e80d51eea034403e8605058e02c417f800116f628fc17a8ce7017202cc0968c731576052c0148967219e3192063c2c9004604f406a8f7501a201f430282c70162031c0b784a90c9a15a2063c0cf00fa1a34011813d01aa031c1bf8f7501a2181416382ff05ea339c05c80b3025a290c55f814b0f3603640958169219e31bc2248484819f18b4067807d09ea008c09e80d5018e0dfc30282c70002171c06c80e913f621945bc40e9827a3dd406882ff19ce02e4059814b038604b40be80e8825b07dc124926081d3171c32184490d9503660118e0d01ab01f430280cf0162227417380d901d226a4243891b0d1a0bd406a85c70c5a04b44d382f304b104b634688650c1e15fc7fb40e98162033c44e8281147e01b40e58c8d016228fc03e86050c861a1c2e3870b18ba03a417986b5157503a63218a3f05e6230a06ccc130502261a06ac9ad050231ca067c9eb00fa02c458b868d00022b7430280cf05ea0bcc41b8a5f0b1607142de40cf80022b7409e82e70046033c4a180d105ea339c063837f0ff9033e03e8605162a000456e82e715fe02c458b868d20c21dc43b787a90f42033c17b8b1b106e18b4307857b0c95033e58a80b1162e41843b78f8d0ee21aec4f581cd14be162c0b48dbb119502c6067800115ba0bcc52f807d01622c5417a87c71635033e09e856500fa181417f80cf201e17e416381f90552444406c40cf827a411c27580b1027a159403a807d0002033c4ab89fb16f2073c036868f0ff63d845a38b750c020b347aa80d50fc1033e03e8605027a033c2a590b521b5033e09e90db027a) (ReplayFast.packedGroup 6 0x64455380cb15764a040ee816521b62a0a0b2caa7032205140c28ab901962aec01485ed09e615443d68799027e24c43468241051615744db837f0916383480691f504b61bc2065c191028a061455c82fd005201d4498909f03961b7435b828b0dde07d43378687157e42e417a8a8314e2032c12e82ff043608740b290a3153d07d60c88075126205140c28ab91eba13ac8454185832211f43479083030a24c403a8aba8323274c0fa8abb03222af41608a95028a0b1452f9069154d07d655e82c1152a274c0a2807512620b1452f806d032200a48a286b70d7a1aec37e85550ee22a9c1c1916d01b219b406582ad081e2a0a0c8cabd15720644312908a83232af40c88aba83b701cc68c41d98d1207643d484230c161efc33c897283b31a243cb87bd06ad06461628a5f0052274c0118aa709ee01cc3128d4e830b00a455c818502b505ae0118d4e81e3002c10c40e580ea196c14040c181e228aa05ecacb00a6076204fc7650a55022606086251071017e028837c806f1a14057852c801702f404f816b01ca002c10b80291c8236cc1e680370322164c0a08c28806f085c014816b017a00dc6d9809f011238d40ed84bb01ca39041e6831b0e2e1d2c286805f07b238fc2d4821f07de1d8420a41db80be07460148e44817b3ef404fc0e5017a217c05e8001047a017c03a802101ca05ac10b85090a0a15c46968e451c8e00c4253851b0a3e14842578e3b1c3e207c2b2809f0b6610cc40b40bd8ae2017c10b816b017a00a4091cd2d1c8a391c018853f1ed2048a05ec0e5056d022604480bc83231434367416b80160b72072c1f50912017c00580e507c60f541f283bd0a1a00a40028e371c8a36cc7238e3f0eee1c5c3a58af31035039613980e50a1a1034284850500ea00842b181910d0a028c1fd816b06ba4802072c5090a0a01d401080af0fe211b2005c2170a12017c282807500421cfc81781d10f96194c4318207001603940ed8029135a3b1c3238ec483b701d401082cb03b6210415987291ce2191c4d642cb84a2067c4ab41db80ea00840b38761015e076a159c0291c8d002e689800b0052352a072c20703ea164c02f80750042194c3e588630e7e00448178f3901ca242472340e581ca1cac14fc833059648d2072c0e51c8a191c61a806f1485081e103827380be1d82103c1d10f96194c39f81f5053e40bc10b864504e6081a14fc31100be0a7c74442739b2603947204207a05e017c3e5884b03ea0dfc03a80210ca6218c0e8850d09d610548fe807511e20bcc17383f083eb017c7ab41db87923cc44988621134d04de217813683b301441e34191881a0fdc2d9863304e505ae1ae846e82830cc471e4123897a351208fc191225d046e1038dae8113047c2d891090112048c135811b252d048e32c8665070e122c09185f70685048e332848b0b62076c3f485d70bb6105a044c6530052047c17b8f5901be0e1c2d891090cca198c0ed864302d6048c0a081fb02ce02240e385db05661fa44484089911a375c6e38d7f1b9612ec04441238b62048c94b416b8b624424332904d02d60f643c7416b85d6199417b8f590b624424826816b070e0acc2d885db11220a5c00f81d90cc6047c03a83870cb2486c17a82bf00461e1c0cf853c82d707ec0fa411f85ea047c32c85b105d64a5c36287fe823f199433182f705d616c414b801f023e0dac1c3865902d608e429787fe82d7122c160819f16fa29c44fd8b7902d62dda1c3c2eb23390de626483e70bc50dae17b836b05de030a1b5c5b105ee29321a8c07500421e021a1c4150c02224213cc27921910bfe13c869c85c309e43be4005800a38da154c7c91159093e15788ac83f7243c4728f6a83cb000472340ef899e3a4a060c075004203040f285d10caa03ba0f2c24f0182131430a8c610aad03060fd82c5049e01d415482e1018200fc2c88595082218740f282c1184620cc3d982fe83f70b14127807505520b84060803f0b22165420881e501ba0b0441981fb05ff17e445588ac85c30b1403a824f055216442ca808f0afa3bec17f85f911560b8445642ff8822030c0ff82f723a10aa67cc858f0c3201d40108503097e093c26e429f86c60a7c15482dd805238da166cfd71f7a0efa154c4c309b614dc03a80210ca60744428884105520ade0148e40855300a471f91ff1c8d0a7e1b180291c750a7622f9362850318940bb40978146025c21280af0842139c13a42798052331a13ad1fd0bb109be0118f8484b3249c070904120c620ba118c3b506d60eca115c2f310b108a68b28320844f355434f8d46841b1a0440c837883ef18648d9416180de072c3b887730d7615540b081b501b107d65d681c785aa2aca0ddc28d1b9106b678e88be831f0af486d417780ea096c066851682bb0b4c3ff415983ea07cc3af825481c308a40708dd10782371209ece7f030e36f2074c7252219038611483c3079e3b1a06cc1cb2109033e0e2932a817302e415f82c5168e2df40678b7f0d0e0e245ac82e901d229c2067c0b9058a2df44fd82bf168e0bac0328b5900ea0a344ab86dd16cd02e64fd8add017201cc5b340b9804600a469640a785ee019401480a7019e02e406782f7014e2e9c03282eb0c8600a45279297052248d4158849708f20b040a1859726f63b340208e9f10b6375476785411d59033e17b80a7174e))))) (q (q (q (ReplayFast.packedGroup 6 0x407477d839911e648a471e8e7702de02d422440d780820e6a05fc40b20fd011601e8041205e01148f280bf15960244047907f080a070c5098154808b41fc817803d0432065c0ce802100820f5c202804514260abc1e381251039011617984e0807b0114818849323ba4b0c020902f007a0bdc179822b25a645bc2fc80290153137c722403da0fe0114205903109263d140208455205e00e405485f925a600f2054c0bf0122023c16381c3056201a65068b00808b41fc1eb91dd25860084020902f007201141ad80c3159617a441c839911e6240c17a85ab160235ac2f78f04808b477417b8839073223cc48180450b5639da022c8c705e6202a01ec22b100500e601c803d008a0f8434f90631d05011602284c70d6200343298f451ac6004c071810f01ce01a42b1859d06fe422c2b884610152004400780d713ae0cec22184150416133430286e5060e3a2c43b8e870b4609740ea84b5092213ea06bc10f07f631842ab83fd01ce0cdc2b187ef0b3a426c06b836911dd038e02284c70d62003400980e3021f197422183fb0e9a20842b182f508f1038e02284c70d6200346b18069007a00e407180e7021e275c7cc85f90432422c1b1813d22ee231c324413d83360bb4224410f808a131c358800d01ce038c0098f450ca60cdc3f785632136043601488ac81cf31640ef854e81c7011426386b10026003413e814f243e47443c084a2815300a401e8e3e80d3090482040458072074201ec3f507ae1f4a01cc02900d2463424d84f121620e2c14083fd008a0e540bd8dcf00ae00f443686530a6e039c24a8405080e00e4411807503960a0c10882bf21b61d1c46a404581ce022a01cc0d309e2015c01e8039229601141ef817d1e8e3ebc91481eb120901a632980e700d241fc34f831f09260c84006833b07ea3a141fd92cf001e12542588f630a6e364473a836306d20d9c73580a9049604f473f80cb0c8e3cfc62b823d0ca20bc411c40a989120a2423a40698ca60acc05483e11c82039c73b83691a76090474380692062124c96780410ca609c408692c10b36092406f80cd1c5a0ddc0718e16815301a48188493259e043c1b180a8821f039c0458069008240c424992cf07ae061c2588241077a039c329832904e20da4086810f258234d47378e3b0b36092406f80cd1c4e0ddc0718e12830f00a471f410da59e070a054c36f078e041c1ad406981ce01a4045c0291c7901a613983e91e2e09041f083d7077a039c329836305160ab41658dc5021a061c06588c7059a022c20d848f11be30b435485291a8201a405442cd80523ae2165c029077a0ca425c810f1c750ab629b832910a636346cc810f8c8e168c28f841b23c61cf439187910d361da43c4921907460e7c22984570a7617ac08781c907e50a2e78b8d93060e14dc4808e871b7e34ec7458e6d021a168c28f808b1f821cf434d83a107de275c70b81d3218d09ce1f083d71cfe0f5c07382731cea0d8c735427381ce0f5c73a8653077a0f5c1f483e104823a046c8808b0a3e14dc31d8f171d0a04f432383590e821cf439186ad0ed21e24054845901be11f41cc85710a75097673b83631cd9039e073824104e609742fe88f284bb09741bf8e66850720f442581871b090a068c68493235109ce073837f02710976073825d07c20ada12ec0e7048200a472180292062126c24a84930082039c12083e10a6e194c2bc8273127230c4639834f245234b4967837f04b909ce2bc80292062124c967849b0082039c12085370ca6190c323893918620d3c6a98057235210144798fc502fa452a12ec05723521014479914b07be3eba120c4c309b61cfc10f800d080e464a073d07f063e0c8434f90412162124c006833b07ea09046c88d391d02039c2bc883f1861090634f904121620c84006831f09260cec1fa8d39069e3a0210fc5150016143a103c2c1139a2794179802684030e94005840083fb178458e813b1b8906b61bf8864824f0e049964027804e081401183548223049c79681111141049e0fe82f71061009e1028029024e0ba41008027037e087c0eb4027840a080409382eb05d23cb40d6863f0c4600a41028023115a04ec141900d08160c3c0138e4084031ce459381ac824f00a4132812703af188c45641278c46081401481d7032a3c7410081ad0d020684011812704ca38d42ff819d1eea36147968d2d1c8e081c2d28e39060609044478f49080e0b5c52482cd1851090672184b5099a094c17b8f271c3e1ee48e88e4483af09940eb802305f220c412088ad1a5a1b4c10f88bf1e4e034432e857d033e2322120c617112217442eb87d4843f1b4c20f88bf221a1eca10dc1bf05bd04462b682eb0222411c0fec1fd0bfe17d430d41118a6a044416d81ac840f01cc03883b0826304bc09889d0830b020c1f64165a59e09c20a3c00b002a16645d8833c81db1ae435e8f8d0aaa03b2065c191039601d449889d302ca2ad40658a5f028e1814553818509f22ae4903916f0d0e104c2338abe8397064430280cb14be21d44e98029040e2a9a065c9d3057e032c54a416582ca2a5455381910c0a00a40e5893100ea2aec4e984f3057e297c103c51703eb01cc0b541cb954e064401481cb15721a3c1c1916d02c2274a0e5c0df154e274c03789d302ca2a5401482bf010a1014559813b025e34620b2c9d30197) (ReplayFast.packedGroup 6 0x3e343b78c350a02284487d405580360b0402a8a2705ea30d41798aa705ce30142278e4f17bd015600d82e705e60b1401182f500aa018c23e80751185018e03a89db14a6288498e90fa80ab006c160806307020bd423e82f30d22015438787750b5e148c9944055858a0e0417a82e708fa0bcc02a84f7005203344e689df139e01a4146862d0e0a0b3c3ba81a7024d033617a81c90f3a19d413690fb143602460b490f280d327344ef89cf0eb229dc51b840713a9018e1c0869108fa4ae43b886df00c600a427b8073041d018e00d82e705e60b1401ec2f50ff9006e01e82c1004e006c1628adc807b0314031801b00d24c7403a80d3007a0afc08280cd043216fc0ee80e501ee040407e809110ca2e4207ec0fd020327f450089f70c1e17b43d281a90c1103f603a80910d1a21948a8409197262d4c12392b9028a4a6c3b88a710e020a9c146809081ef07740af8075082e0f9c948822281cb006c03480d3007a03347218d2d082e0f9c71b834d16cd00f6014803c81a701d41028029018f1c4472140c580ea05dc049c657018d01ee15f80cd04324724473862880d30e4c0698e0d11fa03dc081807b0d860312025c09d0886177201ec07515c62b6c4f08ae715ca07340ad401b803600f4072809301a6012c11e82c700d248f475e864c80d300f411e822501a6006c02582c700ea145c00082d905d6070c15a80688037012c01e80e5047a0b04013801b042a0442072c04b004600f4000823d251a1e0c7ba853301d2165c43482d305d61bcc0fb85f90036393461b88ac8097012c11e80d300c6041a025c23d009613ac07e8219007a0afc1338101012629f406682c501ca0bec61190e51fb2180a072c23d007a0b1402580fd057e13ac10c8267019a04040498a7d01ca49c420b83d90866059c1be83fb1845039620290e50c19012e01e82250096096c07f91548097033416280011c8601d4072403d80ea03f4087803d019a0afc162804b10b6039607286570bc9012e10284eb0432095c42e83a700960d1c06f83a7033e00047229181171e08fa01ec075007a145c441885a822300040eb403d821e03f41d3819f01a6041c11e82c1004e0eac088850b00920e9c0cf800100ea037c92e8623007a216c11f89250e91043e07e823d00ea053c23c92750cc60bdc000823d08622e9c94b88ac820b03341628075075d01161bf804480bf130410f405780ae017a07ec23d00c501fe01d807f003200ec09b40fb920e1e12075c4bf043d038e09888d881230ba45b2406380c615640488075022616d40114091857a018c07180eb012203fc07e90db033e227c13482d10292043c213841d05d21edc3189073089211c4425409181a61564000809100c60414011825b00f601044bd8373078e050a075c559057a018c07180eb01fe03f408e819e81d7008c0d784148123018c07580d306fe1564011807b1cce105427792c10386105c1b9930f07f217740628463012103ae2ac8063004603ac15f879281d70af4071802300f601d407580ff21b6067c08780fa823b054c20a410f85d6109a07dc0010fe63912075c0011d7e03ac17b87e481d7213c8ad88348157248c4564063815603ec03180e3004601ec08e8473058a0afc17c810f028641440f180ea821f1784087411d80460b1407d80e300c647ac24580ff021f0cd431c8a7081f710140318023057e01ec47e80eb818a0ae40a140ab804601d4032406380c6038c0118699020a03ac05590b1053a0bdc16282e9057e178419a88a7124e247c08e816f0dc503ae34c802300f201ec23480eb057e10144218823053a12b424c830b01e903ae23490f481cf04ec7a680fd0955038e011807500ca053a06bc195038502fe8788513101a27aa05ac49d092a087a04ac02909860c8c35880110c4a087c26b84d90ca61bac456408f808a42c482080390ca60c84113831f20c6093400884971faa0ee42cf8d5d08120e3c04780950b8a1f74054c38518e102564d0838518a5023e3ee838518e5011604783e107ae00e42b1916f06f606fc04a835d1f0201140df84370cfe070403a80210072141c52540958072023c2b1837b1716026424e84950a62025430c821e812b023c01c8b8b0ac623b42cf408f811e0104733408f827223ca022c6e1086e06fc7d34041807a373c818849b21620f5c0208039092a023c04a804501fe322204ac1b31f06008c07f809100f205f2047c039007a011407f8dcf21620f5c818849b00461fb404885dc80c703fc3614045807a0104075403d807a383496180450082115403191dd0e85018e022804108aa00f4066902f0072023c054837f1e8a40c483f80fb0926125c24d83d722ee02540de817d00c6491442280b4812b45dc07d804106fe0334135843525a602542fc814b053202d650687f481533e1401e4091886e1a04195408f808a00f40ba84e3007a010422a80bb23ba0334014804502ea01d4817903104d6124c96980698bf202a2022c04108aa00f4066902f0072011405f82c703323d1481880fb092e023c06682c7072e01a2047c2090ae901168ee804108aa00f4066902f007201147a29031258612547c186a524520adc2d585f908ca2112022c0390bba00f6817803d2586011401c80d7011e284c161865e811f41fc04780950126024400b902f0432010422a83d7086a477481884930406)) (q (ReplayFast.packedGroup 6 0x21e1c9808b010300d451f83850036246a035c381144d016e17a805b13d600d4032405f85ea019202dc2f501220bd417b80cb040a008c01a80a705d600d451f8a4109ea27ec10280292236390c48d874f0a66067a01ac03505ee032c03a891b05ea27ec05280c30052361201aca4300ea00d451e805b00be0b1404280bf00d617342058a3680d700a46a9405f80b6290c03a891b005229042e380810196017c15f806b05ce0ce44fd80a51b4d02065218a410b8e016c03a82e900d60afc02fc085017e350202dc035147a017c173862323d601ac15f805a80bf00d451e86230752177c02f8134806b290c014803503060bcc17489fb143e021c21e844b09da28dc0ba8b4f0132391c1f582e9143e0bcc4fd8075034a1044044806b1f760ea461b902d057e1fe480789eb0102282c0ff81928133171c52082c513d602461608026810f18b403a891b039e43ac2e38a41058a021c1468206810f01d448d81cf0d1640cc3b68709113214dc3168029059e4d240d8821d048611fc505837f1ee500d603a891b039e290c06591350ace1db43b787091f1a00d44fd82e7143e0dc48b8829b200100d62b3876f1f1a1a2c03a891b005202940c681b1006a289a02dca2700ea021420285630722122c09c8091013a02d402d922d0132021c1bd409180522e8a046c44d07a501364198a0c808708648bd8c59208e218201fc01b236100ae172827f06c1004e11e80290076010c01f802b00260044007800d1f7a02340488251253a028426582f3009a22ec3ad8e371a5a39047238f9506361c7438d8d851c8a33147218069024638fc3c887690f1615e432387b5000e15cc2bb85a30b9e3d2c28d851d0c0e38ec170876d14561a8420c83608143024401f808d0142084c05a800f21b6320a050c08d1f7a05dc014803b00f501361028bb5058e21e417382b50fbe1a14849825f009902461798043003a151c3f38345011a04ec1f2809110de422a048c3e507b600a401d8043002610540c58563012203ac2ca84db0005024605b851917462e742248363066e2102046c02900760b14444807b817e34b203cc3991c7901a671b8d2d069a390a031c8af094a2002026c1f9015e23ba025c96114062dc45cc85d3173500de1b28036807b36240198db4804b180c630401b807a0dfc733801b007a01341bf8063020e01e405982c505e60bd41738025091601a4106804b080a11ca012c01b007a013416282bf004a0bd43fb4069803600f402682bf05ce2a841bf8063020e01e417984a10166120416280c520f6009403a8069091611ac20a913d0f3605340bc406980822a841bf807523ea3b6c435873b1159018e01e804d058a03140df80f900f501361bf826e807b006c179802500ea0154031804d058a0b9c046803d00d230ba046c04d058a0602026c04d011a031402a8025012201d458a8883005207d2048c181009b02340628063009a13cc0148e42809b006c17981910036015402682bf05ce30543168bf10122440c09580ce811b018c026805500360bcc17a808d1866171c34480cb0c7210140e2812b239630aa046c025185d01a6011802909ee01cc92e8d4e809b018c02a801b05e6009417a807500d2031402682e715420afc157808d0bf207140958b0d165e23740fe8b290d1a2f04050404d80360bd461a805500360bd4012806300d2013415f8023018a032459484f70175032602682bf030102862028b22811b008c7068acc809b006c173806900c6015417982f5009a22545698a9b154a2ac427986a2809b01a4163801b018a018c02a82f3004a0bd40e2812b009a2ff45f38c030d1a13cc5e08bf70142023437840a19112128408a80e700f7034403d404d80aa071403482c700360b9c062806305ea01346138c0f0d1a13cc503404d80aa04ac03482c7040a006c179828d02d2051417e81c501be033c13c86b701921bf438484a1054e0aac0d58dc909a601340a8406980aa006c179802505ea0b041738aa10142303c6228ab117ce01a409580290375028616280230142383459440a1858a008c066406380aa006c179802505ea01d40318c4919162b4409580d3058a008c03480a11659034e00d82f500ea0bcc56882e7184a312464780c50eba300415f802324fa2cb205dc0731a79018e02a801b05e601d403182c5004630c405d80cd805201cc69640bb80ea2c5a050c02903b501a600d82f31ca5018e00d82e700aa01d403182bf00d21754551406980ea31c403a8c1300ea1d745f74063818a01d46188029110607d458b4055804a018c162805480c7006c17a86ab004a01560c08a3c804b006c17a807500aa10a423e802500c6060c0e48069025629bc5a08eed0052056c639406980360bd402a802500c602ec0b48069059249d434a802280d3060c03a8429014201a489a81b880d3060c214847d00d23bb40dc4069830611f446181c900d102ee17a82e70176288c3e38a2481770b9c0e482f500ea29bc6138c2500d300a40ad406380360bcc065402580aa006c17a807500c601a416480bb05e627445588aaf0fc6171c15f85c9035a009205dc0bb154d01a617382f31539018e02a801b05ea018c1738c0f0f8e3032031c05500360bd40b48063057e01a41bf8e6701422f7c9988a2680d311f487d887280c7015400d82f5004605a40e4807524ea0284513812b0312) (ReplayFast.packedGroup 6 0x10e020802b80f6007400a8037005a0bdc8e8921f0052039c026802b00a6016402183bb03c901660738053002a0bdc016921f23a200ac014807b003a002c71e823f10b607941a483ba80a7005417b802d243e4744015804d005200dc03d801d016e0bdc06280438016014c7218e37067e010c71c4053801601d487c80f1173a080c15a836901ad0136016801d00ea104400c4043a59e002c19d908b06d20fd40c28416806f01ec162807b208e037400e800b211600b400a82e910ae070c1b988a0803300b403d801d003203c40f9806100ba016400a82f70ac6036c1be84951e42070a016c2f3002900ae00e80750042445c19691f080330054179801d00ea01fc2f3805100f6014c00c801505ee487c015829d058a177c04180f509160ee412c80708057005417b921f003a01d403f85e700a6014400b8021003201ec16285df0106209c117856302e5005600a80b100f60074005801501460b142b1859d06fe01d40158483057e004c1a283230a9a3d341b482e7173a1e32015c01d005a02dc015840b21720132015c015003a02dc2c88547068a01d4010807b058a00ac039818b00fa010c06e8039006e0df2026c01d00f6002c845802b803a00542a6859102520dfc016854700f6002c0398d63223e03c4006800f00220954372867f22920f5c01c80ed082a086c13a80cd005601343c64073802a00742a68591025200b42a3834500ea008403d800b031610543428073012e0fb489e82e70c81025e04b847080e71a142dc80a70241010e0f890da805b005405b807101ce00742a6802d0b22418c03a802100f6002c4ff89270b661fbc07c807308260fd41228211008503e60988c3b1b89039e162807a80e71224039401581ce198c00a40e780f6007403a80b70b220b1415f812901ce120c1b688330219039e00e807b016e0afc073859100ea030c00580f9208e00a40998b9d061a0b8c34240f9803a01ec07882bf016e164406d91d1001610ec10185c3002e0164893837d0cee09fc17c40e7803a164403d84c71ac6036c07840b7803a01ec2b1835e8147007403d800b2115010e44088b702e20f441e788a3116e05fc0b8402589a212da00ec01d092a02dc2628014803b009400e8d6300f60254358800d05ea010a012c0e7029e005601287e7003603e4010807b058a199c32e848b00ca005457485450a92028c20940f980f60b140648015082d009617a801b00f6418c00a82c5057e00941cc88f3098e1ac40088323183a20cc1994025802a101417a844708f221c4012409f963a027c6e240c98036032207bc3e721ca47b203dc01b0052008c03d40ed882a00e49584099813201d44674073a33611bc2a4854500e6025c20640738a9215142c640719852015602a801b134101560388c5300aa0afc1628be918aa04fc01a407180aa002c038908b18a101c603a89a1006a00a41c1816100ea26841c1805514560b1462a4055961e30a4076807100e601544d040ed81ee2c3c01180ec81ef03dc0148b0f18aa30a403a89a100e213e40b580bf05e6032c17a863881ef00d401180291d4e2c3c00d89a100da145c6a740ed80520b0401382f3038e04ec68c40eb91a603ac0398071123903ae4a2806f13d9039e33185570a4a198c27440d580da0a9409580ec800718942b18f57062a03547b2881517161054215800281cb39cc71d40bd817a00d206fc5170fa20edc14a40d589b203aa069d0d9225d03462e58c32819f187c10081570751033641d816681930e64479808a81430d241a940938172028406682f70c4a02fc0498177050e0c5c31280bf050e024c91480b506320b6c33440a18192000431280bf012605dc28b87cf057e02842be8339052622b2050c625017e145c15f80c90002024c1438f0d016a067c0508751107a033c06882e921b608d2068c41f21b62b12067c625017e3c3405a831905d2107c86d8236819b02fc312809302ee46f2064c0290c4a02fc04981770a2e096c15f804b018a391c2e3895f140201bc69640c5a372391a05fc25b001602fc01480c51a5902fe005807504b602fc1d340c580ea232205ecb7b12ae2d9c59a811716f9023e1bf808e817703fc5fa40b78612053a059c1d3088100f615d803c815f042405e40a7893e0eb2050c23d0e6500c60188324813b046c6d9409991662c02048c0a5135214e44d6408783de2df2040cdfb0af237e202dc8830046145c02d806b803602fa02dc0291a9d00d602d8a43006a28fc03589fb0a72053c0e8406b80d60bcc0658081147a016c13b8a4280d7020451e803500d628fa040ca270036021c0408a37006a28fc02d8a430d120bcc06582e72202111450f408780b6290c0408a370122032c22889fb010e00d451f853901321e543d085cd02d9026601a8a3f13d613dc02d8a430a721a2401485810b0e0dfc1c2855d1236204c5054091806a28fc04389eb09ee016c52189fb0a72020451b86890052173404887950b02161c1bf83850aba246c8438a0a8123016c5218035147e1e840db862d05d2287a043c2c5006a28fc52084f300b6290c0408a370b8a27ec29c802903b10206040805b148600d451f8029010e032c2058405148228e42f585890a720bcc4fd4087810e246c01a8a3f00b6290c014809113f60b9c04c89eb017e13dc92e816a8133016c06a4091830608f429c80a51b49))) (q (q (ReplayFast.packedGroup 6 0x1cc16082c5004e137a041c073019100c603980c908ce005433486370062102c246807305ee02dc0cf80bc810322b40398081010638dc696834b1c7a189492e80930f9e02d4001801500a616ec128801f052622e411d408380e622b410b8e0501bd02064568e371c860d241a6833f1c7a34b471c836701aa0a7a03ec07324b901e60398082803701cc00d405580aa00a471e8f391b0a34b40a080ac80eb01cc03a407780e6029203ac40b003501ce0398029013e01ac6964045808a4102039c09f0045005e26880ee801b003400b83fe80df01bc02f406d8d1a13d43028571005201b414281630d7a1afc3cc87af0c2219e403083c480cb0e1402e4019805204ec00c406181a2172c054808480bb13cc346805d0f3e1ec42f9405d8d661b0406c81b520d901660478ba2807700ec0764055833a03aa029c015115d013e28b80c6804307b40104009879a0022021c0a100c900c617a812c803b094403087bb04c646ba005c0811bdd000e0148003003a3e641bf80890062000c00e804100160054027807d0ac21662018c57100ba028c163401d8006010402780310086015400e805280ab2e8c1b18b9c80a7002c0ce804103463524027800305ee30a41f680530fe60bb41544053802a3abc7668d5111ea20947bb80731d29010e005801b009e00c4001804103460674311840b091635241b180431851013e05780c28063002c0d180410036067401886230816014a018c00b0346067400d8041003a3524038840507da20b4456401d8016000c02082f7075201f402d80dd0bf5000e00580030036068c00e848a8007002c0d1801d0916000a00ec2f30125002e020801d057e002c01f801d0062013c02c8219018a080c5c68493093e1394448884c8063007401f800b043202fc06280590061013e075810c801703ac014803f003a0314067800b0036013c6d98e37061e391c1e89193080a0152027c029003a002c00d8015019e084c075803f040a034c05f80c51c8a387c6d98e471c1614840279193080a038a02cc0d3208d00c6147890c803b00a4018801d004603ac05b823d01a602fc06280151c8a387c6d9852100ea033c817807700b2382a03bc0cf1c8e38dc1e88d2d005e00547228049009e01dc0a080a506c615c40724077819e391c01784030e421a9c97f8076809f38dc00a8e45097238e4187840305361c5c71a86d50166013c2d086e880eb02dc01180eb1b6600c400e80bf018a01046968e3700f20f4403a40799c6e0054721802f0f0a1c5c36a91f51c8e0a6c71a831d1c1601ec72a8e3d05ce0a8c4744031803a00c403ad1f51c8d00c60758db3017e031401885f905360c7471a4031816e16fc01180eb1b66034c70f801d017e03140468075205e00c203acd2d00ea01e41ea8070806338dc18085bf1a5a01e470580151c8a12e429081d51b6608f471f85a3012e1b9c36881e109aa08843b1829b1c720b2471d8e3506c60a5c71e8497006215c478740979c6e34b4017871f0eed023639a919e80f302743d183d11c8d016639a88ac803b008c05f801501d6016403c801d0c4a0224160829101550076046807900b203ac0208023016e02fc062801505ea025c05587c9063a0fb42fc801c815721140558b16811b01e402c80eb0082008c05b80d3018a0bd482390650a2e0b1c04683ed0f9246543ab841509160dfc189805c811b00743768671011901e617380b68037006c03c40ed8036435203fc01b00fd02f600d80bc8123006c048404b8036012a047c01b011d03ae00d8c20804300840ac40dd80360ce206dc01b241d035e00d838a81ab006c1b640d3803616da066c01b2201031600d8aca8187006c5fa40c18036496205fc01b23c902ee00d90f8816f006c06140b1803625a2053c01b1325021600d89aa80bf006c4d640598c46033c00a883900b5008600d802080af0164038402d8ab2006c042801500be02dc0168c37013e1a0c00d92590ade320c3db819f017900b605b805f014e1224067918f0ab2006c05d802900ae43e40168405075246a41be81bf06ea10d406580b1105102ee00a80cf0b32063c05b80a7002a12242ac801b113e033412880bc816f02bc05d405f9f7a029c244918f005a122400d8085028e017a058c27b0f560d02053c01b010a029c050805e814f0f642ac85e0805b00a401640a5803646f2051c09f1861028600a883905ea02fa02ec08b07220174179808b0126025a02ec2c1185e027c02e8aaf003624bc0e7802908b6028c4e8405d806a0284619805d0392027c01480a300da0bd42a140a3a57e1dcc2aa80d280bb006c02e40a1813e006c00a80a11232267495f87710ede1aec37c8f8d119608cc09589af0c560a8407589970b7e19f2050c09f014202940518035013e00a40368b19257e1a3c3b9855501e606d498087068147029401480c11632035451940a18052006c4aa89f916de2324347811e813f002c04bc015107101e647980788107006c1cc407d973a05945d1407b9c86382c7228e370af2028203ac3dd064d01ce15180fa80c323dc128822d23c1017617a823280b304bc01a40539a9201c2026c0350256032a021c041173900de3f984f3010d00b60fd807080570c140f4401d8276027a00cc0231a310056021801505ee00b490f91d1003a00ac263835100ea008426e803700f6358c078801904a9) (ReplayFast.packedGroup 5 0x2ee2009c029002601fc02c8fbd002a4a747a28e45203e01a40138c3480274a7400a801b04b6015472280cf1e72002c049901f002630d40258f4d06d20c3a013c00b00f1008e264856f01ed006603c8e3c802f0b14035840b002a00a4722802700ae0062005c00b0912005401182f50052005a011c2f7004604ec311838f0c46008c00580710052102411880e080470bd4011402b805a0862011c0290046188c00bc043002d008e17a805e802f0004027400b951e0bdc09d80cb019a122c026845d00e2005c0058023005600a40224023819e371403884090045002e54782f70276032c066848b009a00d422e8071002e0054005840900620464047808a8063032c04f8c33014e1a342e58a1900da44145ef400b80e2032c0058119005730b4615832f05d63012005c69f007208a46a3800a80470184045400b80e2027c0398c2d18560e74005401785ee00ec01f80150916373c01e8023040a096c15e808b005201ea006c5830109000600a800300023914018806f001a00cc0008e45006200ac1de85e1002d00ae15e80011c8a08f4018819f008e1cdc0e080e902ba00ac006823f111600cc3bb87170e96014479285e107b20242028c04700a20a6c05d883c808f000403a808d00ba011c456408d80ea02347924075806200cc03a8001001a08fc4458e45057a01742f0802b077a0f643bb87170e9602460678023040a01ec71f8e3d232200b4579408d801a000472285bf002d011e0188033202e08f4023407580023914018806f811a0e9c006823f000208f41a680450126455202ec19f047a236c04d8438808f017c03840338c4600340008e45002e01d4038402b800238d200bcf23002e3c8c0188537000208fc1e58d85109602440d080ca802f20f41e8823e801b005c00683a7000239140188077011a212c27e8f250c8e01bc01a401780620004722805d001b035c11e91a122aa000415e8017004608140cf8d8500fe036c060883d008e01447058033247a236c71a810b0ed638ec015825300190176022808c809b119c02b403180620bdc0264031847a20f417b8f59006204ea013c2f705e6009a025c02905ee0bcc00a8e45004e016c01480151c8a0bcc17b82c5057e01740254059802a39140228e3d1c8615e404f40459c7a01640678e3d00aa0114040407385aa032a030c07300c1027e0398c30806f01cc01b408780e6021a04ec07316f50246039809080b701cc02d404b80e6012a027c073009d025e03987ce811b01cc3f2408980e62f2a042c5791c89017e0398031002a02e40008e45004e07bc042805d80e61fcc0f7800118e6017c1c2805d00690216001855a804f)) (q (ReplayFast.packedGroup 4 0x7c14986d5006a079a003c25b000b00a47218005003200446968015002e001c71b918106f213f422a8251094a0bbc007802d0035001e1028003002a485439086ad0e2e1a4c6d9802f013e003471e8e450966005c11e8d85000e3ee47208c1f0012469c0338e3b06c61c5471c4019800a390c00880451a5a01a410c8347099238e400d84fd06ce00847e14011800a463c1088005002a0814011802b00f1001600a8e431b66081472388ad003200146968219049e209471f801d1c6e01042dd82912436004447f401d802a391425984030e2e1c643a5869710360fbc4eb8e3909fe171c17a8c34800b006410282111c86005404f800d1c7a22b47238e45002e03540608005008201dc06d8039203e00c49148c34800b382c26881d3002a39142598db3047a38dc00283010806009438b85c70b821dec61a85410a360bbc70f802d0065006645680150102010412885bb003208641278261235d00661088081115a005402080c101aa00e401940178c46004c162807d058a00a44568019002a005c2fc802705ce007415f8018804738f4002807a8037008c00d403984a6018a01ac253100100ce86d801a8063438400d402d84a608ea013c0dd04c9006615785f9002f006400b805a803300a404c80188037020c0148017179a00d404480b100ca) (q (ReplayFast.packedGroup 2 0xe01480090b8e391c06780150016001c0738e450006390a004c00b002a039c0048e448017002c04140078002001a001c003006d00260018086800f000c04e400596fe000e00b805b0026000c00280cf000a001c10982050052005c00a80b5012e02546d98e371c16391c4568d2d1ece012402985bb0e2e) (ReplayFast.packedGroup 0 0xc00580010009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31110 : (runProg 6 (evenMask 217) (s31110,get4 s31110 0) p31110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h76 h82 h88 h90 h92 h94 h96 h100 h102 h103 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u80 := (R u96 (R u94 (R u92 Z1644 92) 94) 96)
  have u128 := (R u96 (R u94 (R u92 Z1645 92) 94) 96)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s31110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4052 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,(R Z4950 u76 76),Z967,Z967⟩,⟨Z2229,Z5651,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7169,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z190 u100 100),Z4296,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1201,(R Z5092 u100 100),Z1201,Z1201⟩,⟨(R Z2476 u44 44),Z5860,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4714,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2673,Z6615,Z2673,Z2673⟩,⟨Z3575,Z7796,Z3575,Z3575⟩⟩,⟨⟨Z669,Z4836,Z669,Z669⟩,⟨Z2047,Z5398,Z2047,Z2047⟩,⟨Z2877,(R (R Z6901 u18 18) u82 82),Z2877,Z2877⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4100 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1045,(R Z4999 u76 76),Z1045,Z1045⟩,⟨Z2327,Z5704,Z2327,Z2327⟩,⟨(R u92 Z3112 92),(R (R Z7189 u18 18) u82 82),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨Z247,(R (R Z4436 u38 38) u102 102),Z247,Z247⟩,⟨(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30),Z5134,(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30)⟩,⟨(R u113 Z2532 113),Z6023,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z7498 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z450 65),(R Z4749 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5300,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2707 49),Z6742,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3641⟩,⟨⟨(R u94 Z716 94),(R (R Z4869 u38 38) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2107,(R (R Z5434 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2912,(R Z6955 u88 88),Z2912,Z2912⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4154 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1080,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1080,Z1080⟩,⟨Z2351,(R Z5783 u100 100),Z2351,Z2351⟩,⟨Z3175,(R (R (R Z7211 u18 18) u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z296 u102 102),(R Z4562 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z5175,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R u113 Z2569 113),Z6159,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,(R Z7551 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4774 u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1822,Z5326,Z1822,Z1822⟩,⟨(R Z2778 u38 38),(R (R Z6763 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩,⟨⟨(R u79 Z751 79),Z4901,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2142,(R Z5470 u100 100),Z2142,Z2142⟩,⟨(R u26 Z2969 26),(R (R Z7050 u18 18) u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4242,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,Z5066,Z1168,Z1168⟩,⟨Z2380,(R (R Z5806 u38 38) u102 102),Z2380,Z2380⟩,⟨Z3220,(R (R Z7256 u18 18) u82 82),Z3220,Z3220⟩⟩,⟨⟨Z356,(R (R Z4602 u38 38) u102 102),Z356,Z356⟩,⟨Z1492,Z5202,Z1492,Z1492⟩,⟨(R u113 Z2633 113),(R Z6379 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,Z7753,Z3512,Z3512⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4798,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1922 u102 102),Z5359,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),Z6849,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3737⟩,⟨⟨Z924,(R Z4921 u76 76),Z924,Z924⟩,⟨(R u108 Z2173 108),(R Z5613 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3014 u90 90),Z7131,(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4060 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,(R (R Z4956 u76 76) u100 100),Z977,Z977⟩,⟨(R u108 Z2274 108),(R Z5668 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3092 u44 44),(R (R Z7173 u18 18) u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z200 1),Z4306,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1207 u32 32),Z5097,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2491 108),Z5869,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u63 Z3266 63),(R (R Z7288 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4724,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5274 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2686,Z6663,Z2686,Z2686⟩,⟨Z3589,Z7837,Z3589,Z3589⟩⟩,⟨⟨(R Z692 u30 30),Z4842,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z2051 u38 38) u39 39),Z5402,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨Z2882,(R (R Z6907 u18 18) u82 82),Z2882,Z2882⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4110 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1052,(R (R Z5014 u76 76) u100 100),Z1052,Z1052⟩,⟨Z2331,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2331,Z2331⟩,⟨(R u63 Z3126 63),(R (R Z7195 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4458,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1363 u28 28),(R Z5150 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2536 113),Z6067,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,(R Z7525 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u26 Z465 26),Z4753,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1765,Z5309,Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3647⟩,⟨⟨(R u15 Z727 15),(R (R Z4873 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2112,Z5440,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z7018,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4178,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1110 94),(R Z5050 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2358,(R Z5787 u100 100),Z2358,Z2358⟩,⟨Z3198,(R (R Z7217 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z300,(R Z4574 u100 100),Z300,Z300⟩,⟨Z1447,Z5187,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,(R Z7561 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z531 15),Z4780,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1830,Z5345,Z1830,Z1830⟩,⟨Z2790,(R Z6799 u88 88),Z2790,Z2790⟩,Z3692⟩,⟨⟨(R u15 Z762 15),(R Z4905 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2146,(R (R Z5477 u38 38) u102 102),Z2146,Z2146⟩,⟨(R u26 Z2980 26),(R Z7082 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩,Z3882⟩⟩,⟨⟨⟨Z148,Z4252,Z148,Z148⟩,⟨(R (R Z1177 u88 88) u95 95),Z5073,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2387,(R (R Z5810 u38 38) u102 102),Z2387,Z2387⟩,⟨(R Z3224 u128 128),(R (R Z7264 u18 18) u82 82),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z369,(R (R Z4610 u38 38) u102 102),Z369,Z369⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5207,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2645,Z6535,Z2645,Z2645⟩,⟨Z3525,Z7763,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4804 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u103 Z2010 103),(R Z5376 u100 100),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u127 Z2847 127),Z6863,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3746⟩,⟨⟨Z940,(R (R Z4927 u76 76) u100 100),Z940,Z940⟩,⟨(R u108 Z2177 108),(R (R Z5618 u38 38) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3018,Z7139,Z3018,Z3018⟩,(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4076 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1004 92),(R Z4964 u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z5676 u38 38) u102 102),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7179 u18 18) u82 82),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4334 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),Z5101,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2524 49),Z5955,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R (R Z7292 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4735 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1712,(R (R Z5279 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2695,Z6703,Z2695,Z2695⟩,⟨Z3596,Z7850,Z3596,Z3596⟩⟩,⟨⟨(R Z697 u30 30),Z4848,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u103 Z2064 103),Z5412,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2888,(R (R Z6911 u18 18) u82 82),Z2888,Z2888⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4118 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R (R Z5018 u76 76) u100 100),Z1064,Z1064⟩,⟨Z2341,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2341,Z2341⟩,⟨(R u127 Z3151 127),(R (R Z7200 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z275,(R Z4476 u100 100),Z275,Z275⟩,⟨(R u92 Z1370 92),(R Z5156 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2541,Z6091,Z2541,Z2541⟩,⟨Z3395,(R Z7530 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4759 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1788 u39 39),Z5314,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2743 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3654⟩,⟨⟨(R u15 Z732 15),Z4887,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2122,Z5450,Z2122,Z2122⟩,⟨(R u113 Z2947 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4204,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5054 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2367,(R (R Z5798 u38 38) u102 102),Z2367,Z2367⟩,⟨(R Z3202 u30 30),(R (R Z7224 u18 18) u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4584 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1471 u30 30),Z5191,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2598 49),(R (R Z6219 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7566 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z556 79),Z4784,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1843 u44 44),Z5349,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2801,(R Z6804 u88 88),Z2801,Z2801⟩,Z3703⟩,⟨⟨Z811,(R (R Z4911 u76 76) u100 100),Z811,Z811⟩,⟨Z2156,Z5504,Z2156,Z2156⟩,⟨Z2992,(R Z7089 u88 88),Z2992,Z2992⟩,Z3907⟩⟩,⟨⟨⟨Z160,Z4266,Z160,Z160⟩,⟨Z1185,(R (R Z5079 u38 38) u102 102),Z1185,Z1185⟩,⟨(R Z2398 u102 102),(R (R Z5814 u38 38) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),(R (R Z7270 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z376,Z4652,Z376,Z376⟩,⟨(R u94 Z1536 94),Z5218,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2663,Z6559,Z2663,Z2663⟩,⟨Z3545,Z7776,Z3545,Z3545⟩⟩,⟨⟨(R u79 Z646 79),Z4812,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u103 Z2019 103),(R Z5381 u100 100),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2859,Z6870,Z2859,Z2859⟩,Z3760⟩,⟨⟨Z950,(R Z4934 u76 76),Z950,Z950⟩,⟨(R Z2212 u44 44),(R (R Z5623 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),Z7155,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4988 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2295,Z5690,Z2295,Z2295⟩,⟨(R u108 Z3105 108),(R (R Z7185 u18 18) u82 82),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z233 65),Z4356,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,Z5124,Z1287,Z1287⟩,⟨(R u113 Z2528 113),Z5995,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,Z7353,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4741 u76 76) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1736,(R (R Z5283 u38 38) u102 102),Z1736,Z1736⟩,⟨(R Z2699 u100 100),(R Z6734 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3633⟩,⟨⟨Z706,(R Z4864 u100 100),Z706,Z706⟩,⟨(R (R Z2082 u100 100) u102 102),Z5416,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R Z6916 u18 18) u82 82),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4128,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1074,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1074,Z1074⟩,⟨(R Z2345 u111 111),(R Z5770 u100 100),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u127 Z3162 127),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z285,Z4502,Z285,Z285⟩,⟨(R u92 Z1377 92),(R (R Z5161 u38 38) u102 102),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u49 Z2546 49),Z6135,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,(R Z7545 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z507 u76 76),Z4767,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u103 Z1809 103),Z5321,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2768,(R (R Z6758 u18 18) u82 82),Z2768,Z2768⟩,Z3663⟩,⟨⟨(R u15 Z737 15),Z4894,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2134,(R (R (R Z5464 u38 38) u100 100) u102 102),Z2134,Z2134⟩,⟨(R u113 Z2956 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4220 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,Z5058,Z1135,Z1135⟩,⟨(R Z2374 u38 38),(R (R Z5802 u38 38) u102 102),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u94 Z3210 94),(R (R Z7251 u18 18) u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4594 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1481 94),Z5196,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2622 113),(R Z6295 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,Z7737,Z3501,Z3501⟩⟩,⟨⟨(R Z586 u28 28),Z4793,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5354 u38 38) u102 102),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R Z2805 u102 102),Z6842,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z2165 108),Z5508,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3005,(R Z7094 u88 88),Z3005,Z3005⟩,Z3980⟩⟩,⟨⟨⟨Z173,(R (R Z4280 u38 38) u102 102),Z173,Z173⟩,⟨Z1192,Z5086,Z1192,Z1192⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5844,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7275 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z380,Z4706,Z380,Z380⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5237 u100 100),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2667,Z6587,Z2667,Z2667⟩,⟨Z3566,Z7783,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z657 79),Z4831,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5386 u38 38) u102 102),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2871,Z6882,Z2871,Z2871⟩,Z3764⟩,⟨⟨Z961,(R (R Z4942 u76 76) u100 100),Z961,Z961⟩,⟨(R u108 Z2219 108),Z5647,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3056 127),Z7160,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4054 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R Z4951 u76 76),Z969,Z969⟩,⟨(R Z2241 u111 111),Z5652,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3068,Z7170,Z3068,Z3068⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4298,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1203 u32 32),(R (R Z5093 u38 38) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2477 u44 44),Z5864,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),(R (R Z7281 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z401 u80 80),Z4716,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5270 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6619,Z2678,Z2678⟩,⟨Z3577,Z7820,Z3577,Z3577⟩⟩,⟨⟨Z671,Z4837,Z671,Z671⟩,⟨Z2048,Z5399,Z2048,Z2048⟩,⟨Z2878,(R (R Z6902 u18 18) u82 82),Z2878,Z2878⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4104 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R Z5000 u76 76),Z1046,Z1046⟩,⟨Z2328,Z5705,Z2328,Z2328⟩,⟨(R u108 (R u92 Z3113 92) 108),(R (R Z7192 u18 18) u82 82),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨Z255,Z4444,Z255,Z255⟩,⟨Z1341,Z5135,Z1341,Z1341⟩,⟨(R u113 Z2533 113),Z6031,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R Z7499 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z452 65),(R Z4750 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5302,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),Z6744,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩,⟨⟨(R u94 Z717 94),(R (R Z4870 u38 38) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2108,Z5436,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R Z6956 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4156 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1086,Z1086⟩,⟨Z2352,(R Z5784 u100 100),Z2352,Z2352⟩,⟨Z3177,(R (R (R Z7212 u18 18) u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z297 u102 102),(R Z4564 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u92 Z1429 92),Z5176,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u113 Z2570 113),Z6163,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,(R Z7553 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z512,(R (R Z4775 u38 38) u102 102),Z512,Z512⟩,⟨Z1824,Z5340,Z1824,Z1824⟩,⟨(R Z2779 u38 38),(R Z6793 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3689⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z4902,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z2143,(R Z5471 u100 100),Z2143,Z2143⟩,⟨(R u26 Z2972 26),(R (R Z7051 u18 18) u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩,Z3879⟩⟩,⟨⟨⟨Z139,Z4244,Z139,Z139⟩,⟨Z1171,Z5069,Z1171,Z1171⟩,⟨Z2381,(R (R Z5807 u38 38) u102 102),Z2381,Z2381⟩,⟨(R u94 Z3221 94),(R (R Z7257 u18 18) u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z359,(R (R Z4604 u38 38) u102 102),Z359,Z359⟩,⟨Z1493,Z5204,Z1493,Z1493⟩,⟨(R u113 Z2634 113),(R Z6387 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7755,Z3517,Z3517⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4800,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u103 Z2004 103),Z5360,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u127 (R u103 Z2840 103) 127),Z6850,(R u127 (R u103 Z2840 103) 127),(R u127 (R u103 Z2840 103) 127)⟩,Z3739⟩,⟨⟨Z925,(R Z4922 u76 76),Z925,Z925⟩,⟨(R u108 Z2174 108),(R Z5614 u100 100),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3015 u90 90),Z7133,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4064 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R (R (R Z4957 u38 38) u76 76) u102 102),Z980,Z980⟩,⟨(R u108 Z2280 108),(R Z5669 u100 100),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3093 u28 28),(R (R (R Z7174 u18 18) u82 82) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u1 Z201 1),Z4308,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,Z5098,Z1235,Z1235⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z5870,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨(R u63 Z3267 63),(R (R Z7289 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4726,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5275 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2688,Z6667,Z2688,Z2688⟩,⟨Z3591,Z7839,Z3591,Z3591⟩⟩,⟨⟨(R Z694 u30 30),Z4845,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5405,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2884,(R (R Z6908 u18 18) u82 82),Z2884,Z2884⟩,Z3813⟩⟩,⟨⟨⟨Z35,(R Z4112 u76 76),Z35,Z35⟩,⟨Z1053,(R (R Z5015 u76 76) u100 100),Z1053,Z1053⟩,⟨Z2338,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R (R Z7196 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4462,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1364 u28 28),(R Z5153 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2537 113),Z6071,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3378,(R Z7527 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u26 Z471 26),Z4755,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1774,Z5310,Z1774,Z1774⟩,⟨(R u113 Z2733 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3649⟩,⟨⟨(R u15 Z728 15),(R (R Z4874 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2113,Z5441,Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z7021,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4190,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1111 94),(R Z5051 u76 76),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2360,(R Z5788 u100 100),Z2360,Z2360⟩,⟨(R Z3199 u30 30),(R (R Z7218 u18 18) u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4576 u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1468 u30 30),Z5188,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R Z2593 u82 82),(R (R Z6199 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3458,(R Z7563 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z550 79),Z4781,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1831,Z5346,Z1831,Z1831⟩,⟨Z2792,(R Z6800 u88 88),Z2792,Z2792⟩,Z3697⟩,⟨⟨(R u15 Z763 15),(R Z4906 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2153,(R (R Z5478 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u26 Z2981 26),(R Z7085 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3883⟩⟩,⟨⟨⟨Z150,Z4256,Z150,Z150⟩,⟨(R (R Z1179 u88 88) u95 95),Z5075,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2390,(R (R Z5811 u38 38) u102 102),Z2390,Z2390⟩,⟨(R u63 Z3232 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z372,(R (R Z4612 u38 38) u102 102),Z372,Z372⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5209,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨Z2647,Z6539,Z2647,Z2647⟩,⟨Z3528,Z7764,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z622 15),Z4809,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u103 Z2013 103),(R Z5378 u100 100),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u127 (R u103 Z2849 103) 127),Z6865,(R u127 (R u103 Z2849 103) 127),(R u127 (R u103 Z2849 103) 127)⟩,Z3756⟩,⟨⟨Z941,(R (R (R Z4928 u38 38) u76 76) u102 102),Z941,Z941⟩,⟨(R u108 Z2178 108),(R (R Z5619 u38 38) u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u63 Z3024 63),Z7141,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4015 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4082 u76 76) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1005 92),(R Z4965 u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z5677 u38 38) u102 102),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z7180 u18 18) u82 82),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4336 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),(R Z5117 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2525 113),Z5959,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z7311 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),(R Z4736 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1733 u38 38),(R (R Z5280 u38 38) u102 102),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2696 u100 100),(R (R Z6714 u18 18) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3613,Z7851,Z3613,Z3613⟩⟩,⟨⟨Z702,(R (R (R Z4859 u38 38) u100 100) u102 102),Z702,Z702⟩,⟨(R u103 Z2065 103),Z5413,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2891,(R (R Z6913 u18 18) u82 82),Z2891,Z2891⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4120 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1070,(R (R Z5019 u76 76) u100 100),Z1070,Z1070⟩,⟨(R Z2342 u111 111),(R (R (R Z5759 u38 38) u100 100) u102 102),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3152 127),(R (R Z7201 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z276,(R (R Z4480 u38 38) u102 102),Z276,Z276⟩,⟨(R u92 Z1371 92),(R (R Z5158 u38 38) u102 102),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2542 49),Z6095,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R Z7532 u88 88),Z3399,Z3399⟩⟩,⟨⟨Z481,Z4761,Z481,Z481⟩,⟨Z1789,(R Z5317 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2744 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3656⟩,⟨⟨(R u15 Z734 15),Z4888,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2130,Z5451,Z2130,Z2130⟩,⟨(R u113 Z2952 113),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4214 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,(R Z5055 u76 76),Z1129,Z1129⟩,⟨(R Z2369 u38 38),(R (R Z5799 u38 38) u102 102),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3203 u30 30),(R (R Z7225 u18 18) u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z4586 u100 100),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨(R u94 Z1478 94),Z5192,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2609 49),(R (R Z6223 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z7630,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z557 79),Z4786,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1871,Z5350,Z1871,Z1871⟩,⟨(R Z2802 u102 102),(R Z6805 u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2157 u44 44),Z5505,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2994,(R Z7091 u88 88),Z2994,Z2994⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z161,Z4268,Z161,Z161⟩,⟨Z1186,Z5081,Z1186,Z1186⟩,⟨(R Z2399 u102 102),(R (R Z5815 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3237 63),(R (R Z7271 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z377,Z4676,Z377,Z377⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5219,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨Z2664,Z6563,Z2664,Z2664⟩,⟨Z3547,Z7778,Z3547,Z3547⟩⟩,⟨⟨(R u79 Z647 79),Z4826,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u103 Z2022 103),(R (R Z5383 u38 38) u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2860,Z6871,Z2860,Z2860⟩,Z3761⟩,⟨⟨Z951,(R Z4936 u76 76),Z951,Z951⟩,⟨(R Z2214 u44 44),(R (R Z5624 u38 38) u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),Z7156,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4094 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z4990 u76 76),Z1023,Z1023⟩,⟨Z2300,Z5695,Z2300,Z2300⟩,⟨(R u92 Z3106 92),(R (R Z7186 u18 18) u82 82),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z237 65),Z4364,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1298 26),Z5126,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2529 113),Z6007,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,Z7359,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1737 u38 38),(R (R Z5284 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z6738,Z2700,Z2700⟩,Z3635⟩,⟨⟨(R u94 Z707 94),(R Z4865 u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2083,Z5417,Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6949 u88 88),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4132,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1075,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1075,Z1075⟩,⟨(R Z2347 u111 111),(R Z5772 u100 100),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3164 127),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z287,Z4508,Z287,Z287⟩,⟨Z1387,(R (R Z5162 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u49 Z2547 49),Z6139,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7548 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4768,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1815 u100 100),Z5323,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2774 u38 38),(R (R Z6760 u18 18) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3665⟩,⟨⟨(R u15 Z741 15),Z4898,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2135,(R Z5466 u100 100),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R (R Z7046 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4236,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5060,Z1142,Z1142⟩,⟨Z2375,(R (R Z5803 u38 38) u102 102),Z2375,Z2375⟩,⟨Z3211,(R (R Z7253 u18 18) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4596 u38 38) u102 102),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R u94 Z1482 94),(R Z5198 u100 100),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2623 113),Z6339,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7738,Z3505,Z3505⟩⟩,⟨⟨(R Z587 u44 44),Z4795,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1896 u38 38),Z5356,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2806,Z6844,Z2806,Z2806⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4918 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2166 108),(R (R Z5589 u38 38) u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3008,Z7104,Z3008,Z3008⟩,Z3982⟩⟩,⟨⟨⟨Z179,Z4286,Z179,Z179⟩,⟨Z1194,Z5087,Z1194,Z1194⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5850,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z7276 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z383,Z4708,Z383,Z383⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5238 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2669,Z6591,Z2669,Z2669⟩,⟨Z3569,Z7784,Z3569,Z3569⟩⟩,⟨⟨(R u79 Z658 79),Z4832,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z5387 u38 38) u102 102),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2872,Z6883,Z2872,Z2872⟩,Z3765⟩,⟨⟨Z964,(R (R (R Z4943 u38 38) u76 76) u102 102),Z964,Z964⟩,⟨(R u108 Z2223 108),Z5648,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3057 127),Z7161,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4056 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,(R Z4953 u76 76),Z970,Z970⟩,⟨(R u108 Z2269 108),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3071,Z7171,Z3071,Z3071⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4300,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1205,Z5095,Z1205,Z1205⟩,⟨Z2478,Z5865,Z2478,Z2478⟩,⟨(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R Z7282 u18 18) u82 82),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4718,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5271 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,Z6623,Z2680,Z2680⟩,⟨Z3578,Z7827,Z3578,Z3578⟩⟩,⟨⟨Z680,(R Z4839 u100 100),Z680,Z680⟩,⟨Z2049,Z5400,Z2049,Z2049⟩,⟨Z2880,(R (R (R Z6903 u18 18) u82 82) u88 88),Z2880,Z2880⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4106 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,(R Z5001 u76 76),Z1048,Z1048⟩,⟨Z2329,Z5706,Z2329,Z2329⟩,⟨(R u108 (R u92 Z3117 92) 108),(R (R Z7193 u18 18) u82 82),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨Z261,Z4448,Z261,Z261⟩,⟨Z1356,Z5137,Z1356,Z1356⟩,⟨(R u113 Z2534 113),(R (R Z6035 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7522 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z455,Z4751,Z455,Z455⟩,⟨(R Z1762 u100 100),Z5303,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),Z6745,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3644⟩,⟨⟨(R Z719 u80 80),(R (R Z4871 u38 38) u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2109,Z5437,Z2109,Z2109⟩,⟨(R u49 Z2921 49),(R Z6957 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4164,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1092,(R Z5040 u76 76),Z1092,Z1092⟩,⟨Z2354,(R Z5785 u100 100),Z2354,Z2354⟩,⟨Z3185,(R (R (R Z7213 u18 18) u82 82) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R Z298 u102 102),(R Z4568 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5180,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R u113 Z2572 113),(R (R (R Z6177 u18 18) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R Z7555 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z518 15),Z4777,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1825,(R Z5342 u100 100),Z1825,Z1825⟩,⟨Z2781,(R Z6796 u88 88),Z2781,Z2781⟩,Z3690⟩,⟨⟨(R u15 Z759 15),Z4903,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2144,(R (R Z5474 u38 38) u102 102),Z2144,Z2144⟩,⟨Z2977,(R (R Z7052 u18 18) u82 82),Z2977,Z2977⟩,Z3880⟩⟩,⟨⟨⟨Z141,Z4246,Z141,Z141⟩,⟨Z1174,Z5070,Z1174,Z1174⟩,⟨Z2384,(R (R Z5808 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u94 Z3222 94),(R (R Z7262 u18 18) u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z365,(R (R Z4606 u38 38) u102 102),Z365,Z365⟩,⟨(R Z1499 u95 95),Z5205,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2635 113),(R Z6391 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,Z7756,Z3519,Z3519⟩⟩,⟨⟨Z618,Z4801,Z618,Z618⟩,⟨(R u103 Z2006 103),Z5361,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u127 Z2841 127),Z6853,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3743⟩,⟨⟨Z926,(R Z4924 u76 76),Z926,Z926⟩,⟨(R u108 Z2175 108),(R Z5615 u100 100),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3016 u90 90),Z7134,(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4070 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z4962 u76 76),Z989,Z989⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z5670 u100 100),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7175 u18 18) u82 82),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z213 1),Z4310,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1236 26),Z5099,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u49 Z2510 49),Z5871,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R (R Z7290 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4733 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2691,Z6691,Z2691,Z2691⟩,⟨Z3593,Z7841,Z3593,Z3593⟩⟩,⟨⟨(R Z695 u30 30),Z4846,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z2054 u38 38) u39 39),Z5406,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2885,(R (R Z6909 u18 18) u82 82),Z2885,Z2885⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4114 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1057,(R (R Z5016 u76 76) u100 100),Z1057,Z1057⟩,⟨Z2339,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2339,Z2339⟩,⟨(R u63 Z3128 63),(R (R Z7198 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z272 u38 38),Z4464,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1366 u28 28),(R Z5154 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2538 113),Z6079,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,(R Z7528 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z472,Z4756,Z472,Z472⟩,⟨(R Z1786 u39 39),Z5311,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2738 113),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩,⟨⟨(R u15 Z730 15),(R (R Z4875 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2115,Z5442,Z2115,Z2115⟩,⟨(R u113 Z2943 113),Z7033,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4192,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1112,(R Z5052 u76 76),Z1112,Z1112⟩,⟨Z2361,(R (R Z5796 u38 38) u102 102),Z2361,Z2361⟩,⟨(R Z3200 u30 30),(R (R Z7219 u18 18) u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4578 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1469 u30 30),Z5189,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2594,(R (R Z6203 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3460,(R Z7564 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z551 79),Z4782,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1834,Z5347,Z1834,Z1834⟩,⟨Z2794,(R Z6802 u88 88),Z2794,Z2794⟩,Z3699⟩,⟨⟨(R u15 Z765 15),(R Z4908 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2154,(R (R Z5479 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u26 Z2984 26),(R Z7086 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3885⟩⟩,⟨⟨⟨Z158,Z4262,Z158,Z158⟩,⟨(R (R Z1180 u88 88) u95 95),Z5076,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2395 u102 102),(R (R Z5812 u38 38) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3233 63),(R (R Z7268 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z374,(R (R Z4616 u38 38) u102 102),Z374,Z374⟩,⟨(R u94 Z1534 94),(R Z5212 u100 100),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2652,Z6547,Z2652,Z2652⟩,⟨Z3530,Z7765,Z3530,Z3530⟩⟩,⟨⟨(R u15 Z634 15),Z4810,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u103 Z2015 103),(R Z5379 u100 100),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u127 Z2850 127),Z6866,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3758⟩,⟨⟨Z948,(R Z4930 u76 76),Z948,Z948⟩,⟨Z2187,(R (R Z5621 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u63 Z3025 63),Z7142,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4084 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,(R (R Z4981 u76 76) u100 100),Z1006,Z1006⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5678 u38 38) u102 102),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3100 108),(R (R Z7181 u18 18) u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z227 65),Z4344,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),(R (R Z5118 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R Z7318 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z437 65),(R Z4738 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1734 u38 38),(R (R Z5281 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2697 u100 100),Z6727,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3620,Z7852,Z3620,Z3620⟩⟩,⟨⟨(R u94 Z703 94),(R Z4861 u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u103 Z2066 103),Z5414,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2897,(R (R Z6914 u18 18) u82 82),Z2897,Z2897⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4124,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1071,(R (R Z5020 u76 76) u100 100),Z1071,Z1071⟩,⟨(R Z2343 u111 111),(R (R (R Z5760 u38 38) u100 100) u102 102),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 Z3153 127),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z281,Z4496,Z281,Z281⟩,⟨(R u92 Z1375 92),(R (R Z5159 u38 38) u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2543 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R Z7535 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z492,Z4765,Z492,Z492⟩,⟨(R Z1791 u39 39),(R (R Z5318 u38 38) u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2745 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3658⟩,⟨⟨(R u15 Z735 15),Z4891,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2131,Z5452,Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4216 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1130,(R Z5056 u76 76),Z1130,Z1130⟩,⟨(R Z2370 u38 38),(R (R Z5800 u38 38) u102 102),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3208,(R (R Z7226 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z340 79),(R Z4588 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1479 94),Z5193,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2610 49),(R (R Z6227 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7734,Z3498,Z3498⟩⟩,⟨⟨(R Z562 u76 76),(R Z4789 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1892 u38 38) u39 39),Z5351,(R (R Z1892 u38 38) u39 39),(R (R Z1892 u38 38) u39 39)⟩,⟨(R Z2803 u102 102),Z6839,(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4915 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z2163 108),Z5506,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2997,(R Z7092 u88 88),Z2997,Z2997⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4274 u100 100),Z164,Z164⟩,⟨Z1188,Z5084,Z1188,Z1188⟩,⟨(R Z2400 u102 102),(R (R Z5816 u38 38) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3238 63),(R (R Z7272 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z378,Z4680,Z378,Z378⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5220,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2665,Z6571,Z2665,Z2665⟩,⟨Z3563,Z7779,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z648 79),(R Z4828 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5384 u38 38) u102 102),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2866,Z6873,Z2866,Z2866⟩,Z3762⟩,⟨⟨Z952,(R Z4937 u76 76),Z952,Z952⟩,⟨(R u108 Z2217 108),Z5635,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),Z7157,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4096 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1025,(R (R Z4992 u76 76) u100 100),Z1025,Z1025⟩,⟨Z2318,Z5702,Z2318,Z2318⟩,⟨(R u108 (R u92 Z3107 92) 108),(R (R Z7187 u18 18) u82 82),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4430 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R Z5128 u100 100),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30)⟩,⟨(R u113 Z2530 113),Z6015,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7367,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z447 65),(R Z4744 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1758,Z5296,Z1758,Z1758⟩,⟨(R u49 Z2705 49),Z6739,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3637⟩,⟨⟨(R u94 Z714 94),(R Z4866 u100 100),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2084,Z5431,Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u128 128),(R Z6950 u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4150 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R (R Z5025 u38 38) u76 76) u102 102),Z1076,Z1076⟩,⟨Z2348,(R Z5773 u100 100),Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R (R (R Z7208 u18 18) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z294,(R (R (R Z4554 u38 38) u100 100) u102 102),Z294,Z294⟩,⟨(R Z1393 u95 95),(R (R Z5163 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2549 49),Z6147,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,(R Z7549 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4769,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1819,Z5324,Z1819,Z1819⟩,⟨(R Z2776 u38 38),(R (R Z6761 u18 18) u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3666⟩,⟨⟨(R u79 Z747 79),Z4899,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2136,(R Z5468 u100 100),Z2136,Z2136⟩,⟨Z2961,(R (R Z7047 u18 18) u82 82),Z2961,Z2961⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4238,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1153,(R Z5063 u100 100),Z1153,Z1153⟩,⟨Z2377,(R (R Z5804 u38 38) u102 102),Z2377,Z2377⟩,⟨(R u94 Z3212 94),(R (R Z7254 u18 18) u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4600 u38 38) u102 102),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u94 Z1483 94),(R (R Z5199 u38 38) u102 102),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2624 113),(R Z6367 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,Z7740,Z3506,Z3506⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4796,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u103 Z1911 103),Z5357,(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u63 Z2815 63),Z6845,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3722⟩,⟨⟨Z917,(R Z4919 u76 76),Z917,Z917⟩,⟨Z2167,Z5595,Z2167,Z2167⟩,⟨Z3012,Z7128,Z3012,Z3012⟩,Z3984⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4288,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1195,Z5089,Z1195,Z1195⟩,⟨Z2454,Z5851,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R (R Z7277 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z386,Z4710,Z386,Z386⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5248 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2670,Z6595,Z2670,Z2670⟩,⟨Z3572,Z7793,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z659 79),Z4834,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5388 u38 38) u102 102),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2874,(R (R Z6884 u18 18) u82 82),Z2874,Z2874⟩,Z3767⟩,⟨⟨Z965,(R Z4948 u76 76),Z965,Z965⟩,⟨(R u108 Z2224 108),Z5649,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4058 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z976,(R Z4954 u76 76),Z976,Z976⟩,⟨(R u108 Z2271 108),(R Z5665 u100 100),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3073,Z7172,Z3073,Z3073⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4302,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1206 u32 32),Z5096,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2479 u44 44),Z5866,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3265 63),(R (R Z7287 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4722,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5273 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,Z6659,Z2684,Z2684⟩,⟨Z3579,Z7831,Z3579,Z3579⟩⟩,⟨⟨Z689,(R (R Z4840 u38 38) u102 102),Z689,Z689⟩,⟨Z2050,Z5401,Z2050,Z2050⟩,⟨Z2881,(R (R Z6904 u18 18) u82 82),Z2881,Z2881⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4108 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z1051,Z1051⟩,⟨Z2330,Z5707,Z2330,Z2330⟩,⟨Z3124,(R (R Z7194 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨Z264,Z4456,Z264,Z264⟩,⟨(R Z1362 u28 28),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2535 113),(R Z6047 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z7524 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z459,Z4752,Z459,Z459⟩,⟨(R Z1763 u102 102),Z5307,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),Z6747,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3645⟩,⟨⟨(R u15 Z726 15),(R (R Z4872 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2110,Z5439,Z2110,Z2110⟩,⟨(R u49 Z2927 49),(R Z6958 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3859⟩⟩,⟨⟨⟨Z88,Z4176,Z88,Z88⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5047 u76 76),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2355,(R Z5786 u100 100),Z2355,Z2355⟩,⟨Z3194,(R (R (R Z7214 u18 18) u82 82) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R Z299 u102 102),(R Z4572 u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),Z5184,(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨(R u113 Z2573 113),(R (R (R Z6179 u18 18) u82 82) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3454,(R Z7556 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z519 15),Z4778,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1828,(R (R Z5343 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2783,(R Z6797 u88 88),Z2783,Z2783⟩,Z3691⟩,⟨⟨(R u15 Z760 15),(R Z4904 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2145,(R (R Z5475 u38 38) u102 102),Z2145,Z2145⟩,⟨(R u26 Z2978 26),(R Z7068 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3881⟩⟩,⟨⟨⟨Z146,Z4250,Z146,Z146⟩,⟨(R (R Z1176 u88 88) u95 95),Z5071,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2386,(R (R Z5809 u38 38) u102 102),Z2386,Z2386⟩,⟨(R u94 Z3223 94),(R (R Z7263 u18 18) u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z366,(R (R Z4608 u38 38) u102 102),Z366,Z366⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5206,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2636 113),Z6447,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,Z7758,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z619 15),(R Z4803 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u103 Z2009 103),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u127 (R u103 Z2846 103) 127),Z6855,(R u127 (R u103 Z2846 103) 127),(R u127 (R u103 Z2846 103) 127)⟩,Z3745⟩,⟨⟨Z938,(R Z4925 u76 76),Z938,Z938⟩,⟨(R u108 Z2176 108),(R Z5616 u100 100),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3017 u90 90),Z7136,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4010 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4072 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z4963 u76 76),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z5671 u100 100),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z7178 u18 18) u82 82),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4332 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1274,Z5100,Z1274,Z1274⟩,⟨(R u49 Z2518 49),Z5872,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4734 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5278 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2694 u100 100),Z6695,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3595,Z7849,Z3595,Z3595⟩⟩,⟨⟨(R Z696 u30 30),Z4847,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z2055 u39 39),Z5410,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2886,(R (R Z6910 u18 18) u82 82),Z2886,Z2886⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4116 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1063,(R (R Z5017 u76 76) u100 100),Z1063,Z1063⟩,⟨Z2340,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2340,Z2340⟩,⟨(R u63 Z3140 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4474 u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u92 Z1369 92),(R Z5155 u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u113 Z2540 113),Z6087,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,(R Z7529 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u26 Z475 26),(R Z4758 u100 100),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1787 u39 39),Z5312,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2739 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3652⟩,⟨⟨(R u15 Z731 15),Z4886,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2121,(R (R Z5445 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4202,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1122 94),(R Z5053 u76 76),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2364,(R (R Z5797 u38 38) u102 102),Z2364,Z2364⟩,⟨(R Z3201 u30 30),(R (R Z7220 u18 18) u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4582 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1470 u30 30),Z5190,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z6211 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R Z7565 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z555 79),Z4783,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1837,Z5348,Z1837,Z1837⟩,⟨(R Z2800 u102 102),(R Z6803 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3701⟩,⟨⟨(R u15 Z767 15),(R Z4909 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2155,(R (R Z5480 u38 38) u102 102),Z2155,Z2155⟩,⟨Z2986,(R Z7087 u88 88),Z2986,Z2986⟩,Z3886⟩⟩,⟨⟨⟨Z159,Z4264,Z159,Z159⟩,⟨Z1183,(R Z5078 u100 100),Z1183,Z1183⟩,⟨(R Z2396 u102 102),(R (R Z5813 u38 38) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3234 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z375,(R (R Z4620 u38 38) u102 102),Z375,Z375⟩,⟨(R u94 Z1535 94),(R (R Z5213 u38 38) u102 102),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2655,Z6555,Z2655,Z2655⟩,⟨Z3536,Z7767,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z645 79),Z4811,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u103 Z2016 103),(R Z5380 u100 100),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 (R u103 Z2852 103) 127),Z6868,(R u127 (R u103 Z2852 103) 127),(R u127 (R u103 Z2852 103) 127)⟩,Z3759⟩,⟨⟨Z949,(R Z4933 u76 76),Z949,Z949⟩,⟨Z2189,(R (R Z5622 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7152,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1016 92),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z5679 u38 38) u102 102),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u92 Z3101 92),(R (R Z7184 u18 18) u82 82),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z232 65),Z4348,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),Z5123,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2527 113),Z5991,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7319 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),(R Z4739 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1735 u38 38),(R (R Z5282 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2698 u100 100),(R (R Z6731 u18 18) u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3632⟩,⟨⟨(R u94 Z705 94),(R Z4863 u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2076,Z5415,Z2076,Z2076⟩,⟨(R Z2906 u128 128),(R (R Z6915 u18 18) u82 82),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4126,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1072,Z1072⟩,⟨(R Z2344 u111 111),(R Z5769 u100 100),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 Z3154 127),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z284,Z4500,Z284,Z284⟩,⟨(R u92 Z1376 92),(R (R Z5160 u38 38) u102 102),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2544 49),Z6131,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R Z7536 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4766,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u103 Z1808 103),Z5320,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2753,(R (R Z6757 u18 18) u82 82),Z2753,Z2753⟩,Z3661⟩,⟨⟨(R u15 Z736 15),Z4892,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2133,Z5453,Z2133,Z2133⟩,⟨(R u113 Z2955 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4218 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z5057,Z1133,Z1133⟩,⟨(R Z2373 u38 38),(R (R Z5801 u38 38) u102 102),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3209,(R (R Z7248 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4593 u38 38) u102 102),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u94 Z1480 94),Z5195,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2621 113),(R (R Z6231 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7735,Z3500,Z3500⟩⟩,⟨⟨Z576,(R (R Z4790 u38 38) u102 102),Z576,Z576⟩,⟨(R (R Z1893 u38 38) u39 39),(R Z5353 u100 100),(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R Z2804 u102 102),Z6841,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3713⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4916 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z2164 108),Z5507,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3002,(R Z7093 u88 88),Z3002,Z3002⟩,Z3978⟩⟩,⟨⟨⟨Z165,(R Z4276 u100 100),Z165,Z165⟩,⟨Z1189,Z5085,Z1189,Z1189⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5843,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7274 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z379,Z4696,Z379,Z379⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5221,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2666,Z6579,Z2666,Z2666⟩,⟨Z3564,Z7781,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4829 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z5385 u38 38) u102 102),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2870,Z6880,Z2870,Z2870⟩,Z3763⟩,⟨⟨Z960,(R Z4939 u76 76),Z960,Z960⟩,⟨(R u108 Z2218 108),Z5642,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),Z7159,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4098 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1027,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1027,Z1027⟩,⟨Z2326,Z5703,Z2326,Z2326⟩,⟨(R u108 Z3111 108),(R (R (R Z7188 u18 18) u82 82) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4434 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R Z5129 u38 38) u102 102),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨(R u113 Z2531 113),Z6019,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z7408 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z449 65),(R Z4748 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5297,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2706 49),Z6741,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3639⟩,⟨⟨Z715,(R Z4867 u100 100),Z715,Z715⟩,⟨Z2104,(R Z5433 u100 100),Z2104,Z2104⟩,⟨(R (R Z2911 u88 88) u128 128),(R Z6952 u88 88),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4152 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1079,Z1079⟩,⟨Z2349,(R Z5779 u100 100),Z2349,Z2349⟩,⟨(R u127 Z3166 127),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z5164 u38 38) u102 102),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R u113 Z2568 113),Z6155,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,(R Z7550 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R Z510 u90 90),Z4771,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1821,Z5325,Z1821,Z1821⟩,⟨(R Z2777 u38 38),(R (R Z6762 u18 18) u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3668⟩,⟨⟨(R u79 Z748 79),Z4900,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2141,(R Z5469 u100 100),Z2141,Z2141⟩,⟨Z2965,(R (R Z7049 u18 18) u82 82),Z2965,Z2965⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4240,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5064 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2378,(R (R Z5805 u38 38) u102 102),Z2378,Z2378⟩,⟨(R u94 Z3213 94),(R (R Z7255 u18 18) u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z353,(R (R Z4601 u38 38) u102 102),Z353,Z353⟩,⟨Z1490,Z5201,Z1490,Z1490⟩,⟨(R u113 Z2632 113),(R Z6371 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,Z7751,Z3510,Z3510⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4797,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u103 Z1912 103),Z5358,(R u103 Z1912 103),(R u103 Z1912 103)⟩,⟨(R u127 Z2834 127),Z6847,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3733⟩,⟨⟨Z922,(R Z4920 u76 76),Z922,Z922⟩,⟨Z2169,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2169,Z2169⟩,⟨(R Z3013 u90 90),Z7130,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3986⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4292,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1198,Z5090,Z1198,Z1198⟩,⟨(R Z2475 u44 44),Z5853,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z7279 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z392,Z4712,Z392,Z392⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5249 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2671,Z6607,Z2671,Z2671⟩,⟨Z3574,Z7795,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z660 79),Z4835,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2030,(R (R Z5389 u38 38) u102 102),Z2030,Z2030⟩,⟨Z2875,(R Z6887 u88 88),Z2875,Z2875⟩,Z3773⟩,⟨⟨Z966,(R Z4949 u76 76),Z966,Z966⟩,⟨(R u108 Z2225 108),Z5650,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3062 127),Z7167,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4050 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31110 ok31110)
