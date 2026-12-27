import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s25361 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309933) (lf 90117) (lf 90117)) (node (lf 8486322024707362447522) (lf 8264979093723850162192) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772377291) (lf 846758100181942292) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 846766895805202468) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 1008892084880695324) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 6715398561528040243240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 133605092909203) (lf 6936642379230459625480) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 7305739413381651562546) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 963877534318641198) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 1116987273641361452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 138003407855819) (lf 6789140486433576091660) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067553) (lf 108857557303364) (lf 8658067553) (lf 8658067553))) (node (node (lf 85837127663781805736280084) (lf 981902379597906006) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 1117009263874179124) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892515) (lf 7674674278363839266836) (lf 1892515) (lf 1892515)) (lf 3506487))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 6346436651858344083484) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929465358) (lf 91265841004582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 925805) (lf 909817290588504100) (lf 925805) (lf 925805))) (node (node (lf 86321394720907) (lf 837761900606865448) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 1134999473396023336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 6567788562548890320904) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615731) (lf 1098976173398458418) (lf 8389615731) (lf 8389615731))) (node (node (lf 14295408787) (lf 119859854393396) (lf 14295408787) (lf 14295408787)) (node (lf 1107986125593821334) (lf 8043735273822407524396) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12839492374438441861204) (lf 828739304498331660) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3252619) (lf 990900775847395398) (lf 3252619) (lf 3252619))) (node (node (lf 990895282651873420) (lf 1135039060579942512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 8855392020763685584954) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 7453376399873705295892) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 10000343173) (lf 878296495001272336) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 8855211860285916020764) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750412305) (lf 6376063044) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 828753596807315494) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 783720904101576748) (lf 3154255887) (lf 3154255887)) (node (lf 63225878470707) (lf 7896161319033439420456) (lf 63225878470707) (lf 63225878470707)) (node (lf 120960574963860) (lf 801715507710803976) (lf 120960574963860) (lf 120960574963860)) (node (lf 68726792364093) (lf 101160975892536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 981891933365026870) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 954858784151732270) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 76973062422540) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3391773)) (node (node (lf 1335331) (lf 9150341744470226436112) (lf 1335331) (lf 1335331)) (node (lf 963883583311200390) (lf 9298167932724164952142) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 991335) (lf 747687702660694052) (lf 991335) (lf 991335)) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 1080971122617221136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 8855446047466539712540) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 115455096979538) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863572) (lf 891806189405896746) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5435957261) (lf 1008900885470511148) (lf 5435957261) (lf 5435957261)) (node (lf 64325524299827) (lf 9298239969427482083368) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401685) (lf 1098953083654275080) (lf 5973401685) (lf 5973401685)) (node (lf 1007735) (lf 945859281344299068) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 954876383787122766) (lf 6107389979) (lf 6107389979)) (node (lf 1126002723126591642) (lf 8265123225404600696878) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752589668572) (lf 747678907909849108) (lf 140752589668572) (lf 140752589668572)) (lf 3162411)) (node (node (lf 125905692598437) (lf 6862972500923845558288) (lf 125905692598437) (lf 125905692598437)) (node (lf 565257) (lf 9298276037806919712880) (lf 565257) (lf 565257)) (node (lf 16846250155) (lf 801730898189238308) (lf 16846250155) (lf 16846250155)) (lf 3318163)))) (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 8265096187314162008080) (lf 1384489) (lf 1384489)) (node (lf 14832771275) (lf 936830092729516052) (lf 14832771275) (lf 14832771275)) (node (lf 16175194347) (lf 891802890871013412) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 1116999920441557020) (lf 11476787339) (lf 11476787339)) (node (lf 103365704188044) (lf 8264925063722461151272) (lf 103365704188044) (lf 103365704188044)) (node (lf 8929206032956583854226) (lf 6125057697579801018376) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528305946681) (lf 828760195219259442) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161207443) (lf 1080959579020197934) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258007) (lf 8264961094718503436332) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675162) (lf 7674584201973245181964) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050865) (lf 114355115524164) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 1117010368419266646) (lf 86322065875085) (lf 86322065875085)) (node (lf 1135011022429847708) (lf 1080987063388209204) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1990851) (lf 7305757411287486660628) (lf 1990851) (lf 1990851)) (lf 3326265))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 6862945485923151052828) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405666967751) (lf 101161445654584) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175186128) (lf 945846087607533604) (lf 16175186128) (lf 16175186128))) (node (node (lf 10537246859) (lf 963877533915988008) (lf 10537246859) (lf 10537246859)) (node (lf 3154452497) (lf 9150404808059149271080) (lf 3154452497) (lf 3154452497)) (node (lf 64327403610181) (lf 7674593206973476683784) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332443) (lf 9002947954557074407474) (lf 8255332443) (lf 8255332443))) (node (node (lf 954848892909928580) (lf 131948912074804) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136297) (lf 9298113870836938735660) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218715) (lf 846753703007846412) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326211) (lf 9002956974950468698186) (lf 3326211) (lf 3326211))) (node (node (lf 778273) (lf 6420169578360718196752) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 9150666026733141884986) (lf 1728707) (lf 1728707)) (node (lf 16376438948) (lf 909808494495481876) (lf 16376438948) (lf 16376438948)) (lf 3244363))) (node (node (node (lf 11074183301) (lf 878301992559493136) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649227) (lf 8855220867485170778140) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965201) (lf 134148203995204) (lf 7583965201) (lf 7583965201)) (node (lf 68727329415221) (lf 1098969576328691750) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956871) (lf 819749701120606252) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 9298113868637915480104) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 828737104132898824) (lf 1761367) (lf 1761367)) (node (lf 114852675792886373586534460) (lf 891813887195267128) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12416360585) (lf 1116999922186387510) (lf 12416360585) (lf 12416360585)) (node (lf 94905178124558541550665770) (lf 7822239238048180518958) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 6567779561946705330196) (lf 778319) (lf 778319)) (lf 3359007)) (node (node (lf 417827) (lf 6715389541134645952528) (lf 417827) (lf 417827)) (node (lf 5436399685) (lf 8855446078252865290324) (lf 5436399685) (lf 5436399685)) (node (lf 8121098281) (lf 747687705345048612) (lf 8121098281) (lf 8121098281)) (lf 3490133))) (node (node (node (lf 9740061023700435124228) (lf 1135014318145765392) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7315234853) (lf 774711498374479912) (lf 7315234853) (lf 7315234853)) (node (lf 50033483997203) (lf 134148203995224) (lf 50033483997203) (lf 50033483997203)) (node (lf 2023543) (lf 1098971775351947306) (lf 2023543) (lf 2023543))) (node (node (lf 114908697059469) (lf 1080958476085649452) (lf 114908697059469) (lf 114908697059469)) (node (lf 33538930286629) (lf 6862972516317008347180) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901719) (lf 9002902895471056437256) (lf 8120901719) (lf 8120901719)) (node (lf 2105595) (lf 891816086218522684) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1080977171206242382) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 9150666020136072118318) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 765693307761541140) (lf 942181) (lf 942181)) (lf 3359023)) (node (node (lf 1026913085091496068) (lf 8855220860888101011472) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 729097) (lf 122604674023432) (lf 729097) (lf 729097)) (node (lf 68726792478765) (lf 801730899531415588) (lf 68726792478765) (lf 68726792478765)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 8855401004873196158992) (lf 2751782921) (lf 2751782921)) (node (lf 14765654218) (lf 81371108990996) (lf 14765654218) (lf 14765654218)) (node (lf 16040943823) (lf 990882084149559332) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 774711499381112872) (lf 13624500363) (lf 13624500363)) (node (lf 91277957943849737030778894) (lf 819747494782468136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369477) (lf 6936714436824497684488) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956283577) (lf 846774592386596914) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 7822257251347178405932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 747674509863337996) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018081) (lf 120952453791812) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230797) (lf 1135026965952036954) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248526521) (lf 1135039055815114804) (lf 17248526521) (lf 17248526521)) (node (lf 1876069) (lf 8117414150532183326740) (lf 1876069) (lf 1876069)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 89619861889040) (lf 4630585349) (lf 4630585349)) (node (lf 101166412513444) (lf 9150341751067296202780) (lf 101166412513444) (lf 101166412513444)) (node (lf 8781650092566125297806) (lf 103360469073980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 990882084149723172) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940485) (lf 1080956280485314600) (lf 9731940485) (lf 9731940485)) (node (lf 7583670313) (lf 8264979106917989695528) (lf 7583670313) (lf 7583670313)) (node (lf 51132995510293) (lf 9002758780282980319240) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315739) (lf 990889781804892210) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237139) (lf 136347495456820) (lf 1237139) (lf 1237139)) (node (lf 12416639145) (lf 8265123224305089069100) (lf 12416639145) (lf 12416639145)) (node (lf 14832853149) (lf 1098955282677530636) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 1098993765584666706) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572614215221262) (lf 756683905725431824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 9298113889528636407886) (lf 5839118407) (lf 5839118407)) (node (lf 7986798663) (lf 9002956945263654748180) (lf 7986798663) (lf 7986798663)) (lf 3359055))) (node (node (node (lf 10134560903) (lf 927848735286345744) (lf 10134560903) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 8264979100320919928860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448465) (lf 936859779543466058) (lf 14027448465) (lf 14027448465)) (node (lf 68727329300533) (lf 6789203553321033809962) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892706443) (lf 927836092177694764) (lf 13892706443) (lf 13892706443)) (node (lf 1089971177395601554) (lf 9298122875837170237480) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164807) (lf 7305757404690416893960) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664395965) (lf 945857082723811384) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12349259912) (lf 963877535123947578) (lf 12349259912) (lf 12349259912)) (node (lf 103916399648923) (lf 8264979110216524578862) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 7305649324896429572116) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 1466531) (lf 7895981161854204739600) (lf 1466531) (lf 1466531)) (node (lf 663623) (lf 9298239993616737894484) (lf 663623) (lf 663623)) (node (lf 1925227) (lf 6936741473815424745508) (lf 1925227) (lf 1925227)) (lf 3391835))) (node (node (node (lf 9731907717) (lf 878296495806578716) (lf 9731907717) (lf 9731907717)) (node (lf 33538124849165) (lf 7822194198753371848744) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 6936606350433440595976) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798647) (lf 936842188229836842) (lf 7986798647) (lf 7986798647))) (node (node (lf 114358941237388) (lf 1135001675037114412) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864357) (lf 9150368781461153497132) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120967257) (lf 1098953083654602760) (lf 8120967257) (lf 8120967257)) (node (lf 2056439) (lf 909830486070214716) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 963886881576763476) (lf 14698111115) (lf 14698111115)) (node (lf 33538661785629) (lf 1008908577555300404) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 801722102096216084) (lf 1892581) (lf 1892581)) (lf 3162419)) (node (node (lf 88859811084653856798556166) (lf 1008885487811067920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979607051) (lf 76972189843468) (lf 58829979607051) (lf 58829979607051)) (node (lf 110016824881924623630630956) (lf 828752495953510436) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 9298167898639304491024) (lf 3825541157) (lf 3825541157)) (node (lf 14765654156) (lf 90166329540644) (lf 14765654156) (lf 14765654156)) (node (lf 8855513644349823500462) (lf 7674737337554715590692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652990688889487364) (lf 92369915904040) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218677297294) (lf 963862685005807656) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327672045651) (lf 738665111585325064) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905708437688) (lf 945853783786160178) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 46732801187861) (lf 113262784528436) (lf 46732801187861) (lf 46732801187861)) (node (lf 828762948696850582) (lf 7822347323339725979692) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725987057749) (lf 6789203536828359393292) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105569) (lf 909835982286176326) (lf 2105569) (lf 2105569))) (node (node (lf 121508719730829) (lf 1135030264486920288) (lf 121508719730829) (lf 121508719730829)) (node (lf 2097340) (lf 8855446061760190873654) (lf 2097340) (lf 2097340)) (node (lf 827429) (lf 945837291111743508) (lf 827429) (lf 827429)) (lf 3178821))) (node (node (node (lf 2483200005) (lf 878287698908119056) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 6510223439) (lf 122608834625604) (lf 6510223439) (lf 6510223439)) (node (lf 16443662515) (lf 1098968476817391652) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 1116985074618228776) (lf 10537246853) (lf 10537246853)) (node (lf 1369155862459154472) (lf 8265069178910537269288) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 121510330785941) (lf 765686710691774472) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298289549712696230074) (lf 891813885987291192) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159251) (lf 878304194132918326) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 9298167914032467279916) (lf 16711622839) (lf 16711622839)) (node (lf 15101304989) (lf 936825695555420172) (lf 15101304989) (lf 15101304989)) (lf 3227925)) (node (node (lf 122056126677134) (lf 7822176171160722800656) (lf 122056126677134) (lf 122056126677134)) (node (lf 5839052807) (lf 8265123242996786741326) (lf 5839052807) (lf 5839052807)) (node (lf 16577781927) (lf 1098959680724369428) (lf 16577781927) (lf 16577781927)) (lf 3490127))) (node (node (node (lf 13355835527) (lf 981891930814890000) (lf 13355835527) (lf 13355835527)) (node (lf 4094009387) (lf 8265096193911231774748) (lf 4094009387) (lf 4094009387)) (node (lf 15101206673) (lf 111057922941002) (lf 15101206673) (lf 15101206673)) (node (lf 139104933028053) (lf 828755795830571050) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7600842263877932630150) (lf 963864889196724268) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579221) (lf 8855446054063609479208) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 891787497708224520) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606779068) (lf 1098979471933505592) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1946378251) (lf 1080971125435793466) (lf 1946378251) (lf 1946378251)) (node (lf 846779546229620890) (lf 8855392014166615818286) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 106390194929471084095537184) (lf 8117306064141126238228) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3260709)) (node (node (lf 88255274414894044227608610) (lf 9150359758868735950864) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5973352517) (lf 9150593986731289870426) (lf 5973352517) (lf 5973352517)) (node (lf 7449960523) (lf 765702102512386084) (lf 7449960523) (lf 7449960523)) (lf 3195229))) (node (node (node (lf 1138699) (lf 927848736091652124) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 8855211866882985787432) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605092925651) (lf 630578721870413832) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 1098971775352111146) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 837765199141748782) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 927836086473228332) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 7748299120674179547148) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058960071049438) (lf 1098981670956761148) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 33537050976269) (lf 1080980466318344259) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685107373) (lf 1008919572671742004) (lf 12685107373) (lf 12685107373)) (node (lf 1876131) (lf 801722103438393364) (lf 1876131) (lf 1876131)) (lf 3424565)) (node (node (lf 100616656707719) (lf 7822239221555506102288) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519691862294538) (lf 76972190007308) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 9002839860469435924516) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211625))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 8855274904083629555728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698504331) (lf 81370236354580) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 8117414159328276348964) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403029131) (lf 1008913529384468508) (lf 10403029131) (lf 10403029131)) (node (lf 103365704237220) (lf 6862972514117985091624) (lf 103365704237220) (lf 103365704237220)) (node (lf 133605361344659) (lf 666607516205088776) (lf 133605361344659) (lf 133605361344659)) (node (lf 2039929) (lf 7674674294856513683506) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 981880387217866798) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 1135001672419278892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 120410684874907) (lf 6936714439023520940044) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034801) (lf 108858899480644) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280076) (lf 1008923975214694486) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12684992669) (lf 1008923970718318644) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 828743701202665492) (lf 1990891) (lf 1990891)) (lf 3522871))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 466985) (lf 6420223628153316507676) (lf 466985) (lf 466985)) (node (lf 100949364644900102929432590) (lf 93464864260138) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194641) (lf 936838888352776228) (lf 7584194641) (lf 7584194641))) (node (node (lf 95117487743115) (lf 878304193193394216) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154485289) (lf 6863008542915004121128) (lf 3154485289) (lf 3154485289)) (node (lf 51133264076869) (lf 6936723444023752441864) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615723) (lf 7748524321546269409330) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312389) (lf 123158389325876) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 8265096202707324796972) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 9002839847275296391180) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3285391) (lf 108858899628102) (lf 3285391) (lf 3285391))) (node (node (lf 990895282651824268) (lf 1135043458626453624) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 680003) (lf 9150566947541339553850) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 891794095985967124) (lf 7852564517) (lf 7852564517)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 89619861766160) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664843) (lf 9150359765465805717532) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843434513) (lf 14965997636) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 9002857875967457067046) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 878297596391964716) (lf 5301739535) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 8265096200508301541416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154714497172) (lf 9002812823478508863496) (lf 134154714497172) (lf 134154714497172)) (node (lf 114852675792889672658419772) (lf 101162318069816) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10134659209) (lf 1008913531129298998) (lf 10134659209) (lf 10134659209)) (node (lf 33539064487979) (lf 1008901980485484590) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1098955282677694476) (lf 794719) (lf 794719)) (lf 3440925)) (node (node (lf 303139) (lf 9297915697060171284496) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 8265105231896812109908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 843817) (lf 7453232293481722200100) (lf 843817) (lf 843817)) (lf 3342675))) (node (node (node (lf 1122313) (lf 1116982327450206224) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 9298167905236374257692) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 990907373118521426) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498644) (lf 936842186350690346) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5435957257) (lf 1008913530458210348) (lf 5435957257) (lf 5435957257)) (node (lf 29140480991253) (lf 9298275998224501112872) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882133) (lf 7674737322161552801800) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007727) (lf 103359999148092) (lf 1007727) (lf 1007727))) (node (node (lf 10537361555) (lf 963883583041880142) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 8855446057362144362542) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 7305676346494193844244) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195179)) (node (node (lf 774711505958748292) (lf 7822203192758487072784) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 729169) (lf 666607518017028104) (lf 729169) (lf 729169)) (node (lf 15772246187) (lf 7305712384087305895972) (lf 15772246187) (lf 15772246187)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3309941) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 8855391997673941401616) (lf 2751782949) (lf 2751782949)) (node (lf 14027415693) (lf 945837291984273428) (lf 14027415693) (lf 14027415693)) (node (lf 16175194343) (lf 936838887815807012) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 1135014318951071772) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 8855220874082240544808) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 6272631650169745866760) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8120901689) (lf 9002839868166017318962) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013756563) (lf 1080971124630487086) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 8855256905078282829868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 7748371178268217606156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050849) (lf 115454627168324) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386186389) (lf 1135024766928781398) (lf 103914386186389) (lf 103914386186389)) (node (lf 516155) (lf 1117015860944044084) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 7674692292762348781588) (lf 1990819) (lf 1990819)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 7822176177757792567324) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858267791) (lf 122607895248952) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663541456) (lf 8117513238520078680100) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11610988683) (lf 981891932425502760) (lf 11610988683) (lf 11610988683)) (node (lf 7583686697) (lf 9297978760649094119464) (lf 7583686697) (lf 7583686697)) (node (lf 48933972254741) (lf 747672310840082440) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255135803) (lf 9002956961756329164850) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 131954482479156) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 8265105209906579554348) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853205) (lf 891789696731480076) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 945870276863344720) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 8855139796094808195088) (lf 221207) (lf 221207)) (node (lf 6778691653) (lf 7896161339924160348238) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 9002947938064399990804) (lf 1892455) (lf 1892455)) (lf 3260747))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 6862972516324592599178) (lf 9150368772665060474908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192721) (lf 108858027212870) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867093) (lf 891803991590617126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 878301994438541356) (lf 11745239183) (lf 11745239183)) (node (lf 133603213598867) (lf 8265105207707556298792) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 828737105475076104) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245757) (lf 909828285704781880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101165137297544) (lf 1135014320695902262) (lf 101165137297544) (lf 101165137297544)) (node (lf 94905178124558541550665754) (lf 8264961095818015064110) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 6789140490831622602772) (lf 1843423) (lf 1843423)) (lf 3408159)) (node (node (lf 1351843) (lf 6862963493724590800912) (lf 1351843) (lf 1351843)) (node (lf 5973270597) (lf 9150593983432754987092) (lf 5973270597) (lf 5973270597)) (node (lf 925737) (lf 9002758795676143108132) (lf 925737) (lf 925737)) (lf 3424599))) (node (node (node (lf 9731907719) (lf 756694358065217564) (lf 9731907719) (lf 9731907719)) (node (lf 4094009357) (lf 6715389554328785485864) (lf 4094009357) (lf 4094009357)) (node (lf 63227623530515) (lf 120953527591004) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121147479) (lf 891806191956049962) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059465) (lf 1080971124496269356) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538930286613) (lf 7822203208151649861676) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288981) (lf 936823495189987336) (lf 6510288981) (lf 6510288981)) (node (lf 2105591) (lf 891816087560699964) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1080977173353726030) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 9298239972726016966702) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 9002776801278559600660) (lf 942187) (lf 942187)) (lf 3178801)) (node (node (lf 1026915284114751620) (lf 9150368766067990708240) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460473105837752328) (lf 666609717040283660) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 68727060930605) (lf 801730900873592868) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 335911) (lf 8265123208911926280208) (lf 335911) (lf 335911)) (node (lf 13960298636) (lf 90166329376804) (lf 13960298636) (lf 13960298636)) (node (lf 16040943791) (lf 90167201792036) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 878296496611885096) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 837761893560385576) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610195) (lf 738665110243147784) (lf 64327403610195) (lf 64327403610195)) (node (lf 140754200477940) (lf 8117414167024857743410) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29139004465171) (lf 107214597963828) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107957927) (lf 8264979109117012951084) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 6567806579146423091212) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105593) (lf 7248478276) (lf 2105593) (lf 2105593))) (node (node (lf 103914386137229) (lf 1080987066810892384) (lf 103914386137229) (lf 103914386137229)) (node (lf 1540280) (lf 1135043453861691444) (lf 1540280) (lf 1540280)) (node (lf 893029) (lf 846758101054357524) (lf 893029) (lf 893029)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 94568939282476) (lf 1409392645) (lf 1409392645)) (node (lf 92919873962120) (lf 9297915703657241051164) (lf 92919873962120) (lf 92919873962120)) (node (lf 8781650092566125265038) (lf 990895278490615868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 90167201955876) (lf 7852679219) (lf 7852679219))) (node (node (lf 95118293082253) (lf 1080971124227833896) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583670289) (lf 8855274917277769089064) (lf 7583670289) (lf 7583670289)) (node (lf 64327135043605) (lf 765686708007419912) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 1098976173398786098) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237127) (lf 136352529055796) (lf 1237127) (lf 1237127)) (node (lf 1515703) (lf 9150566939844758159404) (lf 1515703) (lf 1515703)) (node (lf 15101305045) (lf 891789697939456012) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 120953527566424) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 6715371526736136437776) (lf 1269911) (lf 1269911)) (node (lf 6912860231) (lf 8043744299713359953998) (lf 6912860231) (lf 6912860231)) (node (lf 16040911047) (lf 81371108933652) (lf 16040911047) (lf 16040911047)) (lf 3408207))) (node (node (node (lf 11208302727) (lf 954870333050617872) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 7896134290838605381660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 945866978798223434) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727329169461) (lf 801734199408476202) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 927848737165393964) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376418857106) (lf 8265123222106065813544) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211661586583) (lf 846751502642413576) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153060609606975708) (lf 9002956965054864048184) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12349243528) (lf 981891933633462330) (lf 12349243528) (lf 12349243528)) (node (lf 103916399583387) (lf 8855274920576303972398) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 7674584206371291693076) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 1351717) (lf 8043555114444149587984) (lf 1351717) (lf 1351717)) (node (lf 729159) (lf 8265123247394833252438) (lf 729159) (lf 729159)) (node (lf 8255283307) (lf 7305676355290286866468) (lf 8255283307) (lf 8255283307)) (lf 3490139))) (node (node (node (lf 11342520453) (lf 783715955829489692) (lf 11342520453) (lf 11342520453)) (node (lf 59927477723173) (lf 7895981175048344272936) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 630578719186059272) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 9002947950159027896362) (lf 7986667575) (lf 7986667575))) (node (node (lf 114358941237384) (lf 1135014320024813612) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864341) (lf 9297942734051098345516) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 6051198665889813790732) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 936852083834486844) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 981901280086278228) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810925) (lf 1080966172666970164) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 7305712375291212873748) (lf 1925349) (lf 1925349)) (lf 3309875)) (node (node (lf 100617059377319) (lf 1080943082922737680) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328519692063694914) (lf 909804096918732812) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 7674674287159932289060) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 9150666003643397701648) (lf 2751766537) (lf 2751766537)) (node (lf 1695823) (lf 990882084351082532) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 891802892078989348) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605194) (lf 92363473453096) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130853629149350) (lf 1008898681950601256) (lf 130853629149350) (lf 130853629149350)) (node (lf 51132995624981) (lf 738665112927502344) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200477880) (lf 97862441009202) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10182981046450943836164) (lf 116559171977268) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685277862) (lf 8265069181109560524844) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332555767837) (lf 7305712370893166362636) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 9002920943954426413126) (lf 3162371) (lf 3162371))) (node (node (lf 846763051944411276) (lf 1117024659922944112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2097336) (lf 7896134307331279798330) (lf 2097336) (lf 2097336)) (node (lf 7852630117) (lf 81369766592532) (lf 7852630117) (lf 7852630117)) (lf 3195205))) (node (node (node (lf 4630683653) (lf 756694357259911184) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 6862963500321660567580) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965263) (lf 111057050353732) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 6936777503711955402790) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119757) (lf 1116999921246863400) (lf 11611119757) (lf 11611119757)) (node (lf 1369155862459121680) (lf 8855364989270316662824) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 134704470319253) (lf 6789203534629336137736) (lf 134704470319253) (lf 134704470319253)) (node (lf 2072701) (lf 909828284765208632) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 927848737836482614) (lf 14429642899) (lf 14429642899)) (node (lf 1515689) (lf 9150666019036560490540) (lf 1515689) (lf 1515689)) (node (lf 16980353237) (lf 945832893468000268) (lf 16980353237) (lf 16980353237)) (lf 3277077)) (node (node (lf 2214830097) (lf 7895963147455695224848) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 9298140911126400680014) (lf 127008023109831) (lf 127008023109831)) (node (lf 15503777959) (lf 6567788577942053109796) (lf 15503777959) (lf 15503777959)) (lf 3162451))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 3020251149) (lf 8855392004271011168284) (lf 3020251149) (lf 3020251149)) (node (lf 16174948497) (lf 114355585351760) (lf 16174948497) (lf 16174948497)) (node (lf 136905641205973) (lf 828755797172748330) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1187857) (lf 963877534184423468) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 9150593959243499175976) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 936823494653018120) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054572732) (lf 9003002001051137835064) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959660571) (lf 1116999922454822970) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486450858) (lf 9150539919346505515054) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 106390194929471084095471648) (lf 738671709997269012) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 9297933711458680799248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 663621) (lf 9298167939321234718810) (lf 663621) (lf 663621)) (node (lf 8255266891) (lf 765702103854563364) (lf 8255266891) (lf 8255266891)) (lf 3244381))) (node (node (node (lf 2885787659) (lf 954870333855924252) (lf 2885787659) (lf 2885787659)) (node (lf 95119232770189) (lf 9150359772062875484200) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211795902611) (lf 9002641686692668473352) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 1098971775352274986) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 927837191689322542) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 954857684640104492) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139091) (lf 9002677717688710758412) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 9003002003250161090620) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 1080980471888609364) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 1080977167783411764) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 801722104780570644) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 127005875314855) (lf 8264961079325340647440) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385788735498) (lf 76973062479884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 846766894463025188) (lf 1957999) (lf 1957999)) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 8265069165716397735952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 891794096455729172) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449927727) (lf 846766897147379748) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 1080953531236483100) (lf 11476770955) (lf 11476770955)) (node (lf 95119165653132) (lf 7600842277067709333544) (lf 95119165653132) (lf 95119165653132)) (node (lf 8043744303020015894674) (lf 7305577260705321746440) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131097) (lf 7748461271151486107698) (lf 8121131097) (lf 8121131097))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 738667309266403340) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034785) (lf 1098987168514752580) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663780156267462668) (lf 1008923977362178134) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091053) (lf 1117010363385823284) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 828743702544842772) (lf 1925315) (lf 1925315)) (lf 3178809))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 335881) (lf 756690502795198492) (lf 335881) (lf 335881)) (node (lf 114912858300615) (lf 97862910771250) (lf 114912858300615) (lf 114912858300615)) (node (lf 925777) (lf 936838889694953508) (lf 925777) (lf 925777))) (node (node (lf 9731940491) (lf 927848736896958504) (lf 9731940491) (lf 9731940491)) (node (lf 3154485265) (lf 8264961092519480180776) (lf 3154485265) (lf 3154485265)) (node (lf 64327672078421) (lf 747672309497905160) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615707) (lf 891810588660383794) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474325) (lf 131948911951907) (lf 14295474325) (lf 14295474325)) (node (lf 31339772813353) (lf 8855392013067104190508) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839492374438441861148) (lf 846753700323491852) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293443) (lf 1098987168514900038) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 6198808649475800924176) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 8855446063959214129210) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 9002902902068126203924) (lf 6778560549) (lf 6778560549)) (lf 3424585))) (node (node (node (lf 10000375941) (lf 107212047810576) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 9297933718055750565916) (lf 129204361732267) (lf 129204361732267)) (node (lf 7584096337) (lf 120952655151172) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 891803990382641190) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 94568939159596) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 8855392010868080934952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269653364884) (lf 828737102790721544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 114852675792889672658288700) (lf 1098979471933341752) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12416376981) (lf 1080963977066709046) (lf 12416376981) (lf 12416376981)) (node (lf 67623924949035) (lf 1080959575597154350) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 9003001976861882023948) (lf 778331) (lf 778331)) (lf 3490077)) (node (node (lf 319523) (lf 6420241635954756255760) (lf 319523) (lf 319523)) (node (lf 1035945575395639430) (lf 9150548947436481200212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 991333) (lf 7674593222366639472676) (lf 991333) (lf 991333)) (lf 3391829))) (node (node (node (lf 2751537159) (lf 1116999919636250640) (lf 2751537159) (lf 2751537159)) (node (lf 4094009381) (lf 9150666010240467468316) (lf 4094009381) (lf 4094009381)) (node (lf 63227757764691) (lf 120952655151192) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135041812513980628) (lf 93464394498090) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 82209907356971112272592904) (lf 1080958476085461027) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64324987412517) (lf 783720896652492844) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510288983) (lf 891787498916200456) (lf 6510288983) (lf 6510288983)) (node (lf 1007711) (lf 103361341325372) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 1008919577168183374) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 9150593962542034059310) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589668560) (lf 7748398204264028389396) (lf 140752589668560) (lf 140752589668560)) (lf 3309867)) (node (node (lf 1026915284316102818) (lf 7895990169053459496976) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5973352457) (lf 74773166587912) (lf 5973352457) (lf 5973352457)) (node (lf 1126030764498567338) (lf 7674647265562168016932) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 9150539902853831098384) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832722061) (lf 81370236518420) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 945846087204765732) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 774711497837576227) (lf 11476885643) (lf 11476885643)) (node (lf 3154468903) (lf 9150368779262130241576) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 6567779555349635563528) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445950812216) (lf 846774591044419634) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 1116988376039227438) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 9150404810258172526636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 738667310608580620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 115455969345604) (lf 2105597) (lf 2105597))) (node (node (lf 121506572230805) (lf 1008926176385433690) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 1135030259721961524) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 7748479269057321205780) (lf 1597603) (lf 1597603)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 8264898035527627112476) (lf 101716168319113) (lf 101716168319113)) (node (lf 113813078204559) (lf 103360468910140) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541456) (lf 945846088949710884) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 86321394720901) (lf 1008898686447255592) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583686673) (lf 7600896320263237877800) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610133) (lf 8117315064743311228936) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599003) (lf 97863783350322) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175943) (lf 136347495333923) (lf 3691175943) (lf 3691175943)) (node (lf 1405154423445291048) (lf 8855401020266358947884) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 121510733455517) (lf 76971720081420) (lf 121510733455517) (lf 121510733455517)) (node (lf 3260681) (lf 114356457766992) (lf 3260681) (lf 3260681))) (node (node (lf 778267) (lf 6346436645261274316816) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 8043735292514105196622) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 843847) (lf 945837291514511380) (lf 843847) (lf 843847)) (lf 3293515))) (node (node (node (lf 4765048839) (lf 878304191582781456) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 1080949679992504348) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206735) (lf 122608834773062) (lf 15101206735) (lf 15101206735)) (node (lf 68727597867061) (lf 9002947947960004640806) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 837764099630121004) (lf 13892722831) (lf 13892722831)) (node (lf 837769598262853778) (lf 8855401018067335692328) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426915254355) (lf 9002839845076273135624) (lf 65426915254355) (lf 65426915254355)) (node (lf 139105067049149) (lf 936849883469054008) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10067542152) (lf 927848738104918074) (lf 10067542152) (lf 10067542152)) (node (lf 94905178124558541550600218) (lf 8855256906177794457646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 6936714443421567451156) (lf 1827035) (lf 1827035)) (lf 3473695)) (node (node (lf 1368227) (lf 7600833256674315042832) (lf 1368227) (lf 1368227)) (node (lf 581701) (lf 9298167936022699835476) (lf 581701) (lf 581701)) (node (lf 991273) (lf 6567806592340562624548) (lf 991273) (lf 991273)) (lf 3490135))) (node (node (node (lf 92918464454791) (lf 878294296783290396) (lf 92918464454791) (lf 92918464454791)) (node (lf 7315365933) (lf 6862963506918730334248) (lf 7315365933) (lf 7315365933)) (node (lf 63228026216531) (lf 6051162634893771505672) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 9002902914162754109482) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697043081) (lf 1116987276527599660) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524332597) (lf 8264925065921484406828) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526963769429) (lf 936823496532164616) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105583) (lf 7674755365147364638780) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 1117005970372755534) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 9298276001523035996206) (lf 68723570860077) (lf 68723570860077)) (node (lf 942115) (lf 6789203541226405904404) (lf 942115) (lf 942115)) (lf 3211569)) (node (node (lf 1368103) (lf 9297942718657935556624) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 738667311078342668) (lf 1663051) (lf 1663051)) (node (lf 68726792429613) (lf 9002812838871671652388) (lf 68726792429613) (lf 68726792429613)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 8855446040869469945872) (lf 3825541159) (lf 3825541159)) (node (lf 120960239353996) (lf 909817291058266148) (lf 120960239353996) (lf 120960239353996)) (node (lf 16040911023) (lf 1098968476817063972) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 783718705078321192) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 927833887449972776) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 7305649318299359805448) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284664) (lf 9002857882564526833714) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190509587) (lf 102265520603188) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 8855274919476792344620) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 765688908372852748) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952545) (lf 134148203937860) (lf 17248952545) (lf 17248952545))) (node (node (lf 121506572181645) (lf 1080987068958376032) (lf 121506572181645) (lf 121506572181645)) (node (lf 17181409464) (lf 8265069186607118663734) (lf 17181409464) (lf 17181409464)) (node (lf 958565) (lf 9002857866071852417044) (lf 958565) (lf 958565)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 10939293748) (lf 2483134469) (lf 2483134469)) (node (lf 101166412513416) (lf 6420241642551826022428) (lf 101166412513416) (lf 101166412513416)) (node (lf 8781650092016033906830) (lf 103361341546556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1098968476817227812) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 1116985074618007587) (lf 10537279629) (lf 10537279629)) (node (lf 7583637521) (lf 9150422822457658785832) (lf 7583637521) (lf 7583637521)) (node (lf 102762974726248130400632852) (lf 7305676339897124077576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846250203) (lf 846777890921480248) (lf 16846250203) (lf 16846250203))) (node (node (lf 1499287) (lf 138549404860468) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 8855446056262632734764) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218709) (lf 891789699281633292) (lf 139103322218709) (lf 139103322218709)) (node (lf 3326221) (lf 1098999263142838360) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 6862945479326081286160) (lf 1269903) (lf 1269903)) (node (lf 5302181895) (lf 8265105228598277226574) (lf 5302181895) (lf 5302181895)) (node (lf 16040911015) (lf 1098959680724205588) (lf 16040911015) (lf 16040911015)) (lf 3440975))) (node (node (node (lf 13355786375) (lf 963877532305375248) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 8043708243428550230044) (lf 1417261) (lf 1417261)) (node (lf 123709085573265) (lf 111057050468426) (lf 123709085573265) (lf 123709085573265)) (node (lf 112434676557187077582389332) (lf 7305739408983605051434) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706439) (lf 954857689941966892) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286643) (lf 8855419032465845207080) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951430) (lf 846751503984590856) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606975676) (lf 990893079266000952) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 138001394393259) (lf 9150422825756193669166) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537232) (lf 7748371182666264117268) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3195173)) (node (node (lf 29140078370853) (lf 8264916043329066860560) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973270537) (lf 9150593984532266614870) (lf 5973270537) (lf 5973270537)) (node (lf 7315742795) (lf 7674611236765148987428) (lf 7315742795) (lf 7315742795)) (lf 3539291))) (node (node (node (lf 11342585993) (lf 107212853116956) (lf 11342585993) (lf 11342585993)) (node (lf 59926403915789) (lf 8043555127638289121320) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 7305541231908302716936) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 9002956957358282653738) (lf 16712130775) (lf 16712130775))) (node (node (lf 114358941221000) (lf 95668450787374) (lf 114358941221000) (lf 114358941221000)) (node (lf 33538661720085) (lf 819749693805723692) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 666609715228344332) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023663) (lf 9002947960054632546364) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 1008922877850550356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 1116994970222805044) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 7674647256766074994708) (lf 1990885) (lf 1990885)) (lf 3375413)) (node (node (lf 96218610196615) (lf 1116971880478572560) (lf 96218610196615) (lf 96218610196615)) (node (lf 12175256455500754599946) (lf 936825694683004940) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 828752497295687716) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 335909) (lf 9298239956233342550032) (lf 335909) (lf 335909)) (node (lf 44535523139655) (lf 1004423674189283364) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211053) (lf 891802893421166628) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887652997285959254020) (lf 107213658423336) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130853629149326) (lf 1080956277062271016) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327135158341) (lf 9002749773083725561864) (lf 64327135158341) (lf 64327135158341)) (node (lf 140754200461496) (lf 990889780730953778) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10182981059645083369476) (lf 116561319460916) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107986675685277846) (lf 9150512896649229615148) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 68725987057693) (lf 7305739392490930634764) (lf 68725987057693) (lf 68725987057693)) (node (lf 3187075) (lf 936857580050448454) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 1117024662070427760) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 8265069188806141919290) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 81371108769812) (lf 7315693637) (lf 7315693637)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 878294295977984016) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465169) (lf 114355585286212) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 8117369124431514189862) (lf 16577880243) (lf 16577880243))) (node (node (lf 6346382602072256233604) (lf 1134999476013858856) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 9150512894450206359592) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 7305712368694143107080) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366109) (lf 936849882932084792) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 954870335600754742) (lf 12282159239) (lf 12282159239)) (node (lf 16711622825) (lf 9298239971626505338924) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 9002956940865608237068) (lf 14832803997) (lf 14832803997)) (lf 3326229)) (node (node (lf 6509830173) (lf 8264898028930557345808) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 8855446074954330406990) (lf 118211393151111) (lf 118211393151111)) (node (lf 1108016365720617126) (lf 6789149506826970382372) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227987))) (node (node (node (lf 13355901063) (lf 1008913528579162128) (lf 13355901063) (lf 13355901063)) (node (lf 7315234859) (lf 9150548916650155622428) (lf 7315234859) (lf 7315234859)) (node (lf 132506252353681) (lf 990906273606893648) (lf 132506252353681) (lf 132506252353681)) (node (lf 139104664461525) (lf 9002839863767970807850) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973581) (lf 981879287706239020) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834789) (lf 9298167911833444024360) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 74772696825864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204125884) (lf 1098979471933669432) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107144219) (lf 1135009371618508858) (lf 6107144219) (lf 6107144219)) (node (lf 1126003273486450842) (lf 9298113871936450363438) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 106390194929471083827036192) (lf 9002749779680795328532) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326245)) (node (node (lf 88255274414891845003001860) (lf 783705503489703952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 729157) (lf 9150666047623862812768) (lf 729157) (lf 729157)) (node (lf 7181262891) (lf 6789203550022498926628) (lf 7181262891) (lf 7181262891)) (lf 3277149))) (node (node (node (lf 5033271307) (lf 963877533110681628) (lf 5033271307) (lf 5033271307)) (node (lf 103915460059277) (lf 9297933724652820332584) (lf 103915460059277) (lf 103915460059277)) (node (lf 133605361377491) (lf 6124985639985762959368) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 6936804531906789441586) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570453523) (lf 954858789453594670) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025198314593337380) (lf 1008900880973856812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733439131) (lf 6125057699778824273932) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067577) (lf 1098981670956924988) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569869) (lf 1117009268907638868) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091067) (lf 1117005965339246644) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 9002812830075578630164) (lf 1990887) (lf 1990887)) (lf 3408183)) (node (node (lf 100617059360903) (lf 8855256889685120040976) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698537163) (lf 738671709124853780) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 7305757420083579682852) (lf 7584211047) (lf 7584211047)) (lf 3244397))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 8855364976076177129488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 909808494965243924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 9002857874867945439268) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 1080971123422527516) (lf 13624254603) (lf 13624254603)) (node (lf 103365704237196) (lf 7822203205952626606120) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929188018558074372242) (lf 666607518889443336) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131065) (lf 828760193877082162) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 7822239236948668891180) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 7305649320498383061004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 111056580591684) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736230924) (lf 1080981571400237142) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 1117012562409111604) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 846758098370002964) (lf 1925283) (lf 1925283)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 6715371533333206204444) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300559) (lf 909824987639660594) (lf 114912858300559) (lf 114912858300559)) (node (lf 17181843694) (lf 9002947946860493013028) (lf 17181843694) (lf 17181843694))) (node (node (lf 95118293049483) (lf 954870334661230632) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583686701) (lf 8855256902879259574312) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076821) (lf 7453232278088559411208) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615675) (lf 9002902918560800620594) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408773) (lf 131952334995508) (lf 14295408773) (lf 14295408773)) (node (lf 66524279136309) (lf 9150539918246993887276) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 846753701665669132) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 945866978328461386) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 6346382602065745772560) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 9298167921729048674362) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 7748542319452104507412) (lf 16443547813) (lf 16443547813)) (lf 3162443))) (node (node (node (lf 11074117765) (lf 819744752043212816) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431499) (lf 7822203199355556839452) (lf 102815948431499) (lf 102815948431499)) (node (lf 6510223377) (lf 7248535620) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 91265371242534) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 107213926858796) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 9150539916047970631720) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184283796) (lf 7305739390291907379208) (lf 134155184283796) (lf 134155184283796)) (node (lf 114852675792889672121417788) (lf 7453376419664914595896) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12416376969) (lf 1080971125167358006) (lf 12416376969) (lf 12416376969)) (node (lf 94902964506261946789871642) (lf 1116988373152989230) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778327) (lf 6125057704176870785044) (lf 778327) (lf 778327)) (lf 3522845)) (node (node (lf 352291) (lf 774698304234946576) (lf 352291) (lf 352291)) (node (lf 8486466157489704943750) (lf 8265123246295321624660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 991345) (lf 747687704002871332) (lf 991345) (lf 991345)) (lf 3424597))) (node (node (node (lf 2751537157) (lf 1134996725959720976) (lf 2751537157) (lf 2751537157)) (node (lf 3020201997) (lf 6420241649148895789096) (lf 3020201997) (lf 3020201997)) (node (lf 63228026200147) (lf 7248535640) (lf 63228026200147) (lf 63228026200147)) (node (lf 1135043461982748884) (lf 93465736675370) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 79724190736521) (lf 1080958479508570156) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987412501) (lf 6715398563727063498796) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769431) (lf 891787500258377736) (lf 66526963769431) (lf 66526963769431)) (node (lf 115457138689183988937637950) (lf 1098981670956597308) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1008919579315667022) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 9298167915131978907694) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 765693306419363860) (lf 876645) (lf 876645)) (lf 3326251)) (node (node (lf 8412490009117514285188) (lf 8264925050528321617936) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 663561) (lf 122604673859592) (lf 663561) (lf 663561)) (node (lf 68727060930667) (lf 7748434241857140441124) (lf 68727060930667) (lf 68727060930667)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 9298113855443775946768) (lf 2751782949) (lf 2751782949)) (node (lf 14832771213) (lf 990873288258060308) (lf 14832771213) (lf 14832771213)) (node (lf 16175194287) (lf 90165859614756) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 774711505823563816) (lf 13624369291) (lf 13624369291)) (node (lf 7449468971) (lf 9297942731852075089960) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076883) (lf 6789140484234552836104) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905775554745) (lf 7674692309255023198258) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 9297978762848117375020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 738667311950757900) (lf 1810525) (lf 1810525)) (node (lf 17249018097) (lf 1098993765584617540) (lf 17249018097) (lf 17249018097))) (node (node (lf 103914386186381) (lf 1080983770423492698) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 1117024657037197364) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 846758099712180244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440955))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 8855193845887406506012) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8781650092566125297862) (lf 909830485197799484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17181843664) (lf 9002956954059747770404) (lf 17181843664) (lf 17181843664))) (node (node (lf 95117487743109) (lf 1008913530189774888) (lf 95117487743109) (lf 95117487743109)) (node (lf 3020234769) (lf 7896044225443127574568) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045637) (lf 747672312182259720) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980598971) (lf 1098976173398622258) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 136350381572148) (lf 5838921751) (lf 5838921751)) (node (lf 1405189058262892584) (lf 9150548925446248644652) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 16980353243) (lf 76973062258700) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 115455969394770) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 6420223621556246741008) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 8265096221399022469198) (lf 1630279) (lf 1630279)) (node (lf 843815) (lf 945837292856688660) (lf 843815) (lf 843815)) (lf 3342667))) (node (node (node (lf 9597689991) (lf 927831143100301328) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1116978477548339228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948559) (lf 990900776048754758) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 1098969576328855590) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 878304193461829676) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376620322978) (lf 9150548923247225389096) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038939215052822) (lf 846751501300236296) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719037) (lf 9002947957855609290808) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12349259924) (lf 954870335869190202) (lf 12349259924) (lf 12349259924)) (node (lf 103916399648939) (lf 7822257252446690033710) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 738671707312914452) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 1400995) (lf 7822194185559232315408) (lf 1400995) (lf 1400995)) (node (lf 4765294601) (lf 9150666041026793046100) (lf 4765294601) (lf 4765294601)) (node (lf 13282196226605658701864) (lf 6789167521225479897124) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3359067))) (node (node (node (lf 11342520455) (lf 774708756574732316) (lf 11342520455) (lf 11342520455)) (node (lf 7315234829) (lf 7600833269868454576168) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222141603906) (lf 6124949611188743929864) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896951) (lf 9002920928561263624234) (lf 7986896951) (lf 7986896951))) (node (node (lf 79724123619464) (lf 1116999921515298860) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638464533) (lf 8855220876281263800364) (lf 31339638464533) (lf 31339638464533)) (node (lf 8120901717) (lf 1098953083654438920) (lf 8120901717) (lf 8120901717)) (node (lf 2105567) (lf 909830484728037436) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 1135020368882270286) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 1116992771199516724) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 6936777493816350752788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244337)) (node (node (lf 30239724216359) (lf 954842291477315600) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 846753702135431180) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 6936804524210208047140) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 9150593946049359642640) (lf 2751782921) (lf 2751782921)) (node (lf 14765605004) (lf 936838888822538276) (lf 14765605004) (lf 14765605004)) (node (lf 16040714415) (lf 7453376408669798318116) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957921293) (lf 92362466721827) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 954855485616848936) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 7674584199774221926408) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315284664) (lf 891810587452407858) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29139004465157) (lf 107214866432052) (lf 29139004465157) (lf 29139004465157)) (node (lf 100617327796375) (lf 9150422824656682041388) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 765688909715030028) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105585) (lf 134148204101700) (lf 2105585) (lf 2105585))) (node (node (lf 121508719730837) (lf 1117015865977405536) (lf 121508719730837) (lf 121508719730837)) (node (lf 17181409464) (lf 8855392018564662329398) (lf 17181409464) (lf 17181409464)) (node (lf 827461) (lf 891794094777991188) (lf 827461) (lf 827461)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 734172510832263184) (lf 4630618117) (lf 4630618117)) (node (lf 101166412497032) (lf 774704901304713244) (lf 101166412497032) (lf 101166412497032)) (node (lf 1712209) (lf 108858027065412) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 990882085223497764) (lf 16443662547) (lf 16443662547))) (node (node (lf 11611021453) (lf 1116985077504344104) (lf 11611021453) (lf 11611021453)) (node (lf 1369119578441187344) (lf 9297996775047603634216) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 134705007206611) (lf 7674611221371986198536) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846119099) (lf 9002857885863061717048) (lf 16846119099) (lf 16846119099))) (node (node (lf 1761431) (lf 138551552344116) (lf 1761431) (lf 1761431)) (node (lf 12416639145) (lf 9150593961442522431532) (lf 12416639145) (lf 12416639145)) (node (lf 16980386013) (lf 9002902897670079692812) (lf 16980386013) (lf 16980386013)) (node (lf 3457297) (lf 134148204101720) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 7600815242275805528080) (lf 1237135) (lf 1237135)) (node (lf 6912925767) (lf 9298122896727891165262) (lf 6912925767) (lf 6912925767)) (node (lf 16577781959) (lf 990873289130475540) (lf 16577781959) (lf 16577781959)) (lf 3457359))) (node (node (node (lf 11208351879) (lf 981874338628845584) (lf 11208351879) (lf 11208351879)) (node (lf 3020251173) (lf 8265069172313467502620) (lf 3020251173) (lf 3020251173)) (node (lf 16175079633) (lf 990902975072010314) (lf 16175079633) (lf 16175079633)) (node (lf 112434528969722038816768052) (lf 7453313361573549899818) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 954870334929666092) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579237) (lf 9150566937645734903848) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917328870719638) (lf 9002857859474782650376) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345000124) (lf 101162318233656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946378259) (lf 1080966176089964602) (lf 1946378259) (lf 1946378259)) (node (lf 102816351084699) (lf 8265096203806836424750) (lf 102816351084699) (lf 102816351084699)) (node (lf 106389051217826615441096736) (lf 738671708655091732) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3227941)) (node (node (lf 29139809902597) (lf 8855211853688846254096) (lf 29139809902597) (lf 29139809902597)) (node (lf 581641) (lf 8855446081551400173658) (lf 581641) (lf 581641)) (node (lf 7315742763) (lf 7748398213060121411620) (lf 7315742763) (lf 7315742763)) (lf 3178845))) (node (node (node (lf 756683911430455428) (lf 878301993364799516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723149) (lf 8264916056523206393896) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 630578720528236552) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 93465736839210) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 819750800632234030) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 837764092583641132) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 7305577262904345001996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 103361341489212) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 1080980466318344227) (lf 1286173) (lf 1286173)) (node (lf 68723570745373) (lf 981897974504865844) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 7748434233061047418900) (lf 1876163) (lf 1876163)) (lf 3391797)) (node (node (lf 127005338443943) (lf 1134986279256490000) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328513094792527882) (lf 945832893937762316) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 828752498637864996) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342691)))) (node (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 9298275985030361579536) (lf 3825541157) (lf 3825541157)) (node (lf 61028331806795) (lf 90167202013220) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584211053) (lf 9002902910864219226148) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887652997286160605188) (lf 878301994170105896) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130853629116558) (lf 1116985074618105896) (lf 130853629116558) (lf 130853629116558)) (node (lf 46734814781461) (lf 6272640657369000624136) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 97863783186482) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 117660831105076) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685179542) (lf 7896161321232462676012) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725718556701) (lf 828739303156154380) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 945864779305205830) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873428) (lf 1135039058432458864) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 8265096210403906191418) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1098959680724041748) (lf 7315693605) (lf 7315693605)) (lf 3260741))) (node (node (node (lf 9463472261) (lf 774708755769425936) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 8264916049926136627228) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 115455096930372) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 9002812839971183280166) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 1135014319756378152) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 9298086847040151207976) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184283858) (lf 801715506368626696) (lf 134155184283858) (lf 134155184283858)) (node (lf 68727329366077) (lf 945857082321043512) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 14429642887) (lf 14429642887)) (node (lf 2039993) (lf 9298276000423524368428) (lf 2039993) (lf 2039993)) (node (lf 16980353181) (lf 990868890010189836) (lf 16980353181) (lf 16980353181)) (lf 3375389)) (node (node (lf 6509830161) (lf 8855193839290336739344) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 9150593980134220103758) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 925799) (lf 6936723459416915230756) (lf 925799) (lf 925799)) (lf 3277139))) (node (node (node (lf 13356032135) (lf 1080953530431176720) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 8265123215508996046876) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670224) (lf 114356457824336) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135043461982863588) (lf 846770195682263082) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957193) (lf 981891932693938220) (lf 1140957193) (lf 1140957193)) (node (lf 33538661834773) (lf 9150666016837537234984) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348821) (lf 74774039003144) (lf 53332287348821) (lf 53332287348821)) (node (lf 1056863) (lf 891816085010546748) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 1135014320964337722) (lf 3959644179) (lf 3959644179)) (node (lf 1126003273486385306) (lf 8855401021365870575662) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709958095056) (lf 747678906567671828) (lf 123709958095056) (lf 123709958095056)) (lf 3162407)) (node (node (lf 88255274414894044026257412) (lf 6715398548333900709904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5973254153) (lf 9298240000213807661152) (lf 5973254153) (lf 5973254153)) (node (lf 16040943787) (lf 6936777502612443775012) (lf 16040943787) (lf 16040943787)) (lf 3293533))) (node (node (node (lf 5033517067) (lf 981891931620196380) (lf 5033517067) (lf 5033517067)) (node (lf 103915460010125) (lf 783718697629237288) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953375891) (lf 6567707497755597504520) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 828760192534904882) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 963865988708352046) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1080958476085526572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139035) (lf 6272631652368769122316) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067569) (lf 936857579513495620) (lf 8658067569) (lf 8658067569))) (node (node (lf 85835946946058649289785356) (lf 1135023667417153620) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 1080980466318344244) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892547) (lf 828743699860488212) (lf 1892547) (lf 1892547)) (lf 3424567)) (node (node (lf 6715398561535624495238) (lf 7822257235954015617040) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893197963) (lf 801722103908155412) (lf 13893197963) (lf 13893197963)) (node (lf 7584211023) (lf 7674692301558441803812) (lf 7584211023) (lf 7584211023)) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p25361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f7637e864d0d8907ae0e585a703d53d2e1358f4a9fb70a6c30a86130b1d3f661f083d71e011d8613187609faf1c641cd469b8de21ba434d4fd5842632ba7e9c6ff0d893f4609b84d88ecb0e842ee87651f953f3e01b8fc69f9b06cc0a64fcb838e01fc11f4fc9839609fc7de4fc78b3a0eb23b0c59d0bae0e7c0e3807b006e08fc3b083ac8f431f843d04fc5836605427e1c5a70cbd3f0607d803905f612847bb8f7302393efe02381e29f7b011c0f5473d8f2a1cf27ddc57b0afa1ae27aac5bb1ea93ee608c81809f6f13b42ac4fb58e320e5a36cc70d0db13ece38c83989f63032c0784faf870e3eb638683989f57150c383844b0ab53d8e2cd8f629f531c642b2477190321dc27d3c1cb009207a27d2c5a30b3e3c5a7d1ce130b363852187c38d061d3e861d2805901ae0f1a7cfc54f027a3e567ca802a8ed320a43b44f9d8fca3e6e41087409f3304dc0a84f97819603ca0f3c1cb03cd080e0e682029eab07347aa4f8d8e260cd41cd4f8582ba13da3f5c7ed0fd53a1e0228f8c985704d4199815082c31aac0b0834a8ffb190c08782d08ff3032c07741dd8b3207723cdc08d0b0215fc2bd82530e7705ac015469d8c1e18aa34cc69d0dd61a62002c0051d811c9e7c78756800b00141f08cc88e430f8476045f78d7a17da018c7210ffa17ca002c03100091c8e2bb857107851c760e985a8800b001476045f1843a37d20edc1c3006a09d40ef40f78baa17ca002c0051bea00f41cf81c303b63b642c880f70082360c17d8f7b0f421c9c3ad821d03b903de0028df5007a070c7c281db1db216442bc857700561c8c3d087270eb608740ee82fb05ca1e6c6c140059f0a076c76c85790aee010c76b802b01ee188412a8ec11dae164439d8d1f04fe09ec75a8e590d7e175c2f887fb0ffa1c7439087710f3a0e7c7bd87231b0600143cdc1031d0d1cee12a80370e461e7439087fd0bea17cc35f85d71d6a09e472c40f79f0a15e42bb8043005630ac68f8ecd01ed1c8e1cf8f7b075a360c24e81051da11c7e2eb82630be503de760803701ee0e7c0ed8ed90b221c7c6c18103020a3a1c7688633093a0eb43cc871d0f7611c426485770ae20f341e28ec88e3f3b0401b8ed7073e076c76c85910af212cc7bd879b0f3a1e7c38f87210e461fe43fe873b1f2e08241148e410b5e09bc2e785f50c9a04727cbc04303c53b363108ed698573e142bc8577008600ac760857118560f6c1e68ecd1d9203b41e183c5017a10ac09e8f9582c606e27c9c35303713e463ce8f8f901a1ff27c5c18f03713e1602a87a79d920f3476047619f0a1d820edc0310b4e37d4760803d073e070c76b85910af215dc2b9857107b60f341f08f8f1d9a3b246648d8300aa0f0c20d84251d9617547c587a71cb208740ed81dd04aa09cc17182511d6a0d3c74347a78baa01fc13083f71bde1e9c2e5871d0ff617ca018c0311d813e2e7c58d831f1f3b042bc85770ae230ac1ed83cd07c23b347648cc900aa0f0c020842b1f1b03fc0154f8b8eb61c9c3d087530e3a1e9c2d38df51d8200f41cf85910aee15c47c58ecb075a12c41ed83cd07c23b547668ec9199201541e1841b07ee01f42078d1e9f173b047c584b11daa10247c44f8b8b4e37d4760803d073e16441d64f838d02050418e403180623e2c765403180623e0c3cc871d0f4e0e7c2b88079004a00641e68ec90786106c1fb85d51dad00c66158037007600c468f8d8319923dfe0418f7e9f070e7c2c8857100f2009400c8f8d1db2169c76b8df50baa0f347c18ec90786106c1fb87a70e3a1d4c3fd8def0b9617ca7c6c39f0b220eb4246849d1da23e340128575004212240b884870ae2006461583c309a603440dc4f8b9f163e361e68ec89f1715c40128019078610947c4c3db1d993e1e3d38f8590321e627c1c26104ea39640428d1e9f0318842f94f7f81023df60a181b89ef7168401d84b307593de632086b705a53dde2d182fb03bd3dd6340814109b13dce3ac88050e753dc63d388190e5d3dbe2278f6d8c1a18aa7b5c60f053d3da6356850898db31b4134826718f131b6636826f193517e604280bc8acb152c2b245f58bf2159c2fa462f828a06e2314c6290dda18ba7a3c5d50bed03fe08080ff03711b762a8861708691b6e36d86e90db91eb60e88f46800f001c00087ac886315442184f679eae06e21a1c8190f4d0016002800305c20d0a7b2c8190ec13d8e35f85f68f1304dc0dc472b8e561e223dfc7230f7d3d8638f87f886870d0c31982c48f5b17541fb47a98f5220343de476587ee1eb43b24f5f8bee3d763d388190ff51eb639387ac8ebf20643af4f5b839607aa7acc7e90e6f201c39b413d827604fc0154139827a04e40154f57826604c40154f5580be08127a9c37b07313d463c5882910393d3e08182d08ccf090c14e46618cce15d43304d1784d2099c12b8d169e9b38cc1378d0c9e9709bc12d8e5e9e933d2424784a31d7d3d2676084971da13d1e081863905a13d160d981a09e8304d40a84f3f836a0682672c3cd07c20f746724def8386076a164c1cd0afa0b2410342d585aa37bc7a08e0705ae3a52123c6e9048e0d7a16acf3f05da0b541748dec9e871ba40b3835c9e830b6c1788dde9bdf37bc79fcf3f05c20bdc6ee4f3f9bf20b747454def9bde39f41728eb69e7b1bbc79dc05700b606e279cc0450251) (q (ReplayFast.packedGroup 6 0x2e2c0ab8b93202227d481681bd0e020ccc5b78323153e0d8c03287250292010c03581e903c615c42c8837904f208145ba85c31f6218a481145c38d4e056c0de8701126224b421b80eb07ee0a643f187e5168e1e2c7cd880903de0d2c1a6818103061b1436385c301f20b042eb80331abe047439e87508e4b2dbc54f892f0ff203bc07a8b47203602fc066843703de2df41fb8cab194a181c3f183cb07cb1ec42114157949e40645c58b93153e055c1f2902916010f960de870100ce0fdc0acc44508722e3c7b68b7c82af06f45c98701153e10dc1fb806716020abc15889f508b62e3a033c7e51f361f8c3c5836306f22dd40ad86a7069a060c11c8095050901960de80630422019403381570ab20f941fb4157871a24c449687e70fca1dfc7cd8b85029a04440c081ab02b6055c0ac830b06221c943378773039140b613f8fbea0332a7c7fc8564a0232a7c15482b5168e407c5c7500f88b21592805c7bf0f3d3fe622c84571f6d3fbe0db81509f8f1b1c7e0c8090fc93ede5c78f85856a27d27bbc0b5033938ae29c85628ecf1d9c3a8482f8242053a028c04f00a206e2416c7250e9d156e352855a9057010c0f148298e0214742ac48278c1e0a6a410c2a305620abc5a38b8f201e27d240fc7930fdd190e087864305a5206e007801b02512066362859b0d8d071e0e38fee902b0734715480d839a4062403cd611ff11fb63828fb68bef166c2fb47e18a9a402a3b2c07f0ec91f4e0e18fc08f2f0e7c7e3462b8e2e18aa2adc5451f0911c601c8f7683bb070c0ee423f838e08fa11ec1c704790fee1d083fa87ef150c2ad4311871a0c420f8c1c503e10d261d083f6861b0e34186430b871a0c2a162c38b06910a461c7829083b3070c0ec41df8386077a0e4c1c905890eb61cf83ac87470e8c238446f874611ba23ac3a308e913de2a284f68843152421047498f2e1d223c9c7970f251e0e3cb878283631fb40d847c98fda1f223a2c7ed0e891ee63f687b88f2b1fb43e9400d8f2a00323aec7950eb91cd63ca87348e4b1f8439247df8fc21f7a399c7e10e651f063f087c08f6f201c3db47c7902a1f1a3bcc8150ef11f2e40a87ca8f4b20543d248099042207a3e8c8210fa11f1641087c48f1b20843c6477790421dda3f9c8290fe51ca641487288f9f20a43e747b190521ec23c5c8290f151dee414877a900b201440447dd900a1f723c3c8050f0d1f6e40687da8edf20343b74731901a1cc23b6c81b0ed91fc640c87f08e37206438d47bb90321eea373c82f0dcd1fde41586e68feb20b437347f3904e1b9a2b7c7f30add1fc63f8856e8ea31fdc2b7474f8fea15ba0d8c74f03611d363a681b08e931d440d847298e9206c2006c72900191c96392800c8e371c6c0064741837a150c2ad87e510421d040ad8181103e1a9c36287e310521e2c173834a9fdb101c2128418868f0e2c1a3434b87160d2a1a6c38b069913d62a284f4899f151c26744238a92108a1fac3a107e90fe61d083f887e70e841f94473874611ca2acc5430ab115562a185548aaf150c2ab4f698a9a3da27f4c1cd1fd13f462a78fd09f970ea47f64fbd83963ef27dfc1cb1f7d3eae0df8faa9ef717747e54f79873e3dea0edc59f03b51c8e02a87229e9f07447bc4161871605820f4c1cb03d1078e0e581e283cb072c0f244358aa210d2125c1cf0495093e0e7824e849b073c12645058a9a1412203c3a7080d15860e88f4e885f154421744338aa210ca102c1cd040908060e68200840f07341034251839e0942166c1d105990b460e882d089170ea42454485875212120ffc1cd03fd0f161d283c489bb153c26e44db8a9e136a26cc54f09b10b3e0e882ce85a707441694253839e094a1e3c3a5078d0f0e1d283c2877f0e941df43c1874a0f02244c3a9091113562a784d489af153c26b454b8a961582286c54d0a1914262a685088a0f1534283450b8a9a142a2afc54b0abd158e2a585629fe70ce48084fdf839e3f7a2c6c58d1fe540ae2d38fa69eeb153c7ba47fd83a21ff2814c2a305622e3c813c69d168d40965a380cb03712e160958135026e2e145b75023968e0aac5c74b85970a19cc188474b8e9606c2810c57d0cbd202e1548b468f9b1fb43e6477f902a1dfa32bc80b0cad407e3078626a03b059c0cd501b83fe0804007857103d1202e3d0880aa033015c101901781a6033c0155015802e15dc0f350138afe007c10150118cee36b609a831c848f05bc1234d619ac2124c25684a91b3135866b084a1093a366a6b0cdad09663c2a6afcd5f1c8e12cc6b04d5f895a12a46af500f81963daa806c15b0301402e0b880c70371402638284ed0a363fec803c1bd200b1fbc801c1810e8f1e5c3a34e118d5e0d6a6aacd551c1a353c24d8e108abb150c2ae500189da138c5654fff8c1618242c74319826a0c627fec7e7102720544094ffb8a8606f428d85589ff3367c78a84951e1d3fde37586f10da53fd61d484c2814f0594053819a9fe715fc00f82049fe306cc0a54fef8bae01ec2b7823d0fee1d9e3ca87669fdb04142444e2b9c563fa27f5cfeb092e123c7074feb9c52128c7064fe980a60812715c5b90b6a1be2161c1c90585121e1d48105090d3566357835c9aab38ac6aa84971ab138ae258849f1c553f9e38683969fcb0ea42434fe3826a0c7a7f0c16703413f7e2f1809104a1) (ReplayFast.packedGroup 6 0x942841c6a50d8d420617982e7061d416682c81808c8319042844f4f8de23d3c18e50758a3241d283fc42120fb1edc3f44161857e058283dc2bf069541ae097906aa0f3040c16650778282136a83acfd31f823eaa839c13709b541c615a82b314f541be2ac906d9f821b12835c547071619cc15f830f20d31e0c3734fc78e023f1a749c2bf1d25419e80b829e8a0f0ea41d38506a0cb02ec09281a2a0c7035c14f5061855a2bc282fc673061d20be417815102a6049c7ab482f80de01cc7ab882f00551ed638c90548c3f187c3da505d82da06e25d1c6a70d4a2e8a827c33107361bac376904ea0b71a740c150598e8a1e422b1c7190a66158a82bc5270a954156299854aa0a7011405e47418a3a1d02828c2bd0639413e0f9829f036e0c7a822c5bb00be0f1281ec37906bd056606b8158a0771cd43d14b8f886e18a25a3c04100a200aa580cfc10ab12a7e0da80f29043178c2184065904240ec032902707260e648228b8f0dda2c0415882a7153e2d1c065903d1f2d413609a814ea09715cc2c18662a093169c0f2504783c607940088573049d411641080b7104240ec07a80651f62409c5a38b8f055601d454f50438fa21f9281dc82108b640ea5c9c15b172541060b18165005540fe0b581b8a07740ec5c7503d84560a7a5c9c36f172540ee03283930676172c54f503980d600aa81bc16903410c5e18b82d0a06b19e437c50278e2e0e62812c04903d53e160248f5a97173fb420b49f583763edc161c36f058520865c589f51f0a20827dbc51d0e020fda7c2ca9f05522d1c715c717203d20865c58fb7153d0d7e1cc82410dd21bb41af81b51041357e0ad8b938d4e0d325c5c065170f0cec1c947898a9e1e22527c7151c55055e091811f005501960ab878500c9187e3e584ce82af2e3c527815707062c0403280b5054e187a527cb8f149e27d25bec4771fa1293e0ab8383149d24ce385853712652dd622d862882af01940ab873c96df0a6414f861304a1055e3868156949f0acc5804931836e052a496c7091f090c26062842282af2e4c52780651abe2e2c0ab8b0107120c245c787858e2e1cf2397c6b70a190c2622283630a3a0acc4fa85eb0e0206f41fb87e70fca1dfc40486c70d921b8435186a50d422e1c153854d02e62d1c06581b9025616540328931125a16fc3f8878506120a7c302c6ed0e790c26032820903da07cc5b7832f0621055e1848a4f1726357c5c58b8f04aa147438081bd06c624c4496871706f22dd40ab82c38d4e056c1c5851d0e0206f42a187e30fca1e2c7cd8809069a0d2c0c081830d8e1b1440c807b0bae18cc07c85f30ff63d943b887f1047a0b0c33886050fe50c265278b931abe0c245c5461f968e032c2fec07501dd0c2612a806506f22dd418485fd13ea02dc03a80f48bfb09541bc8b7506121a9c0ad838b0a3a1c040de854300ca08241b18931125a112c7d587e30fca1e2c7cd8809069a0d2c0c086c71fa620642eb863301f217f419d87850f323de41978ebc86131a9c0ad838b0a3a1c040de854300ca0d8c21b83f70fc61f943c58f9b10120d341a5818103061b1c7e9881900f6175c15e8633006603e439789f50676037430f87290fe604ac1848669063a2dba2fec7710fe20b0c33885fd0fe51cbe498892d01b6114404c8b7d0e5e17fc3b887f10fe619c4161502388ae18a26afc065125f1c6439e46b380260b42165c6b302d60b2c1b0482184820a723b9c40708251cf619d839a8d3b1d1c412406580ca2a7c3b98d5f13e9019e129828480cb408c0328a9f07062c044108a9f016a2c047d8873c80cb409c34e8b8b17261c0452781bd0a3a0fdc811892f0e2e01940e98067204a2c02814c0530405409e49787170d3a2e2c7b7843916f93f1e7e383f6a04710dc497871700ca074c34e8b8b17261c0454f902713ea06fc1578b010706293c28e9022a04f116c4974f8588ae202a34ec69d08ae24ba405c5370ac51a76497871500ca074c4978a9f204a2c047c2869d101627d2812ca9f0546409a7c2c379205202dc315869d018e0a143048252925f24bc5c78a9f07060ac4580492fa06a2e2c52781bd125e1bb437d8b8f153e1c345c9851d088a0fdc81285eb05562c045a3806704f20a740658f84a06b1c64497502586c61f9440486c70d4e2dd41588379160124be54f8b8f125e4092808c1bd202140965c7806503a62a7c8128b92a06704940ce503187fe024a817c0cd205302dc07850258dfe0ad415882ab13ea2c045a380cb016e0e0c0788a4f086e11645c5851d037a408e03383f6a033032c14e4ff9808607a25c2c65d0da501960328a9f1ff22e12808cfab1f3a060a7fcc0651abf2a7c4978b8f08b62a7c4978629171d30760ad8182970b27d43b9c2af0ee52e06287893388b2158a497c2b10ee70e1458040658ee6143c0328b93153e24bc5c585190a222e045c38169024a067405a80bb13ea0abc580492f8ee6143c54f8ff90ac51dce032838316022a7c3b98821855e27d23b9c06507360ccc1c1892f0ee601ac5808a9f10420ac40ff8b8f08b63ec2497c38316022a7c499892f031e02b40cc80a11eae3efc60e82a320491dce5808a9f0ff21cf61518b468e4b014403b45c382ba1a9423184f480cb01941cd41598c2e0a720abc3f7086e0562032ca4f17260194287851d0a962e2a032ca4f2032))) (q (q (ReplayFast.packedGroup 6 0x2c3e58791c1836e03ba643d1b1190d46fe06686189e070f5c1f08f0299e33e5c660c619019a03ca643c5710b4e0cec57f919514f2078c1098225001e010c6788caf1982321a8dec0e307b6337a8d8d1b123771bb41cd51b98d0e3cda676cd3901be33b28dbcae5055a271a8d8c33b236146d657d8b290c9a2c9a8d9c021017946c62b88fbf03c6003c02191b304063f548d851b3867e3efc0f180430ff2465c15a85c913b146c62b985710c32299c15689ad019a03ba7eac2251fa933061739107198146be29f812883e707cc88951ad856a269a587c5730ae24694077916d0196186204fc66d161d026e04f8001013546ae53e82b513b546a60658298a34f0f3470951a5836a03ba319c10705a1072602a83c281f318cc07c81c8a3470f8463c51a18c2e45d28cfc42922e946762468660a3370f5c70e4d2587c23492681cd0304da09ac6874d039a0609bc702519988521c8a847c5730ae2423a8cbc5c714f5465602481e2a297384c1f08c9a86270c4c8a59106a3270ccc40a508f852a080c00c824e8ecf1bb41cc43a187421d9a333d0d70ccd098e2a3908e838f098c0e350f5807643d288bc6fd222d42562889094823b00e408e507f888241fa164c05b0591426637f9098a15f06f4857474186d21d028c3d189230d43962d290e4a1e700d48795191806e0eb28c7c59d1e8d170e29d8b848a2b14542e147ed8a861fb203dc26300f5463638b839aa22704d488950bf86de42fa7dbc1bd1f6d3f3e1cf8fce88e3070c23850e1897643828c5c1b501e1462615482a5111d461e41d82a3107d428e11190a280f701ec2eb823ca30b01248c1c197025145ee07f8128a0ef1a0483b511789da445a296c52d22f54606336830ea2ff0214040829ca2fb0fdc83e8422a2f711dc0b48508a2f33c8478f84f31e3145de02e83c0977b06cc0ce4481803604ec2404a07940e45dc21e8449177945de5038a0508762852503c447088a10e450351758b660f0a8b9c6f50a9e04fc26d917180b206e2671cce31af20b746ab4ce385ea0b7c6f445af8b5e0f5c2d78ce307a2336a2d7c5af19c633622d7c3e107ce3bfa0f8c5af03e145be8b782e305f63aa28b7cdab05ca35d26d2d16f05ca0b8c6d2516f9ae60bec7534ce387b60f34671516d8aa203340dc47bd8fb61ef28b5c2bf05fd45a61c28faca2cf1c642a550e5807a439282ec08504a11f863f090390a9b153482e51658e2644628b1c451205d45867ab814aa2bf06f40c050bd837e110485e515d837a060a8adc333029d2b0656084e71585456631b848aa2af18e432f5155845201da8a9c1030251454621c8b88a29f064c829514d84523fe28a5c01b05a145261158fe8a28f0214127514586260b3a8a1c3d3079a310a8a0c64f17a144fe01081289f03175c7c0503b875a40ec04e513d8b3237ba89dc5d521c544e631c913782060b4a89ac22d1ff144ce2d3913180863d6a897cf870f2d448e13f9122a25b153c2a8911e8bef098c2fb512b8122178c20351298da21502893c63905a5449600c80bca247169c7de5121807a43da856c6ab215a058288fc0550781447638086c8a237175487cc59d21f1293e22b8a4ea2330cfc1cd51178a86146432587ed222b3ff43465113866e0c7a888c6ad0a09443e127857b0405443603e8098a21705a4286510980fa17541a4510786260812882c6af0da9440e18982d0a12f1a0484b4f5f80fa17547af8348a20315a40ef50ff807a16941d650fd81fa18d423950e5a1ca077a87dc5d70be543e61d68f910be543de8728dee85730a3415c50f5893e0eb2872d0e50eb543ce13a8dee8bef175c2fb47278e4e17ca2e7c6210b9d406e0e6901a8ecf17743b38f7a847f3d9411f45838b06197a878c637020a12ec7f250ef8bc6024412950ed844e3e9a08ec0f905c60472875c5bb00be081a874c0550789439e03e809ca1cb1e841d650e38b263e027b9c639059d1cc639887569e73065479c41dd810a092a08ec11d1ee60772870c6371f95437e02190dd8b4e07a286dc05303fd434622990d0a1b30e2c35387f2890315f41e18480a1af073c0e6829a8903120426e50d58cda0afc193830ca1a71a9c3634ecf9b023b3c17d8df28ccf00ac80b866688bb1174868c7150ac9433e09b814ca19b1bac37a8626a0db14443528701037a3edc1ba906ca197022c0408412a0ff06fc061907f0ab943260b986b70a1141be380906ea18f1c4434b50c5818e032401550c38e22152a860c16502c640e6038903890171c2c40550bf82b61a9c1a5467f8cfe0c8285ec7010a220fda85dc71120a942e61c18398a16f06fc223855ca16b19cc0978310a1670cf485250b1853e2dbc3768f529abf0ddc11d8d5ea15f14740c150ad8f1a1fda855c75d0ea142a628e8ac8a14f3f0436450a58e260e6a851c225043a323a850c10900553a1e04281cf1d0d427e13782691a01348669082671bed4276342868b1db9426e2e38ae29e9b3d3413482671a8142662f586c8a12f050426e50958d4a3f1a849c66b0d190426086810903710c5e0b381b885930b2418b4821849e1844410503181a240c282fc12f20bd424631c8662a11f04bc33981b10f020c3a0fec0d303fa0a7a846c121024e00aa845c03f0179422623b84d88c8319040b682cca0c7185c8315087853206dc19046418ffa190416750858bc2) (ReplayFast.packedGroup 6 0x189469c83e118da46641e68d34a0e345948cb5011823240226b4c461096926e62e18a708e3b099413482671a510586376839b0d2a08748ee87671d660d8c30b85750ae61c740b08a9d14f22aec4df826904ae26e4517833f06662a9c6b4837d20ba2acc1678e53857e394a6b4cadf0c8e2b8433086fd0f6a2b64220851d214e3eda4dcc64706c615cc1c3837b15c241745598d690d4e0cfc17182c515be1e2c37e881d0d85058638e864723ba1d9c75983630c2e15cc904816104d2095c15989b7202246b419f907106fa197482e89b9023235a2838d1ad0566191c4e186610f6a26f421f8fc18a3a3edc7e09098a0230d8c1c3837b138641744da86ff1ad21a9c17186c31ea20b120b0d2090e3a47743b38eb306c60c8c30b85750dda05848d6833f066629ac808837d0cba29b41678a71057e04643108d7aa02326b4838920b241202548d58661202229dc8ec856282c3185c5378549135a48241b183230de61bb42fd838706f606648d58a6d0dfe0e2c35391e920e219841998a6b0cda41ac3738a730f2614b40b08a74a3d3191c32d854b14e241d453b4eb38dee064c8298145019e020c0dc4e7ba41e0bec1718e7b23d23aca907cdb91ad20b9482e834f1af540460dd920d0a3a3edc17190110fce06ac3bf9180a41b14747db8f9d030d482e4d6844314dd482653482b3136146b690482b1235948264d282b3144147767cb91dd14f2275c1548aee8e831c043a052078786034c14c51a1a40a017c8d04dcf84ba373a7b3d1cf1ecd47fe5b482a5143547f64e082b315bd47de691826f1db91a5634a91ba93730acc15889b8a3db26fc4db91bf887e26f2687c05b040933fe67f8d0e9f6315cc2b88fb1237e03c26a8ce1f1aa20b9c6f151eb96d60a9450e51e58106478a8ecc45f081e152a34ac6050d2946c682e837b0bf133063218320992b0a9c15885c715191a5634a8cc11c3232548cc91b101da47641e98f4ca3b3341c1378e1ca363330464a8e190d2a3e5c30b91651aa93e5e8fb82b3054e0ac44d74d5588be459c29b853323c932563b3869519823e5c2b985712326186406680f1007e386464a85770de61bdc37685a9028e0524035916d031e020c015810902d60e242e186d11aaa2d641518ac49f2f1d9c6608e19192a1a542b991f70c2e3e5c7d48a069f2f37548f68d09010a0dec8454d099c4a09bc6844e19845a20aa660ce1923621a547cb82330ae615c466091d723b21864066919b228e17f28ecc571046647fc660c5730ae247646604f979c3246c434a85730ae23e5c30c8b0f23fa33c27cbce1923621a543b391eb1f2d481602f82029913084c644431580b60c528fed1470852466a70cc7670d2a46c430291fd240a3ea48fb8617140e3862902d1f723d715c48f591d307a93766719825d1bb1480e3108e32a3fb47f464a51ffa3ae0a548cd51eb8ae2423c8eb919ba3d6466c12e83d71ba547f62b891fd23fe08ca900d1e30371343e6ed825b1a1d47f62b882b1054e0acc4d7920123a647f2900c57123ff475c8fec621233547e656f8a9d0c9a2b828f6ce251baa09bc82e8d088efb1ddc3be51eb9936322e12e8c8a99ff09bc12e8cfe9c3315c464b8dd507ae423c8e98e189bab389412e8dd4a3b3185c11981f5052a45d48cd825d1baa0f9c64551158c9a44542ae51d18c9a41b28a0c64d228146c68f6869523b247442d391eb0dda46c439e91f899cb339466e51cf836a473c14c51fb99d20f3467051f9a32a459c29c853323f20abc2e68a1aa3f32a7456f8ae1145e2b1432684ef023236d28fbd1f7137e0a8c4f451f7854a0abc54551f593e60a945a251f386a20b4a8ecd1ed0d2a1bb439e91d88e871de43a151d98ae2078c7df800f161e47cc4df82a323b227a28f9c2a5055e2a2c8ecc61708be0f0c2d74fa18c2e1bdc1e38fa1003247628f6c6950c0a47b28f8c2bf230146c637986ed236147be3108f2ca3a7185c8e951ed85620acc7df85a7161e47ac2e389c0a3d71bb437a86928d2b1a548dd51d58dfa193434651938196464c8ea4dc78426371a34ac6950dda1cf419f91c4a24b003c89246958d2a46ea8f4c34f20b9351e6e58d4723cf0b9c6dd51e58cc216a28f1c18f017947768ee82ab056a27128f0c5270a6612228ecc05d16de3e4c14c51d3a2ea0efc00c80d322e62dbc1a982988d2b0cec34a91d30c4247628eac6f72352051c0dc808d23a9464e37986f70dda464a8ead1d52351474e34a862123a5477e1468a66862b0c5410251dd935a0ab453351d3993608942e3833f14f5325631086251c490f568e983d519260f2c64a43d587aa0f7c7044b85970a29c28edc14709b547663128e252332469e8d38e1ca3af10a402f83c2a3ab0d4c5b7519ba336326a8e9cc991c1e0f3c70d51d188b233c62b9857119e1473e1a9808d16dd47361a98250a3971bdc16882cf06a2041c0dc51c98762133a665c37d05a5321e83889d88d2b321c376862119961cf434a51c78cda1a3234ac5a70dea1bb434a91c59676470e2e68a789997321c19d8ccaa36314dc36944218ba6030c0728421084601f42d685f30ff60d0c3f886a907f1038e06180e307ae108a665c62115fe169c8ca8a7903c6084c112800f0026010c19985750ae208141688c7d19620b9c6504c87a362321c66586051055332e665860514f1332e11182251995)) (q (ReplayFast.packedGroup 6 0x38c1cd833306460584306860f0bf6173438287850c362a145418a7f1502288c15f866d037a061c15d876b0ebe13c421c855d0fce1dfc86a830f025a07c20c3c7050186110404b84f1216e061c3f183d707c914b607181610c1e1e148b2852d0b861cdc44682a308ba2b6a446c45d16c9170e2e680e302c214b444685c3054a1e1481189bc911b183c3c29023151114b60b0860f0f0a4594071852d0fd32dd439b47b18ca6046425a452d8b9a14b22e1cb7502c114b607181610f0a183c2968b75237914b60b087850dda0e6c191833301c614b41528b750e0a150c306860f0dda17ec8d589b7136613c421c864d0cda1a3440b880f0fd643647db85c28a5b1c142a1860d0c1e1bb42fd8a8514fe2a0454784f1087219b4326868d102e203c3f590d91f6e14b239bc737055e0a8c4f54737951a0a944e045c3934a3d4c4da452d94463d4c54144218c9e193456440e382c2183c3c2916501c614b40b080e3084217343c2892d14ed108607181610c1e1e148b284210a5b464c22e8b3688430584307878501c610843da8a7716ea4472210c1610c1e1e14376839b01c610848b28661171e15c43c283330402408c29645918c9e46d2296ca7716123d9c88e81ef08b63932210c5cd14cd038e37686f32012170c0b08b8f02c22dd42fd81610c1e18343c291650dda0e6c1918333201216442a1857104020e641b185752326271c8e5915d0e0a14b4071916f1ea614f421082a91392272c0f782bf1c7914b68ae85530de61bb42fd851d0a2245bc7a98737055227244e989cb0a5a1a9c83589d08e6f1bcc2fd91990a5a29d22c8ca670b9a2bc2210ca6b14da19b435390d9103a3f72071c1610c1e1bb41cd8785138e45948c9864d0e0a40241cc83630646183430d85910bf61bd47db81bd20da42b43f187e50fd248743d888090e6e139c7ee80e30552274c5be89d081c722344488a6f135a038c210409f8fce204c327868d243a027a90dd21d0aa940260b0860f22ca1bb41cd83230666486c3c2839906c6487c7d7837d16ea464c4e389cf22de0464804815b139648861548a6ca2df45bc510521f82c2183c8b286ed07360c8c199921b0f0a0e641b1860d16ea464c4e3870522ba47a44e784ed0a3248743f68555037e273621c89cca43b1f9c3f2881310121a343708fdc939f273c1548a70a2bb457453e521b8a861bb42fd8aeb15e22b9c57284ed0c9e1c141c6866d0d1a205c40787eb0fe63fec51a8f531f5e2ba43538af29b8b371431452198112093a90bcdd9228e3d3273bcf09079a3c72738c2691ce1376673b8dd8a42b031430fc12f0c3d484e352815d24231b1434e8180a41f194c032520b8ca636e2738ce7104ae389254bc64d0c962a5a904c6a70589187e1d886730c3d39de12b82691ced47f68a3824f011203ba8f9c21d193147a6326864b15f5475e21c8a6e9b8b116c0b04d17843a084c6e24cb984ae32e267fcd1719fd394e11d8e52a00b1c142ae4557964e2c5c28d815b200a155a8e5c2d12396008400d80d89cc70f8473151d382820c828ded1bd055e0a8c4ee51bd93620a9453f51ab951e0a944e1519994fa29b45358a7714e61a9c380906aa23b27541548aec96032c0488e49c7938e29a41548ae4a32729ec4ec82a915e145be4d382a9146945764ed82a915e542b6382864d214d3f061b88fc0a14f14747db8375214d3f063268fc0a107420c5175099871a42b2803d00707ed423e15382b313b9420e52082af135541c664382b123f941a656f82a316d13e767ce8558a07f1c1456f50338c4a3f668b78e271aa60b9c6f24fb195be0abc50d4f8ba342474a7b3cafd0c9a2ce27acc2a7056627aa735c2a70566277a30fc61f084536966cd83cd1b4530760de836b1839133e33584ce9aa336946a84d6b9ad6095c6ae4ce59fb2339264bcc9707c2382a733d1cf037134d6058813882c315e40b04cf182e605ac2444caf82820c7a63cc44513a92e1673383cd1cd52e0663c8b0f87ae34d20b0c60502c126e637b86ed001e006402b805b017a3e2c1cc4187837e13c42ae80e59eb203920b0c161030e3ec42288b0f0dda0e641cd85730ae2464c30c476f821647ca398c53d20651a5601a809b0e6237ba0c3c1610d2a061c12b82690ae615c43b78619228e114473883db1ccd1dbe37683990736464c06580b1014a1bb41cc85770dee33c43b78f669267057482d90828edf15c40f6908f23ae1dbc1eb8e6a8edf32e48478cae830f1a5410e81868eab459452144558dda0e648c9839a856f00ac7ab903e830f1bb41cd809502c21a5405a8a210eaa29dc0c3893314f9061e53486ed14f2036c2b985910ae2061c6f787570ede0adc1458619034b11547d4418797020e641b18039067e29ec4dc8185830a06940c349b98c9a1bfc3a288230c421b223aac161012a1a5405a8a210dda0e641b186f3037a1d541be8a6d02b60cfc53d8b8522ba3e6c3f287ed13712e1637986ed0a1e146c5c24755812a2884376839906c629e406d85770ae616442b8838914fa1d5430c80cd08a2029405880f31eae45b40b590388eab06f41458617056e29bc3b6843f0eaa4834676c0391bdd058634a8161043a33b26aad06921a933b68ee81d30dda41c453c82691a2e1c7484791cf07360a5c4df86170dee06e48b28147237a3554676507183a641c413482671a5e) (ReplayFast.packedGroup 6 0x13c4408857b0b6647f43dc488d95162aec56682ff154d204630280e303ca204444686190bbe376404f488d819a10a4079481795b20a8c5b14811813e204430c84510b5d20462ef87b890172b6c2728ace8f9b07248ed47c9811a06e23dcd19b04ae09a45c2477d886e202a3bbc4f120111dae1d484be8ed30f8463b47438a56141239bc51d1abe1cdc3c8826f0e8a307239bc3771abe3d44869468d8d4a145c0ae91b48c8b19343828dd48c8314747ce90ae849b177c126461f8032034c5b7417f82b6193c08c916b0e8605fa2c8c25d1ba1155e84f8d208a5b267415888ba88fb073c0e681d1210d11768d69082868f41c47d8409fa2ca027a148c43907620d1c2ae409f8522027c37a80e311da36bc59d88ef1ffe0c3c597860d163a223457886ed0bf60e6c39e8323066629ec58681ef0ce604bc85a87810f9a1ee41d891c907c60c221a3d07d06110d1622389cc862300741e142ff818a10e430f4291813e1ed404f80e30dea0a44304860b05fe13c43b5830f11c50bfe148860b0c1a1824376873d01c60e6c0f28333013e22342fd86f5057629ac447889305fe163c1878a7285ff29dc5338a6f23ae485215dc2250a59027e15d809f1b5e2cec446878508ba464a15dc09f05220aec22e888d0f0a13bc4e742bb813e0a4422e809f0522293c44682910f0a027c7eb8333068a19b418889c70c9e0aec191916f05fe321c496915c85ff223404f8fd7138e046419983451f660d8c19186f30dea205c40887c90eee45ac17f89cb057a0df4330915d0c8a147c6b4434595ce29ac15489c88623173453842918dda1cf439b422f839a072c11741a788fa191204fc8c30c161834304888d01c61bb43c2839b066608040f2809f166e2c9c58e84eb15e229ec1cd8333161a07bc0328b270732069c5218faf1ea62cfc330824d0ca644720d3c065164e0d8c0de8119034e0df421c8556834f01945938b3f0cc2194c727409f8dda0e6c19988c30f0a183444685fb068e027c7d78f53034e13b45768b1b14ee2c2457e8b3916260e3c2a4866d03de1bf432041a7813e230c376839b111a18247a9824d1f5e19842c887850c160ccc10080e303ca447204fc8c3068e1e14376839b111a182c1998201073218342fd84ef06660c8c04f8a3f146a288451c8a370e0a07bc336864f0d1a203c3bd90d5062228ec0d3837d222e291204fc3330646027c57e8ae515f229a457a85430e0a3fec0de838f018a07bc33687e70fc6445c3bf87690fe62c0c1868291068a2bda04fc36306660c8c3278119013e0df446b8aed14ee2c2458981ef22d61df486a48d78c9e1c147fd90110fce056c40991c71609027e32783230cc2027c5768a77161207bc727409f8e0a3fec28d809e868f1bb41cd83330f0a22342fd8b2315d629c45838afb0a861c141c781ef0cda0d1c7d78f5316522c44320c6a71aa90d1e4468aeb0dda0e6c1998b070f0a29c40f7860d16320314071860b0c12235c1918399147a13c40de8b070cda2234575838f0e0a150c57d83630de617ec37a8e3d16520df4588815b21320afc86a834704c62c843bd8559163e203c287847d0d1a190454248c39b5e22343768aef16762cd459284ed0e0a0e6c39e8323066629e45858aff03de19b4327868d102e203c3f5877b1ff643545208f5316290aee07186090c160aec44688c320d5272e4e5922115d146d60c0869d8d3a3f72835c60b0c12223407182bb20d63ffa8d5c3a9074a425c46d5199836e03ca8c4c1b701e1447673c8e351c9e082c8ef4b0386fa2c0a461c8c30552224a835d1891181416628f9210939f273c57550098dfa40221a3c2bf0fce1f8c3bf878b21aa0a341a34daf8dda1cf444686ed07360cfc2e38daea01306f471e4f9582b60d9c7dc4f6788a203c22c8d1e90b222c0a738c1cd03a20c6a729c5df228d38f61ba851d0c9a375690e85589b9b42fc1b7815b20b1371e1558aec9b8b0cc41cd4daf95e20aac53d4d139f360602643c6fd0c961a325c7c43d0c3d2df64e9858e965736bc2488d9c959318846d94aa99eae3e52542c6470c8904fe26c84d5027e0f0a4e9c3a9074a1352446c6051119274647688ef0b1d238e47088e30b1d235e46a88d70b1d26de17c8e3491230b9c6f4488da2ca183c40ad1c522ca172c8cb47e98ed62cdc2728b2e8ed713c42748b2a8e6f171c8e145c3839e07348d4452d8de61bdc37691f3102a11e610e8dc687cb04f426d430f88f23f42183c6d10cc10aee420883f0b1d08ee6438b3a830f39c46ea416182d20672096c64d0e0a486a071c1610c1e15d42b986ed0f0a45941cd83990666038c296837d049a0b3c09682bb030e08ec151892d16c90aee15d82a3125a2d0a15dc785125a2a6a0c3c12d0dda14b40b0860f01c617341cd857506660e641be82cf0ae609343c282bb060e061c4968ab0860f0ccc3c2892d15490aee3c2892d151104b60b0860f01c645943c2812d0fd108ee0328a8d1552061c55a412d8a861bb41cc852d06fa3ebc071836307360ccc0b087850c1a17ec382812d071e0a8c15d8a951522289454980c5037a056c11d84f1087215743f187690f161ca41488307068d0aee0b087850dda0e6c19980e30a5a0e641be860f0ae609342ba82cf025a371415182a5136626d40c3c23b057e394c134826f1b9a3efc689412d8dda0e64296837d1f5e)))) (q (q (ReplayFast.packedGroup 6 0xf8c1ed8c40a38b011c05e51c3895e319203fc5490a8a01fc2ee83faa3270fcc8c991a083b73d7c32981daa33715242a2919a9f9712e47e551a18a8a150c8d047bd8a8a151c318846e8a4315142a38631093214843de846e8a4315142a186bd093214828dec087005546d6042802aa01715142a3849d0c62402c3cb51a18d7a1482805d00b08dd0fce2a485450baa0fca8cdc07d07e9464e1a187d6a2fb0414015448589fa1224242867920e545be0358150a2bf17541fc51558e0e0fda88ac04300a645522ddc05f0b753cee79d82069cc3445417d82e51ae132ce73083d71965457669683cd1a6516ee2dd83c2a10b0d5484251159a9e0b9c6f04f6b8c1e3dac88a829aa2b345644bf89a30c9e24da8acc63f12fa193448e511d853a034c102463f8c96483a31dc63f0c761be288ac0cf04a13d4637e86a717263d4436250f388ae18b286ac5a70cc93b467688ed9093a3b0285ad10d1ee2442229ac53522cd1576383855c880b101421a509f8cea0cfc09b90731f32053c0208f9c8abb06fc225855ca13319d426d448389061432843c5b70df141c638c90b8884310848385083a08a0a7c30b89ce82cb048c08f9017037205940ab506ba0d6019283ed0d70056405c029829ea0e30194563865315c541ae2e685c715390a860e682a0803b005400e8076a0d3131c8ac84c0a0bf04d40a5500f874e1042188c58106213fee270897c9f6314e48b34fa18afa184a7cec05500ed3e4e56385c7158924ce0dd8377012e24ca36dc53b0db533060a090771eea38f46604f8b8176068a75ec6f30dd2189a759c7110ac939ee2ea826921c5399e1eb8f249cc70f7475e42c9820e0b22184c6070611120633c84809caf167c879430f8cf20c3a657c681195d38f62dd92048b6b16d48d045598e0a15626eac0ed0c5136fe07682889b630f741e98efe86af02341ab810b02e936be1ed8ee29ad301548ba4d5f900e358425584911b6114260d985088fb71f6c3ce4d55811e140c0ba42018b6a080269cc80b19c934d6839880a9a4317542eb8e5695cb47040a84a8595ca2a1268ad1c1029931d61e68c749a2317342e58bce905b1bdc0848fe4809b01344164d09839e072c1414c89844a087464444a1894212cc24f8ed289433b142508ebe99d733ac648820f194533ae11082171b7d334e565897d09c22622565c4e909de25c254fd199153e03cc8b686129017202c27484f1159532de6698cb307b632da669c3e71cc532e67ab8150993734141e78d06992b34241348d3904ce3422643c6f50b6604fc4e74c7782ba144c8af4c1d814a34d25c2c0b708252df608784c2903f3edc40f8b9296c31de48b54b2f999a037c6914b29861e2df2592c7052229299e0d981b701263d5a2efc6f70bbe094c533808903711e4e1c5866d064e0afc37387830f262c868c081ab06952c7e32584ed0a3241ba3c6c2bf0fee1e3485f4b1d8c86425a58cc375174d2c461568b56960f0e1429d86d881cb03941fb46d38a521b4a582c70122f92c0e326864f141d2bee8b3840f1f512be608284be95ef34441468d1486430ab45b0422b863a08ac1904a67811a299a574c03d0072366a30cc5810b0e1862564c63905a129be9018ac905c629ba573c62523dd2b961ee83e9199d2a1677183e119a529be3108eac94cf177c1294a5d99d60f847844a4f816603ba51dc02105a5273e2d983be87cb274c1f249cb839e072c14248d78a5a235c4cb452d89e214b24e3c0b701e9260e274852d130613bc8468bc29373139452e48d789ca2622296c4e913090aee0de920c849b1bdc3768605057614b4126861507320e6c19981472292271c8e7805111ae00fc03b48d78dda027c46b839a849b14b415d8605013e1bdc3768f970c1a0e641cd8147049a00fc4dc89cb01b248024e5c6f71393020c04081b8937300fc37b801923c60142126c6050576027c7cb86090dda0e64296839b028e093446bce1919fd14b615d86050dda14b430b860f0c2a0e641cd833311ae3acc4dc90cf1f4247642d749b99372081246bc60511ad271e37b8295052e399a46bc0e303ca027c461cc6d07d23d32126c6f7049a48647c9488d801e004406c481782160d44166461380b20f0a296c605057614b404f8f970c12451c07186ed03ca0e64305860d0dee1ee41df83c3026e003c00c8059240114b604f8f9701c607943048c6d07d2485a15dc2bb0dda403a22accb919350aee30282bb0a5a115440b452d81c6181415d861b013e0ac437b86ed03ca205c30a80cb0b8603bc05880a51186184c296888c9187185404f86f70dda22bc446c3991eae3e2c44681b88c27032c30a86ed01c618140f2809f0c261e241cc8f8b111b473c14a87b88c27032c07785c30c26185430b86ed01c618140f2809f05621bdc1df839b0732223427387b904720a5412891cf06fa18bc0dc8f570b12197c901889d04d239ea446c09f0dee22a47ab87b9239a06e240bc605192a027a408c5df049d184615f905e857718145ba881108aa181404f881720d21bb41cd8333013e038c03881e700d613c415d888d0c22485a446c5fb0dea45d4839888c90232dd440880cb01de02c405288c30c2a18143768f8b0731230e071860503ca027c3dc82950b86032c37b86ed0732473c0dc8f5707aa22cc0ea892a9023181404f9069013e181440b80e303ca) (q (ReplayFast.packedGroup 6 0x2aca23fca250ec6289a15bc9c3136226943a085c7136a26fc1bc9026848f010c144837900cd06962db868121d105fe71e912d00aa0e945ba847f02fe0adc3cd873b1042033403881a522d224145b38b43048e2d4439c8773169520860d28aed05622d8a3cdc17f05460aac15b847f019a2dd40388e3d225a01541d281a50e762cd44c99169048e2f7c5c48ba50e722e643b9c1350666488418f473b82fe0adc71e873b09e220ac23c473ba2c611fa366c33306310ade0bf847f16ea459415b8b690546458c59d42b788fe45940bf82b10556458c578424786f20e6412382b6899f1e240dc84cf159905fe23f845102fd063e5148a330e72289a0bfc47f019a2dd48b2805501e205fc1e285b3086245f406680f1016e15c406680f100e220840f3840d0abe202c5738dd914f105fe23f80cd01e202545ba807122ca01541d2873b0dd61bd434084d10aca10c48be8789205e0e6c1cc832302920d8c0c7840d09821b340bf8a8d15be0a9c53d417f8b8e28bc56c8aa715662a7456281bd02fd1b360b586cc8e7704dc23f80cd01e22dd40389165225a01541d289c91fa20424366c02b1162171c45b447fa23e01541e1857b0b6e1b3407580e7018e0e94188807108fe4312366c055078616dc8ba911f06222dd48b28e3d225a0e943b986cd15fa15c409b80711ff21e243f08dbd02aa41043cd8fd108f21184084802b139205bc07884370e762c4c38686f90d3e33fc2788b3316762cac5214b1399fe13c40328b17167e1d04521473b826e01c47e88109005627248b4828107221cea57ec13700e22bf421b80f1139242847e84afd8ae201c43c4879b1ff2345c6de80ed24522bf48b48cff1b8e2cd257ec3331fa21ff439d86e907220a047a5835b15fa2cdc59c8b130e722c223b9c055078616dc88f917506222dd40389165225a0e943c4879b0d9a01c43c4904102aa04dc3f0857d0ae23f442308109005612244e4808f02de03c421b87730e763eec1c983331ff2480c1408cff232d3eee09b8391029e12e420b4a75837a144c8034773a2d21c340f286f90d3e33fc53c8a2114ee2cac53a46cd8e323ecc2a5873b0d9a1be239dc13700e21be43c487e11f76489c39d447f9fa211fc3b944cf8256133a7e3c51d037a3f1a916c451223d0d562f0835504a536f61118dbca4570d0c20d8348a453084c10e8cfca44f1e2437c816f1f7539863068d688c3b398430e5225937a0ab4544517d807e0084011917ca44736d46ab82e51af10d1e17882e91df108ee1a3823aa4431bac1cd44f989f2150290fc333243d160e2b98582a43f45a4901521d9576110456c521b821e3dd28dec52f1ed145f602a83a5005646f48be4e299c1e38a424f8d56a42f16642cb85931c2548561c18392a4231a1c71a520f88961d02906cb8917ba2e645ef8739174948163769018a4072a745708ab315be1ce455351fd951a0ab44e04acf89da137c56751e3885a104a882c70d2209475675f84931d8907ae13c81eaa36b1b4486a4db984f2386211ec23d1b6612a46dc423d895612cc79b400984ba00220f8c1cf00aa0e9401f91b480130a342eb81f1001208f28e9c22d21bd3726109821d1b91026e07081790135460629d84c69b8308741098dc09b8708741098dc2a2fb0204218516b8452079a6dec21d042636f28aac6851bf142be3218f82a08704dc33a84d8a00b06fc80250358e12407a74ac38d0cda1fd23b6c68123a5187630e8e148ec70d8c1bc8385145200c451942b9884a45da03dc2130c4209bc03d87630eda0ae26cac4250b7535be17282f705f635ba6becd7d05c60bd474a4d7d9b2a0b746be46c986ea19343644fff82b60dbc0c14f0d8e26478a58ecb1d1f052cae0de851322aa410c27a4067802200fc021806686971884799407b851a01ea185c54f20690b16207828883db0e1481341ab857e1f9c3f1877f0f160d2c16281ab04720c2c0f6829a8ce31c54879466f8f161474353815b17260dbc86c90d3103242bc3378671038d2c061c48398952f01048be47c58f8a1f9227bc3f7208613da316c44f0c59203e1bc8fb28f931c5c1ca479388823eda36cc6af0db11e3e1c28fe68ef73efc3fc47758ae215f4332473986d200c219ac71306691c9e12580890f911b0e54b8aa08c3b074c7308ea105c6367a08dc11b1e010a860e782a0894f41040cd449d9ffe189a186c59f0e4e395a17ec04122f606347be41c5838a36cc789849f1e5d071659584ab092a3c32026c1c5009906be7c790fa82bf1c04580411b9e4a127478f4031864e0afc33686a70dfa19343bd8775101e20748b582fd23aa1b143618039094e164c0d7878f217e0d2c16281ad02be175c13087930c3a046c0188738835f193435386fd057e0c9c3bd881d0d861b14287866d101e1dd48b591d505fa04443bf830d2302083c09581af0f2617ec30e84f123fa480619d814ea3fb459c56c8b218e2e189a3bdc77b0f162c825b0c2bf217e04645b0878ea3e738f406b85baa0df14740de906e8e87185437c417182e21d0a8dec03f237930ce1c19026980330cc61684b11801416e82d86c4a3df1bac7e84335866a0e5a8f4c1730d6e0d728f1c33f072d477e2e38bd68e8705b4015440188021d0a8edc4d709aa06dc37a8432a3b314cc5d6472f82e61cba8ebc52f0a09473635886b50b1d472e06680f0a393) (ReplayFast.packedGroup 6 0x23cc2a480c301ca413c465838d125e238c2208fb70fc60844394812b025e1cf446d82af8dd61372108c3a7075205740ad88df0e5e233a072c2b1030623cc0bb8025002e02f428780e50562224c15a80e111d615fc2c285770b12408c471801f074e0ea48b2826313a208147b5872f118e474446f40e59126405458b88d3018623cc0dd85890aee16142bf82b511d6408c47184410e020394108821b19fa098c2c6418385622c5c0c190230cde20e415788ae9073025c0bb8025002e02f40dd850f1072030c2208841202a025c1d28c9b04d22c3a420c0e5055e1c0445f4839855e2292337c78503070ac40bb8025002e02f42878b1710720acc04b8177074e0ea44b589a110820ddc0c1898f0e5e19bc4ac89950d4e3f1c12e881e830706ec0ae81831f361f9485e892f132920e641c82b090830e9c41ec437082520e615982af11651c160bb8f69004a005c8b480bd0e0a364c80a80250b0a35741288cfe8e0b0ac481a870d0e7a3bf2355c70d07350e2e1c28fb285630ac442e902307161aac29c88388d5721047d98577004a161400b8177017a1aac434837d04a23d6c67f46ab802e05dc42088610b1200a42bb86bb0bd614cc42988450252199408c920a8cdf1c64580438b856221747d983631fae0c8c38c90b9207a0e1441c884d108a21a429988530ca62d84199884885630ac4715886085630ac48b2886485631c1c2878705107206f458b8851087e0fdc3f585ff0a920e941d48e95109a0e2c15888410cde1fd4336866b1092425c42a466f8d4e45a443442b19d2a21341c587070a1e1c1441c81bd162e214421f83f70fca20247cd87eb0fc617fc2a4828b073a0ac441e904f109219bc33688690fea14bc35588589d2b1c1c2878705107206f458b8851087e0fdc3f585ff0a9240f44208f53056220f48278e9510913d4e1d483a70e5e21640ae86a510d221141b890110a76214a382cb1710a2152428783a707524014424838d201e2194382866d1ea621842ff843f1f761f8c3f9869f22162164352853f10d13eee38284f10aa93d4e38b8faf1ea60e647dd8868a01f42cc2bb801703d21c4c012858521723d4c1cc884104a2066467f5005a00a3e344325005a09e20f413185c910c13eee1b18849109a00c44224387870e3f9a4c8c99113313da68b38b171c56117c8074f678dd214127a5c441089625aa7a1c6e90731264628989909dfb224c730c2b511d537a61d383a92221371e7db87410585364e386873c9abb1c341be839890ff21fc28b851d131921fe441851110fd2f7e5ef851f0a3a25d25efc87b0a32220a5d2c45f0825274e33a89d2961f0e945874b998232194c82c4b3386de434a3b5c6590ed52cae1d383a90d5a475a58bc617074a0e9c06b8434962716242bb866495fb0e941d48aed826e135a513c3a909d613bc270899720862612217c60d085d22360b485069043035c36e479b9e860e623a1c2f71bd11cee893864302163da224ec5710afa1272280c3392099098e38b824786660e6a067c0cf15b613bc56140cf89e213ac563402d805a38ac067417fa08a418c88f40cf805a098c0bf912d00aa091c83184cf223e0f0c8ba81b5036e032c2be85b705361c94009803f0082033c12082d30eda09042be857122ca45a4901865f0a021c6422f90330e7514062be9169048215ec3a186b909b213ec2808416819f44b402a802d099e032c0da8725008200fc009906322ea0a6c1e185b70afa033c13191650f360b444108743210a0e62410c57d0ae21c64386845f140e197c64a8fd914d11f2e70a8ec505de367a39dca9d0c57171c03245d19b26381417d8efc8b6b13fc17b8d7c89ff13fc6ae82e11a9113fe16f82f91bd9133e8319175053d098e0218f9d019620ac7fc85710392056413d8f6682ff05fc123d0451eaa05040d2802d0b7605642da91f3225a01541d284d9048e01dc020915a848f01c40dc8109011a41f20bfc02d225a01548318dbd223e0f0c8ba85710afa16dc14f81b501961c940a480131fa205fc22f82470a6a42ec299865f098d091e831817f08be1224293916682ff345c50391e10abd00b602a8e3d02fe01dc131873b1f2e4774021803f245200b46e48289050a091c1bc90ef0af6133c6e181c9056a106c85a44cf84aa010c01f92291b92485c142806721de17442bd8dc30be6072403e922b0ff5098e8b2817f04c647f439d8ade84c705fc131824d1642477223fc63b0911098e02a817f00ee010c01f8263056f0e0c14442639c7a05fc3cd916900aa01dc0098011225a0adc26787cb06f211fc31581bb15ba2a3c55b8aab15421c641c782ad0182056c15f832715c2098c8b38e6121a213fc56847cba04e3ecc338d22515b118ae0bf82b7099e015403b8013002244b43158ab115061c647eb82ad243e459c73090d1223e13fe1e1888d0f1216dc0ba84ff0df118ae0bf82b7099e38f43cd805500ee00fc021828906c619c40188a9b14fe0ab43158a9c8f3704d41998773834a0c7a338c17f056e133c5528a811fae0ab490f862b9cc219c2267d169138626f44d88fb31fae0de419989b50e7226ca15bc17f22d2133c15b8445086e26fc730862a899f01540bf807722d200fc89683af0e76111c267888d0ec710ac8f1473b9cc22c82267c4f10b8e401457091f9153a1f9c3e584cf145e41b43a08ad502e6))) (q (q (ReplayFast.packedGroup 6 0x1a6e1e68e1a8b33210433783a5074e0ea406d85991c1e388470d8feb0792388c0768d0d006e01f404c87350f461d248c84695874e0ea44b98de9111a14144bf86e90a962f7a2ccc8410fa619bc03a884501b60e941d383a9109a1a6c1e883cd0b32087c73b8f071e1603b4279915d11561a546f4851f117d1a6e3378075108a16242bb83a7075221247838f0b09e6087c45388ab097e37a4282869b0cbd21262d2803d109121361d283a91e023c7c2d2803d092e212610f90f68fa7210433785890aee0e941d383a9029213044248f011e3e368c8bc84970fa625cc7928b2b0cc921261d283a90cde051c26b8149098221241e68f0b0936366a424c075114e25c41d88961162e404c23c4845874a1e9a420c3a51e220f3479048398b1215dc2468665055d206617b82f51b691fae09284c08f9300a400b83a70d7614ec0948da9231e36ca3cdc66f0f273b040a48d9a8f2300a400b83a9091a3fac7148129032e38c23c0c029002e460a3a4c59d1c651ca61d383a91e4e127c6d4470586461f2237bc59f1e25190638086408cdf0e94672439586c61c4c1ca45fd89861b44260458d897a105a27fc6d10cc913362bb801703d110be2d28dee862b1bc4374869685830e0c78642af8752358478a82819b6a127c798412d899a13d2095c3a5074e10ba072c4571d6500c601880e5025604b2123c0b7050104b62c48029025a40f416980cb003e15dc012857f002e0e9c1d491650306197c12381e9040a46a414f82390dda1bdc379839907360d8c13e87f9028e05240dc84c302ea4564282850f05820abc03242c1874a0ac66a883cd0c390abe43a89371ea2245a123c0cb0e7a2e1c2fe86ed04fa4062096c577002e3d6c0968211867601d411b412d83324064065829f025a007c2bf8205038f0ccc0c1834f072506ae43f8991111506668b2824c825b00942c2838904a248141cc412b81ca00c45958fad06fa00942c2916904a2406437b80cb16de1c341cd80290afe05d40dc873d0629039601880cb0b1200a4012858501ca42c409582d10b1a071c859812c825703940128585209e3e34095837b025b094412690188257032c01280e52162007c2c2857f07320e4c37691072032071c12840e58afe485419980cb2172293c90a86ed22920a7a018cf69056200c40728e2b025604b44958199056a22720ccc2b1025a24ac2878faf216624dc032866d03320acc46341998dfe2c5c48c85ff0a9240f48388917124643643f18faa825b0ac428783a7075204b429c8199207a0e0c90a8faf21720c8c37486ed0e26442c0d58b87117d06ae0d58739170e228a0d5c99d132e256c5d18fab06d206aa0ccc12d0b120c1401482d10332224c7d790b311e623bc39c88cf038f0dec3cd41998a7e14e415885310a7a0acc4d088b3132a263c4bd8373216606fc3528b1f133904b629c801f060a15fc10482050aee005c0f4858900520b44158812d03aa39841c1921521721c4c64481491f5e197c0cacd6f1af904b618282090aee005c0f4858900520b440968195033214fc29e866509fe0b5419f91591c0d04b658b83a7174904ae1588e2b110e04ac15a886c82570cec1588e2b110e2c5c43c844310ea143c2bb80250b0a005c095888b1aba1e3c1288f5b10e202f467f412b9fae220c1d4839b21660e4c375888906c60c9c09684e71fa221f2072c0311ed20ac42878577004a161400b80e50256071c123819906f60e0c1288f5b19fe0842123c577002e091c7ad8211066616242bb894b12260dcc786833b0cbe252444f864d03aa381a123c589005240f41cc82d3048e1c4c8388c3305820abc199894685830ccc4a142af9f561f944048333129624e44a486a706d23f72123c1831225084619988ca838f48542bb80171eb6162401480250b0a0e4c0cc837b04a20b4c67f8183119504ae2c4802910ee0ccc8c6812b207a0b4c0c1412b910e0acc43840e58e1a3ebc123887680633da438280e5207a0ac458b8031018625bc4a691650256246439c896c80632c5c072903d0562143c018812b8376143c2c4802922ca0b4c0958183127625244a5891312721bf432686a706de2e64362893d10461fac2958533128242f44a14183866604d4910831c825700a41d383a902aa05740ad89531272143419981351e9d00c658b812b207a0e9c1d4838d006205540ae815b12a6257c4a6850d22ca1a7c374891712b60dd437e866d1fba20743f985ff203e2562095c3a50752151c2a48aed12c500c6182903d03762c5c00f857f03061fbc8b281c7025604bc15780310422081441c4031a2ca19bc1b782c1006224643c989228583265c3c9896c855f0e941d484d712a1071e2c485770cbe0e3439481b10e7e1e043c881c712be245c1ba8fb90302253c0888ff4838f071c49b89a3064e47c20e3c825071a2c5c145839d0d4e0dbc7ff8b93217e0afc160891900ca1bf43368b3310321b9c30181c683070e34182903d03762c5c00f857f0e9204ac0978183040a20e48b282af123e254439c89889073007c2bb8017117e07a403b8c888cdf4594097812b1f660d8c157891f12a200c44c442af874a0ea426b41838422060c1d283a9125e1cf4157898484230e941d4898b055e1cf20c1c3a507521e1439e8f4b0dd6137448f874112a1039615881bb162e16242bb85850afe0e941d4818311a6) (ReplayFast.packedGroup 6 0x3633b831a8007000412a8577002e3d6a000c66f0002000c00680dd045a08a47608e4701b63c5434c868711de019417680fb1dc5036e00680010cde03741148e47000615dc00b80db1eb603ee789827900f6399206dc00d000219bc06e822d0b120e5406d400d874a0e9c00683cd1e31036e7f38fc2801b165c001807d000219bc01483a5074e0ea406d80dd045a003489d87fb10020d0c3d0915f232212341e68f1f22f23ba487a91851b450376266800081b70e941e68f228017059c1ac4003800215dc00b81e9000219bc01283a7075208b411480031e0e3c2c6968ec11c8e002c06d8f0901ba422c207888d1e2213cc46f40dd84fe09ec3828f131cca188414680311215036e00183a501330f44780400b874a3c0433780ed07a23c22001c0010cde08b41d2915d001a0abc00085771f910006000800300160f6c10f400b80060f340018037001619bc2c48029003e005c1d283a707523c6478f8e1b1d9201f406e809901b601dc0a48209066e368c168849f023a3a9206ec003074a386c2d2800b1d920ea478f866f0e6a1e8c87a81491b4502761ed8e7680170c8c00680dd001607642b480dd000600041d4803d043237bc3a9875b0e661e8404e86bb01f63bdc3688f370c623cba04ec56900060eb41a1856d0ad6000c000850f073a0e941d4811b1e3e0f24795840f1a7601f41a483f9013a02641da815d0d5213d40dd871b0faa0454801411b8c62077a06ec00300020e9c7108eef0b4a00f410c8def0eb61e841d6848d0f021ca2005c323001a000c1d2800b02360c1434d8003006e0e740e185a5043237bc3a9875b06861fc439987a101b90c160018001065a169401e8304865b0e9470d8d0d0792103c71143058d76000c0008305231e3e4407d4305874a3c8c1e4830481f7000c8c783ad100603ec3ae82191bdd0c16796840f1a81046e0058323001a000c000839d03b2070c2d2803d043237bc3a9875b06861fc439987a101ba046a157c3cd1dd1046e2c48577074a0ea41d6848d043e0f24332811a843f0f341d28d33081e3c7206ec0030002143c1d283a900fa027404c83f9069206ec21e80dd02ba0ecc30184231e3e1ecc87a8d1283b31d2400140fb8f223802005c5d51c66000c191800d0baa03ec2b3803d043237bc3ad87570f423e3c00582f105de000c00083ad03b2077e24685890aee20e433287811df103ee1d48f2e8017077c0058003043200f42b38def0eb21e1c3a983430bb2176c2ea80010a1e439423483f50a9203ea0efc003007a159c10c8def0ea61eec000850f0baa176c2ec87590f0e071407d41d98a7e1f2207dc0fb03b20c8c006801f0afe00c4197832d0cda0c141cd87f7040e1c3440486c7046222fa0ecc3230df60e6a0e2c5470a8a11d207dc38d065900361b18392800703ec1d48f0b0006119c0e280011c1e07640e183a71e0e19bc1ce8f130292167c2ea8ec1043e1fc43a98470800707140008e0f01f6123401483a11c1e3c4c0e2800101f607641ce83a51e020e9c78383a91e16000c2ea848d0052003403e82ae800717542cf800b000611ac0ef849b0ea60ecc1a183fa874300d4157cf391a5900360e182af076a0ec4006871b0f861d4c1d042af83860fec15787af0f560ee43ae87bf0743440423a42af801a1ebc1fd41c580020e9478083a71e0e0ea47858e0f01f6076457481c5055d0e561ca8ee2843f0e942d68f00838b12342c48577073a0ea433189d3038a247c1db84650935076624681d91b360abc41c82f50da23b8a0ecc66f0f02052477182e91d8103ee707866f01f6076416b82e30f25076670786f707523c2c07d80fd0c6a383c0e183a71e0e0e94780839d03b22ba40ef87530f7643f41d183b707720fc43f841d987523c2c07d86351c1e070c1d38f07074a3c041ce83a11d8216b410f81d9108a1d4a1d0c1490cdd03ee70783a91e160e9c78383a51e020e7474d846d1e2a03ec1d082f10f350e861ce83a51e020e9c78383a91e16383c74d846d1e2a03ec31885a30386162401482d105a6425c1a0891f076e0e8473285891d3600a4169834f1b3619bc239c149072511c610c81d881f718c42d181c3007211c407d87530eba1eec1d18473076e0ee43a883f187e21c6a236c001092e366c7078ae90b1200a42bb83a5074e0ea416882d3212e1cbc24c915708da0bbc19c8ec088db0ea41d3872f1e163c1c1d28f01073a248448f846d076e3c4c24dc1c30b3e175485581de8933383c0e183a91e160e9c78383a51e0200041ce86d11dc63c4c17a859f0baa248448f81df08da0edc85544978b1200a42bb8017097a46bc33240018cde16241d283a7075221042cc84971e023c1c7858e0f09e6000434a84bf0982050c0a484d71d82126417482d71dc63a6c3b791390a0e0d041a789811cca0ec43b24499874a0e9c1d48921123e141c28283b1036a1bcc21a891880031bdc1d48f0b003e005c3378077091a126478a849b1b36213474d80fd02923d24104884900020ea478583a71e0e13cc1d28f0105ae18d40ec875306861eec23a83b107e9212600f80170cde12341d28f0100ee08246f787530b5a21344248e9a909b15dc85990909093070c1d48f0b074e3c1c1ce8635108b1fc42ea8f12892f21041d283a9108a125c1e68f1e908b005c00f866f0b3201dc10487490fa716948904749874a)) (q (ReplayFast.packedGroup 6 0x5c0004003804a1614018824f0005045603a814a80fb181c148401f86de4032001c0170002000c6ec401795fa005c08e811b2186007c4ca80298e1e446200fc11d002e046c861812b022a2664491821b003e220c03e85470b1200a41d383a903621bfc096872f0a0a2554169869f1fe6250c339878c825b047400b811b218604ac08a89990dfe06c400f888312460dd41d484bf0c8e086c03e8547035626340ae86a51fa6208c40e8795025a1fca095c11d002e046c861897509c201f208dc11b19a50476272807c822b005c3b5407d803e005c1d383a910fa01f44b884bf0982191c088891f022a26140de811d0cb2262c28e870106ea484c4c0872f12a244e46e68ff3057e24fa08ec07d12e2046e46b81158752005c25f85890aee430c29a865e80fb005c27591671309007e00f8115002e430c0e184e1002e430c08a811c803f045400f807c822b005c1d487ea80fb01f47d88984803f13a47fd401795fa007c57d801681b7475425484911da5030e0d9814e80fb25c42768988802f459400b855315fa235a00bc0170a662bf400fd16511ad005e0618017022a036c2748218802f036c00f8589005215dc00b91850a6e01f416881e9066e413208ac4e101b72bf408d40c3944e25d200fc0db09ca077c08a80db0992007c15e88d7144e1c3c4ba8ff30a7a14ac4a18883131a04bc0ae80c30256259c1d883e3074a0f7477f40c38436151c21b844f08b6259c42e83b10376030c3a687b70612407c48341df822a036c00f81df0416086c0d8854709920af428788d7144e25d47f9853b0a56250c4cc898d0ce61bfc35287f7101208fc7e98647067e1a6211fc3631e19086e1c78031120d082e27280da83bf045406d84e513290766144828506f2094a0d8c5ff0c02259c58b8906822b036c00f8537057a14cc03ec4e109d2143c4be897f0a72149c7f98eb303b206c449e845908ae11340ae86a5071a04bc429897b12c206ec37f80c30bfe01f206dcafd022a261406d811b92e213bc4c48eb308ae25c427789891d66261c22c8855055a046a08ac0db09d625c206dd1650a66235a00fcafd01b6007c43e853d12e214e4513401f81b6007c0ef81150a7a1394441411584360454105421b8436137c29f887a843714fc44141159e1a045426f84e3132d045678686bb10f604544be420b9332137c4bf41158b1215dc34184e712ea049408a41df8a6614e40ecc4e110f506c62708972822b197c7fa40db81b62bf408a852c823700c448041158a662b2a06dcafd003e045406d801f023606c40bb85890052005c7da820b0252076419982d083b3076417a81de84173c3403241b18a66036a08dc0db003e14cc0bb811b036200a400b897d0a6e2c4c48e8129041506c60148017075212340d884910252363210ccf0d12f9070e513897083630ea424a84ab1dc1046e1d283a91dc2132c76f40db95fa007c06d41159e1a262206dcf0d11ad01f62a281b10e961fd43e8812c803f2bf408d81150b1200a42bb801f0f0225c403e897d01b619940e1420b8b1200a40e1c3a50a020b440e183cb1aa1036e08a801f12e214dc08e407d9596007e2c4857701b61a0c00f8ff50da2197a00fc0db032e007c43e84e70431007e08d8029097a036c08a8589003e15fc018807d040e0b4410d833b047e0cb46f68e3f041622a211fc11b01b61934274853b1315086e2c4802905a20e9410d86890609086e2c4802905a23a2c1968327127d01f601484bd02220d8c2c483a707520ccc615818305a6332c03e834f06f246ac4c5864d04361cbc4c0868d065606ec454807510a9086e6fc8e5d04be348a06dc0db047e05242c4801f0afe0cec199833f006222ec10285611292262448781df03de086c650423f81b63fd436885890aee087e19f865e81b7046c08a83630b1200a41d383a90a7a087c16882d30e5e01f44c486770a02260443e815d074e044425e8697218e1bec4c2883d14e901f62c4802905a60d3c1a083a5047e036c146831b06720d241ca807d1a3a0bbc67b4395874a0e9c6d082ef1d8d0d2672a82ef1ac50ce61d28eb905de365a18dc3a507ba3822146c3a909960a3418d83a707520bbc67c8d991b4e01f46b2423f8b1200a4169834f06820e9c1d48339047e132c7948d3d1c5e39d403e8f0e847f0e941d38f1b1a6e3c1470f8e6d00fb01f401a85a504be177411f83ac86730e941d383390692168c1788ec71a3a395475c807d2322097c2ee823f847e1e621a4c3a5074e382470b8dd31a0e16848c887991eca096c7bd43398752132c14682f1063738346858dd70ec238b2146c3a907963afa10fc11b074a0ea418d828d03be12f419682f1043d0cb61d283a91d56132c753431ba2ca2622182ce7f07963a02146c3a5075207640ef82ef043f3a042658e8483bf0e941d48de70996378a0ecc3a5075235dc2658d728237045408d81d903bd0866299888283bf2bf448f41d98b1200a40ec82d109d213940328923067219dc86341d983860e941d484e90796378c7518d1b1d4e169431886572321070e1d283a91d32132c74b411d89ca25d208dc589005215dc36880db0cbe046c28082d0823716242bb83a90cbe274c48f811b09960f7474c411b874a0f7474b4115891a00a400b83a9022a460c6af4115891a16242bb84fe81f709d470040dd84ea347a06dc4bd0f01) (ReplayFast.packedGroup 6 0xe3c41b884f1062216c42581bd0a920314303817310ae057428984df107e0df443388431f6e1c0484a86a5160a41b43f1849514ea17b42f487f3009b19241d183ef022e044c2d8804c89bf0de404f41c189e6039400e800309ea0aa426f81c10f0a22b226fc78510d5070600184f50552137c12a80e5005207043a08785117907060e08935106a27d227ac4df09e6007441b885b0052210c3a0886689bf137c07244f381ca027c1c184df8e2e1cf414640e5813e000c42f80e5110a0a941c188e681cb00744c9885f013e000c15288e7070a0de44cf89270e82255a00ec003003a217c26f899f05523f5c07288b1067a0cc44ab899b128a1ce449340e5813e000c1bc80e489bf007442f80030052039615288e6803b24b47d880e50f0a00740ea889881cb15e42c584df01ca197a26fc1d10396137c22b8fd889bf1c54013801520aa04a226ec3b10299133629881691eed132e02e91708993145c49944a7816a14f424ec4670339093e04885e3049d126e70382e71bbd126606a802a892f06fc58f42a18d4e0a82056c0a1015a0ec224ac15d037a13da221c443237d124635686d489071bbc37681b91e7a04d41d8917f040d11f62d990868003000424e44758002419a238c001152d11b600091cc82e300040b8446b8002129a234c00120f9119e000904082cb00040b24465800232e222dc00122c110fe0008c1c885f0004533442380021f8220fc00120710fee00090c087f3000433343f7800243120abc00102ad0fd6000908c87e3000474343c980022d1a1dcc001105d0ede000880c876b00047ed43b380023e7a09cc00102710ec60008f56827b000409e402b800200aa1d4c0010b1d0e9e7ac91fe874b00048bf8aa921150e8e0e881cb039a0bec8f343a1837a1902018c1bd00610e761b185b4825b13940964395807a10ba1c6c33320bd0db6099916e82db05b4241411d810a04721b2d1c918110d768e48c3c86b7472462e4359a392305a1a4d1c917e90ce68e48c5e865b4724628431ba392316a18ac0010516000c80b4309837a401a03ec4e500f90bfe380873685231c04853424784fa46c20f7c59d0bdd04be0668430813f3eb40e881cf052204bc5c38309111e07bc1ad86e9013d07be148812f0612000c17f8b87111e07bc0e881cd119a091c46282bf1c750bfe1489027025e0a0417f4309860a2e1c1489027025e000c45882a311cd0c16153800285ff000c4a282a711910a465c382908543056c5cc42919a120a368c38002850307440e686cc813f000c2c581d1039615e40e688f11e1a0e5c476865f118a0ccc32688c903de38fc72182dd1b95000e00181cd039e46a404f4247848e231448a836d1269091e123836906e62332123c8f106ca2572106c137213107560e581cd191102fe6ad82d91bd5027e00181d5017e027c140845e813f000c148809f0b86083415084410502217a04fc2470006027c2e190d70c0a20ea04fc291048e000c0e881cd039e435c41382990dda1bcc0da8361051a22c445083991132027c85c838510d61d0445e428d851a000a150c1d5039a073c4138968852302fc0018247115a0a3630290d6850307340e78826848f000c0e681cf104e000c0ea85c3048e0a04106885f088225a2140c1cb039a345a123c0030b8602fc4c982b510b5083605f800303aa091c106885a848f02fc00181d50896110c4b2421f9bca37cc16c8d52841b10fc42741d581ae185c15040bf8006435c37680bf0a95027e159809e817f000c2e190d7039a418c0e78299017e1bd423e81d50dda17ec2b2840f0b16009c0e58581039e149c67f89cb091204fc41f88c911aa234446c84e1171d07563769054838716447024029870a3422001c1d1039a000c36688f680074594014800311f207440e581cf121a070c47a82bf0e720c9c73e8e511bba24441c28e8904c223020e1c90d000623e40e881cb039a0cec47a8895057e1ce448881c3121207b446081d5042636ea0e1c90d0b922252014c00311f223d41b3836900522442097c1cb039e091a014cfaf10e500367a1835a800707440e7800310e6162c2bc88f5001a38441ad89110dd20dd41cb8029025e087c0e881cb1afa381a097c911005221cc47a83750b16072c2bc81cd02923c3419d865f112a390c703820d19ad00a647a864d067e2432006c37911820df448888f503a2073c00188730b16009c0e58579002a003447e8665025204643298d6a801b00343da8904801b0df4488836303a2073c001887302e6240c01486470c9a243419f800d038500a61be891103a2073c001887302e6240c352836320de13c4836890d00521114484400d8f061d1c0e881cd039e1c4c18a800d0d2e0d6c47b86690cea0d8c47f88f518ee04bc84041c382e6240c35287010a2606f43f788250faa0fdc362855b0c8e070c4868fdd11e9070e1f6843702e6240c2a281d1039a073c3898315001a1a5c1b088f70cd21bd40da838d0dce10c420f88fa82e705cc0e1425f8af2162c332423f867e198210dc9c11376139c4de421986ba0d642f091468417400456041df9ac2201c6af8280838707440e786b706c106c61e683d7199d06ae1eb8eb8825b181c17f412b87c20f5c722411d84fa421208dc3cd198d00c628d8f94804b149c35c401786661c341be839680171bd426e400386f6002a000c00304aa))))) (q (q (q (ReplayFast.packedGroup 6 0x17ee2fd82b322822dfa2fdcb0313dd070e31f81c3143e0acc5f041c38c9e18fc5c882b313ed06c61a981b880db01b412a8b871056070c0368255170e3efc0d8426d81c60a7a0e1cb8700da0954415806d04aa2e1c7df826d04d617ea0d8c1b1038517ee8d18d2e8b5f02f400c8f6f0785086610c86870d163be221dc3dd07a63b7a20ec13d22ed0f7e7818cdf079a339a1d2ccb3079a0f8465a41b1887609bc692419f8362067c76f42ff8ed234b214ac4310b7616ba132cab3151628bc56c82ff15c1086675b86851d6907c63598f5a838733541378c7082c7020c05e4139837204e4280412f82d606e2036c25500da058c0f881c3010a17ec10c8265052a09b46fd9063083a0f340978dfd1ad20a7a14ac25500da058c0f881c3010a17ec10c82652296469c0978055099d04be0da812f2115099612a81f1038608640b1806d013e0a4c14a86011bf60e9464883df04c91806136816304aa07c40e1821900da0a54149809f074a452a10cc5fb03e2058c076860104da0862300c1f10bf603b40b1914a8bff006c23445fb8bf6058c2ff826d07b637ea2ffc3db1c2517ee0b18dff04da38921e8cc9707b60f9c649426582c638cc1368e008387058c2fd81c284b310f46a941f19a06058e134826504ce34a41e8806d04b2418c132826904ae397c1338d29010a09542ff8ee5079a0f847758cd51ad207c4845829f02c604be207812e8bff3bcc1f18ef684b3099413482671a5209641e8cee507b60f8477980ed19a90e9601f805307490966134826504ae397c036829304ce34a4042809f04aa3b941e683e11dd6335402f9045007e422c2338788833f0f84668412f807e0c5408f819e80db01b4097825904da452a12cc06d025e086664883e11bf504be0368d0304aa17fc12c826d1bb6093c72991470af62c8410c80ed025e38940e483d11c3917fe0368d0304aa381412e8dd1049e394c8a3857b16420864076812f1bfe07241e88dfc8bf709641368dda883b0f84648406d84d20994036871d083a03b466a843b87c23b9220ec71d04d2095c13282551cbe394c5908219970e3e5a036c26904ca3bcc03683e719a901b613282690e3a095c7d9841d204e3eb472f8ef307321bb412a824f025e451c389821901ce01b41f885830ba210ea20ecb870c523e5a10cc26904ca095401685fb204e039c1cc86ed086617fc12782191de23bcc7758dc9083a189455d45ff84d2095c1328e5e8bf7409c7cb4219807e014c8a380850af6092c04f802b040e05ac16382188bdf119c0dc45ed820600aa0aec15d0d4a416a2edc3b1029d0d161a285da8bd341cc3f445e185de0bcc71a45dd82ea06e221ec2ef05e6389a1a2c345087a2c6a2edc9cd13a9176601a910c827f19d409f44e989d201922dac02108e916ce047808b09e916c617d8ef8887716c421d91508b632dec2228b7884e709cc138c2711a8113a627884e9170516b61fb802b09160294049c1710806024a2d2d22305f60b8c75745a38b460bbc16b8d748b4736041718e828b3305bc2c8c16b0055163e6d88e768b131a0c31f84ed0a323cd22c2c06b07f606e406380e702ae06722bfc135037115de19882348adb0344063845e8ad304dc0b28789029601cc233449b819606e20cac19509363532200c4770801159e1a786428a531c2c294854a8acb134427d84fd09be045c8cf45378e1614dc2a5405b80b6015c0dc455b89ee06240dc45518d5e0df436b454f811a06e229ac6a706de41ba265c1350306032c80c81b9011a042c20f4117822e132a23ec11708f90e9608b83a488ff045c23f452d822e1c9a17ec11705f9059608b81648a27045c4e44507822e18ea280c1171e7513fe08b872489ef045c8bd44f5822e3df218bc117062d0fc608b83f08213045c08443c9822e0f22028c11700a113ce08b8f7e89cb045c31740ff822e03fa26fc1170df106e608b81b8860b0c14563449582b61a9c82d4439822e132c1e143ef88962ae21d1c4e517890e3e13d8fbe860b2b3c56d428d801e081208bd143051a0f841ee811717d10a368a1854f0aa2310c61c83e9223e2f9a0e0c5c70b9628c20b9c59700760eb208bd12d1899044e2748bc281ab194c28f86c48053034406a83f4803b00a4001801d0552210a014c0290006044c156801d0f0a249a089c01d108503968b280648053226400ec01d005218343168717005103160e881cd066e0c62026c2fb1ad900a6014885f22ca171c43140298052000c1568281128900a68b2809f00060ab4152899b11ce0e141bc899f0e72255a00ec01d00520134060c4371f51013621e844712c900a6421802910be1e140268867013e03044258379051903060608281108d030639c916510c5013600e884f009a10e442d404d8efa0072014c01d089210ec427401d803a0134060884b060a00a4433800310860a04423873910c642cc155883a805300a441f40c180060ab400e404d803a000c26f82ad00060a9c41f401d81ca0704062801d0006027c1bc87850552228200ec0c5003a000c02682a511c101362798003018a070402682a510dd0136001804d054a23340b988dc809b06fc2a180030182027c1b1838f02ba144c08988cd11a220cc1be860711e223147db8701212a1a94582906d0fc6125453a85d50fe619440264113854a000a062c1c109e6007404f83630006) (q (ReplayFast.packedGroup 6 0x3c1e18650860b03d43148265003a0474036825505921c3c00086270c1a0c4467f87b9233e003c00c91e5060a16ba188c11d01ea18a412a8e531022187c00c919e8593095407a824d16410b1e7c19044854b0ffc218426596ea03d20bfce6b02fd07ee8f582b3054e27b20f8d08f23e904e68578f7481eb047407a8f9702720cc47a04139823a03d47cb813903e208d4875865083e303d408e833b1f2d078e3438d4282ff27f41528b4c81eb04e408e806d04aa03d48e091a508a205fc1bd852d03c607c467f41e3823a04e48e0825500da05fc1bd852d01ea11440fd85770b76078a0fdc2552166093408e8139238201b40bf837b0a5a3ebc07a845101de07ec0f190eb0c2608d42b8857b0afa16dc1c88f8509be133435c417f827203d422891a523820474036825502fe09940f882c9058d07c609c825503e10b1e09c80f508a205fc12a806d0712099407780c7019233fc30f833d069e1db41e04265827203bc8e0806d04aa0cc418882c700920e320bfc13901ea116422891a504aa09940bf81f183ca15c421c865082ff364c09c80f508b2099407780c9234a0474036825507120cec1cd82350dd2081c0bf85710afa07c41b04265827203bc06480f5086e470408e806d04aa07ec0ff8c8904ca0b261be852d19fd099622a8265064642942348aa7064e2b7a132c45522ca01b41b1846915b228bc56f8ae109e206f428e864483f703bc8d28255046605fc67f413984ca01b409c8193071904e612a826500da047409c8f970622011c8f28331046a17e48e281fb0d560e220fdc39b0dd2144c0e3c2c906c104e6132811d00da095405280b50162071c0e58fbf087e0cc46e2857703f60b1c38681f9027216441c4433d823a095488791f30f710b1e1cd86eb0e1a39c418e8389058e0fda188c331046d0c1608b83c501b20eca133c11707890996132811d00da09547df8fc90ae6451c19d823521d60cf2132c11d038e18b47cb425b80420362105c20b0609071e0e3806d06fa047412a80a50496132a02dc05b03fd071e3168095023a01b41b18255014a02d40588267191218c41e8845908a20c4420e81c702aa0d4c125826504b60a9c1f48a2315120e84547435380da0d4c265c25b07d23762234c2a7151a288c5448fc1151d115653f82a715390f46318811d04aa0f4454f82570af6451c65b42678c5a047471e863084b711541348c8a838f03a40dc417fa43215ec280411d82fe071c016811d04aa096c8b2824d03fa0a6c03b9115007e099a12dd019235209b412686151f1a45220f1c3a504b6180a0e3c11d02b205fc12a81e305360a6412686150c263e340e387b883c704740ac85bb0679071e0f281e30ae2038c00782050535015e02b8204823b05fc145800304aa04740169165049a2c842ff81c70666060c2658fdf1fae0e6c3758fe3052615fc36e808d021611a401f80430c9117fe08e825522ca09340fe817f005a17fc03b803f0086099a2ffc25522ca093408e817f00da032c0388249053e20ac7f4857b20ba0944046849b0f123d340a38fd70c3907f600c85fe82cb37e46ee82e71a950476145800300da09548b2824d023a071c199838d026a07f41cd81650cbd047608e825502fe230c32881e303ca3d54007857120c60f0a08ec2550516000c03680850cce453c26e866702fe09548b2824d00da02148a7902d023a003c3188f5520c60a7c10883911261199e0bf825522ca0934065829f1eaa1dec31846518cd2180e30183e118e9187e30f8c6c8c7737dc31d8d848c3f19a41eb8b8104d2341a30ec80b0446155a30bc1bd037626f2301cd2b07ae31ca0bfc78502fd17fe00785fe86170c2c33e83a88b6b19b42d2c327164915a630e83dd092f488c2d288911c69099e301829504ce0f741e98d2a879f0f8c705429587ba0f4c704426f837e125c37091168387283c4f78a0d13f21ce44ff417f84aa05fc0e1829504dd097672e825d1db90cf61d2825d07bd0a5602182290536038c7ad426f838605fc12a833d216609541268fef053909b68dd9018838705fc036825504da0dec0e18043045216d20e1c25502fe09b4859806d06f6185c7ef824d0516000c3fc81c31fae08d40fa82930ad20a54822865083870954036817f04da0dec30b87f921663ebc1139063239e16d430f8011009209440ce857b0b060f0c1ef826f0a7a070c1e7426d82fe095419d8fd70cce418c11a804304da3d6c06580d30ae20f0c22f8a070b1d199e0bf833b0452199c0a9466984de0f7a333c25502fe0a4c03680490e7a092432fc70d07110f3e69b8d31079e31ea236d09d2371069e23681a68b6b0a2c0018f5b0ae6038c2da82508c2f185c7e4426d808608a41368f5a8c7f04247f244f98a76105a241c4f908250cf6113833d049a0a6a108c47d078507de0fb83e1079a32120fbcc8307ae365a0bfc28b000601b412a8211067608c411b8fd703ee07d431f84831fae192467f828b000601b412a873d00e61c3412483891fbe15a40bf86dc84930a2c001824906a6195e1d881b8890700fc8f284830e79194636e845e8c93117c5038c948c8305c4285463f81ae0a4c22f8a07030d18ee1718e888c630f5413483de8c5f08f4789462d867608da30bc57320b9181e347869109bd180e8ae82670c031a6c70745fb99320f8470741c3838617ec50682b3179d) (ReplayFast.packedGroup 6 0x2b0a318c13709b20a8e37582a285a3158416881310299187e0868d548c3b327410b8dca8c2b32741708c8c8c230f741e7460f94c60da452846038c06183c17087428c1f3abc16e8e348c073be474882e51c010a8e37886f50545044e16581128b7347ec1f083d71e09169652c80971411162621086c300c9157628f8a2c8113045c0dc80890055153e044854e8653004c8d943258c1e0c94032832915e90bfe289905283570bfc1f483dd18e5046e0d583e102350b0e5508a931536225c44d82c3144907be0f787968a330bdc76241ab83563312236c03721f10e1e2eb90f8868f29a41a38aa083df3e440f7434786ee289206dc0db1da10ace6f082db1c2903ee73f8df105ca3b1206eca9b1542289440f8a92815b3f5c159815102a63fbc06e80ad01dd0376159838702a646540928fef1f8a1e247a085b9003a03ec0c9819706f64594330820b066203742c48a7a81bb037430e8ac70a322b8a07dc2b3070e054c8ca81251fde3f143c485b91e1a198410580fb14d20d1c30140fb9bb2187c07d42b3a2ca0aca071c0a501c50aee1f48cd88567054c1c9919506c646347f785b9022230ac7cc839b0e1a0acc077861501e6025421b846d14ee288415d8a7c88db202c6ec42b3800229dc53d8a79144229ac53989ad09ce157422587e70efe0acc53e837d14d229b41938610856719b40de85a514d1078e15989c081bb03740f1846c849309241c4461f810a038a30ecf331c6209d469f40ad8326027c0564615839e3fbc0a980ef02a2011404283b08c1f29ec535832714d1162653e858914e116e60a9919521450c96195832516190b0e161846883c7484413a81e287cf29741f383db19b913262f586ff099113568228f751eaa135426b85b91a1d0d1e1a38e0105da38d2301cdf51d6a0bdc76c45ff8bfe366a300c2e31d1917fe70782e31d3507c629d841883630f8c6d740fb836203ec0f844039c6636cc1718eac873b15c47f440fb84ee03ea182c403060906561ce81948b87131c2e184c28a1b05c428640038002000a2fcc5712041000e001888f0556239a14ac2950c0117c610e82131a8d177e29687a68bbb0e14144410b9592041e08581070371170e27e848a8b5f0de42ee45919ff2169c34c424f849e0de4877458f870640da244c6cb091115de0818b7c8ac7158c54e89b1055a29fa2b1c56305520ad45a2456393e60aac4ee455786a60b4a2a8c353224d14b61e983dd1d7100d601e80348a033f940ef4257806e095a01ac035007233d226fc055233d122637886e90d25120e8b680c708320e8c241407d955e2ab403e8a828383070453285cd145d110e244844289a3088c2f844cd855a2a02265c4cb05560ad44f644cb943a0aa45b5449194622b6c571881f1569122624482ab056a27aa244cb690552286a221d1fd15bd0fbe8f6921d23da110c1f744858a3e1ec2150c369054103561ba80d488d7027c2354475a1ae11d2240c00121c50ed621f83b488d306f441444018d6a100222ac70d0aa105b6358816c887f170c00e4251869e15d413c857314760942135c3751731026e135809a887b1bf4364430d84ea0c32218c10d090910763408cc0880f359c2598e7887a3022404684f487672d0415489ee874f004c27f417f82fe3b3a1d1c413080e14ac20c43a1843a08946484361813e055c0cd4353850a0d3c144411382262f2a19ec09f07ed0cc65528add15362b6c39c8ab0825704ac65242cf859a1204167431199c6363c70082e31d210c2e5b38b4b16ca2d0c39c8b5082eb12440ba43058982042483442cb89d613c41d140278b16074401381cb04be3f940ef82b112350b262ef8284854f03ac0dc42a38616137a073c0e703a20d82100c60f040109ce1a8838884cb099427584ef166d09c6084848882d705ac20f42698afe1dbc18c4265964e13c4591425da2ee38f433f83be8347027c0d081a30082119a12cd0a91455027628d8519146502662c783e3013a026212bc03b19e5093602284f680bb017409b83c681ff03fc08484c283e334341398d26811f023c0b8840681c7038c23241dd876200ac07f814e83633bdc1388e32830f2a645488a7f153604b454a40dd9dae03746fa417f84b210f41788daa825f144c8a7411d89a2137a073c3a905960fda071c04502a5028622c856280db486c7c1400180da0954000817f036200fc05091e509fd028600081b101da05fc0738255023a375407181f10142051c28981b9083e05ac0ee818707c63762050c001036205fc6ea80e30142039c12a803f00da1aac1c480a5083e0ec409740a181ce00fc1fd80a10cad06c60bf811d04aa06c48ee824b8e2e07ee8b2824d0c4d06c6000811d00da09540f88cff1e9a0f8c64a80eb03f6051c0d8852c83f707c47a6817f22ca0004016855707363f5c11186eb1a6907c6000817f04aa20aa0bfc78522ca000408e8255049601d41d3833b0e7a1bac38681fb04ae08a4889817f03e244c4193864d0b4e47da12bc33b0aae1a2c7a6424b800204740368255007e01d400e83a706761cf438681fb03e21934125832702fe04d4289914f0bb5092e03682550496097489182651cb6095c6fb426584d2373a125c5f9010a0dec12540f596b62d3c5ae87391691038e00182a7054622c2000c0f504ca00740368255060a0b2438780010c4e038c3068fc91eb6))) (q (q (ReplayFast.packedGroup 6 0x165478b40a1821a027c03e80e3021a027c03e80a1233203cc0a685130cad028603e833b1f7e071c867830f0ac20cec03e810d0142103c19f8fad07321bac8398fd11eaa12ec6448a8504420d1a0e3c33b021a0284228833f1f5a071c5428f55077e034c644857d0bf2061c16882208163196436d40a5814a02c41d841e78c0237ea0e3c6d719c9070600080650b8e2bfa086c07d037a01f405b81c1021a01f41b68fef02a23f1405683f10e7a09b435582350dd2071c1c441d596ea039a0e0c07d036606f6076816b80ea05aa0d9c10d02a505c609b814e82d700b404c410d80fa02dc078cb7506760cfc073c0011029023e2de83a880fb01f4086839280fb02840738171011e04340d9857f02e201d403580e7021a06cc04781b9026201c41cd86ed07f207fc078843713960ec437d91650f1213d41bc916922c605ac03e842f04f236f20d9c06b036e031c0a789cb07e905ae2048304825b168c10f40e782e201c4047810d01ce04d4140857f025a053a073c17100e201ac086816b0d560e6c07891890dd2031c0a783f50712073c2c085870af2039a0b5c17100e2043407586ab02d60924136416b811e05c4153807100ea459408680eb0f1204c427a806b03fe2dd40b58dbd10163d3440a416ba2661ae40b584c282e30434572416b8396079c2ba85ac825b04841fb408f814205c48d280751056462c21b8ff90aea1dbc13c85730ae2072c0b5807100d6043422883c3011e13e48b2839b04da060c37d86eb20e601f411185de80fb0cc40c3818f037a01f43a08abf15562a3c0968ad082e3469403581b3021a1aac0b889cb050a0f440a7417180ea2dd4373411b82360f5417885b8821b0284086416f87a63a5a086c1d503e201d47fc85730292474c2618147021a05bc0a4918082df06e41538482821b07540f880751ff205248e984c3039601ac03881710aea0434245816f1c3245a419f918b086e05ac1918b7520d62dd40e0824f0b9617345f08ba90e822f72127c3310c8a1d043bb8ab483e307c414480a103e20a140ea814706e2126c153824f17090dc60f88b75050a08e44e5837922d2075419f833300ea01ac19181b52316023421b841f01fe17e42c1914903b2133c835829516ea08740e0864506621ddc24841f183e23ecc0f88371067e3eb42fc83a301e2472c3098098874707c41cc833303aa0dc419f8fad0bf2452400086eb00ea051c0a482a70dea0e8c23c831108f50e8e01685e883e307545ba807500060dc419f85b101e2472c06381f10b060e8a0f8c37103e216c60ea814702920a9c0b583890bfa1b4422ac61f082d0dc60ea814906660cfc26187fd00ea2dd437041d59a2a048409381d4844316c4110861506e213c453b41d5867e0cec33381d5116e171c22a47058396199a37cc3e919251bde11981cd0ccd1bd60da810a8ddf088c10e81648dcf0e24001816a8be31b9c2f883d505ca32fc1eb8ea48dcf0f4c1f483d5197a0b94674405ba34a1fe402d447b800229a20b7c07500e211ec83b83f7083e1e240b7808d076a1072370d06b005a0ac236ec43b20d505ae0b7816a8daf00043f446d59c6e36dc1718eb08d9b2acc54182ad13691b2602381e88c0708941098cac86e70dcc4ec45b18c0615842d843738002418459d437186e20dcc51946c79d8a0b9473f455d8a86151c2a48bb4813b02742ae8adc8b7b1bac2de43d187a20fd228cc2e90a31002610980088d870a8c59446b984f2411a35bc37b1fc117b625e83068ab70df4882451783a217b222ac01d16ea22c2073c1b501cd057628b815c86d701142ad4347868e11541b5446780022bcc4ed82ad16790dc61ba837114f9068623381a08d6b000451a82ad14811ace00091b715fd0dae5128a6906d62a4a358c61d156e0d9c519411d89720472357c04909ed041e08382cc8b6316c440c89b71aad08861108cea8d53364470182fb1df516c66c785b11c0117c67338cee892f07d41fc43a7902e0e9c166443b892e17c440542af88760abc77146a58026440c2be91068ca319442cb8fa28d37034421946979b0e0bec77346958d2a27cc2238b888d2b112422289f08d2700ac06882a48d231814016468f876a43aa265c4cb151e2b8415689c284bb1db412e4685936626d439c89c2897f12fc342848a876b05641da40d3a106034c06b83c0876b0ed42dd8571240d1a363b3829a8d13016406c468595f2131a0c7c18f146119de50b867713e1027604e82588cfb19f477c8db505be3aba341c315053119a63348d8b1dea0b9c747460f8c1e0d9c58c4673856a19ca33fc213044a32c2266c4cd154d19f633e82f905ce3a4233ecd7905c2363a33bca1913f61ce4500467394920aa4517466f856a0aa45b1425b903613dc12d8128823b141c08e466da08a3dd487543b582b216ec1da8fa1053119a63348d7505f23aa2334c2df05c236aa0cdc1b503350a7618a829c8ccf0fdc07743e787ce0f8c1ee83e919b518761ba86668c2b2b8c1ba8a308443187411082e10c2a085c6dd44c18f5a1ff4260466786d228a232fc447088a26fa24cc53d20c9034606884988caf03241fa45bd8dda16f2324c113059613bc270c4e117a9187667582210c3906360c681b889f70bd417b8d9e823b3f2c27d811d0c9119462cb8fa484430b7417b82211985192628384868c8b426c570425984b2) (ReplayFast.packedGroup 6 0xa546e48dc31b82075c88d414d830e202c14a87d30bfd019e5908717203e07ec3048b7506f204ac03390df226a15d405a85c309fd04ae1bc82c880bb2c84305860d0356053402e825904c61e141008717203e4594813861b000206640f6825f191240b435c8ce503ee04ac24684ad0cc205aa0d5c25904c61e1459082010c1a1c5c80f9165204e2dd430d825d205a4654024827904aa30cc12d848d139e09b4095c1ab07be0e942eb846d042604aa136c259164218343c29165139e097e67290231015097659082010c1a18a46448457139e34e212cc71704b242e40fd4259a04e09641bc824a84b32c8430686090c1618a48668785204e2dd400e82590d863f4483984df219e12e425d85a9087240b422a42599642183430590cd231a1f3483990cf103645d212bc4d909ae16dc1e1424f807e480403b424d891a1402124cdb507ba367a0e4c425039108be00189c4800f1fec40183430eba001c89e4221851619b20d3c4091041068e16b81bc82c719e40d340e98056045c09e917301d104960d182211f0a15d42b89025003a01140b1832920a644940948081010e139427a822f04920114110905302c6020427a812484933e64208801d097e0f1432086e90de6189c202845e845f14cc7cc9055097e1ba432041a3815206241108fbf008a068c19d81d48443003410fc27f170d07fe5888bc8824b103c1f34057899a26ca006c21f0666087c0a2800d06d63e9c2b8827b04fe015c346821f029209fc0ff902b0ac63eb478684cb088619340b5400d84f609fc02281210442003480d87670539003610f8fa70aea08842b0827f2056011409286db024205240ff827b012a1a0c2b184cb07323ecc786800d0df6110c326867f0d9a0cc40c786170c3a056c353851d20b50886199821f84fe0e4a0ffc27f204d07e601b903a83e30a5c14241d5800600741e4846483a333341728cba839b02640e483e6838f06dc0a740258afa15ec29b80250a9506f675083dd1d5d06ce02980768347000c08f832882eb175c2ea8e6e82d705ac67083dd19dd05ae1f083e91e290546321876c822700ec01b8cfa81f332bc71e8b1c80b713ec02d40f1889a44aa077c7db075903a626d84d70dd61bc4285847e81b31a2c8aa40cf8aea15c418940cd80420292035c06b147a033451f80cf14821c540cc90f2819f01ac51e80cd147e186c001892f08b901ae3aa806b0f6a28fa035c06b09e2033a066c553019a13ac067c0d9147203a406740d981b2098c52040e981b2290438481fa81b303a46c980d881d3000c8d640d98006186c0678a3901b2413c22e40d98006269c30d86b4819f29148b28a430006269c0df85b5146d033651f806b80d6111c5ba89a68197032c383903e81972b643818ada819300d412b409d813a096203bc00300ed031e0c98045010a09f400180bc818b0b9c07c40b58026006c03b40a5809e0362051c3bb0d8502361128213194501f62e58be080eb38f412e407199ae0f84773406b888a290202dc6971bf5009e13e868e8007009c05a805b00e201ac01380750006050c08f80a3034616140c5858122da10e404c407580b601ac013807d01d6000c27a82fd0316068a001c05b00d6009c038846b011a01d403e8b75018a000c24e80a522ca0c1a062c027011a485205bc02d0bbd023602d816b00b6051c03a802716ea03b415383fb1396000a02dc08d00b6009c68a811f024603bc013807d16ea06d406380c9019603347f783f706c215e42c5861904be198c057c4890c0d016e0138d15023e048c02d80ef0cce03342c0861280b7016c0138d15023e048c33381cd0396074464485f11131016e0138d15023e048c02d40a3832e0cf40c6408d816a009a02dc7050ded009e013816b00b6009c046405b80b603c2046d19902a1016e4e3802780b603ac038802700fa028c02d922d00b6023403a916503a9029634c80e6811b016c0758071004e01f404680a3826e13dc0a7408d804e016c075808d1b7e01f403884f7014645a48b286608147053c09a813100ea01c41b68b750d323f5c1cd83790dda0b341fc90db0db9023602d80eb0396023409b907315da19e4062408d80b603ac03e80751ff215d431f805b00ea437c075807d00e213dc0ef80270b222dd4086405b804e0234056815100b608bc052408d816e016e572802781e2009c5ba80ed139603ac0a381b902920cec03e805b050a023420f8109067e05d40ef810c80b7009c5ba80ed139603ac0a38149067601f47fc90df0aea03140ef833f0219009e03e805b01d2028c057824d09ba433c7e6858104ce45a4013405b88b203bc03e8d151036044c3fc833b018e0334142828906aa0ccc19f839100b6084464480cf19c9044e19d807d1a2a3e9c3578571018e0334309845900fa0124094810515da206c19f8ce50596044c4c184e082eb01f48b4823e822b188436a410d9a223e4a062c07d084609c2059c1cd00be00aa050c55b02e901f6050807d018a01ac092807101660e0c23540c5814201d45ba8003014201ac03e812500e2129a050c0a1016a01f2050c07d234a1cc203ec07d037a01f405b80c516ea000c0d98121024e02841fb857f0666060c3558273072503ce19983191fc61bac31e8269072d0316050813500fa144c19b8115018a0fd40fc8234814301f40de807d016e0282071c5970b26)) (q (ReplayFast.packedGroup 6 0x1fec3d7875d0e6a167c13a8e570bb20ad407b40f1a3363dc487340ef8a8a150c0be86c10a4902460778bf0810f18d407e81c4810b0fcc61d403d83b603c404882fd007a2fc46238c45010a464c2058c3a810b00f40ed8c4505fa1294620403d83b60bf418182770006076c078808518d60c146078125183600f4043430583b631ac078803b010f09cc0434085860a0bf401d8085061d0c1613b800307ba0c1401e8c19024a3032182c2fd010a319a13bc09101df0f745fc40878816315a042c5a101de468203fc087010a01fa139d12f07e5076e078809105fa103c2048bfb17e22fcc2ea83f30f560d0c3df87990ff63de45f5827321fe1ef45f68bf70972027c0ed427381220bf42548bf883b72fbc0008f6281e30bf4078835d09520c6a078c35d01e20bf419c859b01220d240ed8359007a09cc1d641db81220d2407882fd0672076c1b28f7904e71e641a183f3081a0cb20edc09103f60d22078c2fd067202441a4835b01e20d748d087dd0f3e43fc7bc835903f60d92078c2fd095e0d72048c09106360f741ae409f820a4612048c2fd0626076c04880370b360eb43cf87dd2342027c20483dd18c9027e2cd809586020f7462a409184ee0bf41898c3b060a09dc61d81db0626025417e85490a8e09cc62286bd23421f743ff85f718460244078809f07fa2edc23b8bb0812302441fe83218a92150c2ae8477175d024604885e30a8a151c2a18fed17a62f6c7fb907284e709dc1394305987e1484182427785fa0c4c2cd85490baa44243d783430e6a1d743fd8277182609d42ec8e57056a17ca13bc1db05fa0c4c2a491090f561f748d08c4507da02542a2854304ee13e429e852b0a662f6c52f8bb90d7e113c2288c2d17ae0cf45098b3104f2056419042778a92151413b8527089a2eb213bc5490a8a150c5d78bc7089e11442978bc914122f342f586bf164630b413c81ff82b207fa0edc2fd0652076c1818c4483b70c4c17e834104ee0d1c08281db04e7102461d41db891a15242ea910906861fec0ed8c13230a09cc61641dba2121ebc3ae859b04ea076a1a3c277188212b46014277891a166c2a48037096612a4606810504ee102462a91091ebe42d417c87af0d7e0ad43ae8c31072a461460c427784ea09dc60c918518610d061a080370952402c63043419882124c61f433d8bd6025c50a432985fa12942578c408627311c187c3dd18cd0c162048c4480ff308c03f8c3a860712a48e14301a3363e1c8c842e185c20fca17ecc4907ba31a217cd10905c33d740d042df9fa241cc38890c30aca3aca0c8c03f032213fa168c3d31b2d01ce001801d00e601bc2f742bb99ca0f741e982ba82cb0b4402e800302ca278a168c92f150e017400189e3056a2d620b2cb5902ca2d5c19d800313c6111c1c9800115d645a41bc921516822d745a78741148d059615a8a86809b0594026824905c606f2026c2e500990b2e84484770a11098e258826285930b5c1778d71079a35ca161c2d705de35c2153c2f104910a5e2a782528503197c4de844915b10946008913e842703140de82f91ae20f8463f40c585be0b8412440218022008406241e58a9e07720b9c15300e60772062c49708e90236001808c813712a42558248811b01742b1400d84260824006802d011a084c72583cd1c8d02361e983dd1c8900361048c8900020a5c006803702e60894109808d1faa18847e7911b0f320e1c6538771193e09e48ca904903ca3f7c63e867f04a20d040628ca0811b084c14b8597044a05cc006803700023224104808d1faa18847e7911b0f461e7c3ce8ca70e6a20147c782810bea19fc360902b0c0631f404d8409195105ce112829719120824109817318fa40ac33f84a9195505ce2558caa801b0a5c644820902e60894109800d18de12cc02390dd0cfd0a5e1128213194905ce1128173001b3224104821318de003463e4173844a000464482090b2e084c0b98c6f0f3a3e3c1c78fd51f02327a140c6bf1ec617d42b585c90ca909ce13b8f62801b00348ca40cf844e033c0f4412d959204b2138c279170d09b61368d8680133d943af800884db0f8464083cd1b122e1c016426184c243ea131c4af0491097e63c89d6829701bc0a5425d945e025c53c425b8006281a12cc40f050d036606c92111be9093603780730b3101b603680b28417000c22f420180de01cc01541fb80060492006c003001907de273855883db000c7ce843109fd075e7ce82ae833f067c2dc82f903ed070e1818301064641420d5c0032229024e00d801300ed008e01180928343167407b40f58b1603d20c3c003213d027e385809e82c70df436c414d870616ba044c1cf0111024e00c80928257082433940f58afa058a066c5310176163a04fc6ad0da5019e04f81a080bb1c5c0fd8263204e45943c28717203e18a4590860d0402096402e918d0292051c033814d16ea07b41bc812b0cc244d42ba818701ea077c12680cd105903d60e183b3055203d20c3c263204e0de48c6805d1642051c8b287850c5209640a4806703da30cc12a84df08ae198430d820b0586108478a83cd1e4905365ba902d0a2600fc052840f0372459c40b91e503da1984324843b08f2061a033c6291642137c100860d0e2e407c5ba861b091a019c816840b0a2600fc052840f0372459c26384c123ca09540a6847909d2) (ReplayFast.packedGroup 6 0x1d407e840901de02440788c0700d23042078c04b005e127c2558c60806f012c03a852f0a5603f4204811d012200bc01b85490a86295c52c8a63027e113c53085eb037203c424f8c52809701d4297852b01fa102408e802f0a92150c0258a5714b2298c227818114c1012e01e863700ea14ac07e8409023a0244017854300960c84228844f141216945e482b50fa603dc0bc81410b2e0c020a0c03d185e46d460a40f781de02440178037180e09cc608404b80ea00f431b852f0a5603f420480ef0122012c6038c1101ee43545fe404b805e12ac03a803d0c6e14bc29580fd08120584000804b0281058686a803c8097012c0484141812200bc2a48c15183e188417c407583922dd430d811d01de03f401780910a9215142a38543089e295c502809702c201d40a08fcf08da1e642b587bb08de302c0bd8c62828301d42a48543023a072407e844f14ae02445ba8a05012e05840be861b01de00bc01e86470dca06b40d486df02822f0482c851f093e318a0a0d0c90a92150c01e86bb0bea2de439d87fb02322ffc3dd8087181501d601781c90a9203f42278543023a295c0488b75140a025c58d817d0aba03bc1908c01041a2f04384838116f2190c5ce811917fe407c15f80af07c22e546028be30d0205041158074841b15242a1811d14ae1b940d681a90dbe09da0e4c003039105f6077809102f205f4607416181de058404841c981fa105c1fe845e82c330440bd8c6a823b047407e844f02ee00bc2a2854302c21024298853f0a7a2f5c5ed8bc7030306e42558091005e00dc633818118a906e60778091005e00dc6038c11030317ac078416181fa0474228844f01de15142a18bbd082e109c21283fd17ae284c15a8ad300e60aea09fc0ef005e30442558c66823b04742a285430a922ee407780fd0812058208ec5450a8615245dc8531082d03be10b813f01fa00f40778637090e072420b81810bda083421487130239060609f8417007a08440778637042e121c0e480fd08a2007412c827521aa06e415191e903020004144806a854741dc3d641b9842203bc09f841709fa00f431b8217090e072407e842b09a606e212cc10502d209620e4c275039204fc2a485431782105c2a18217039215245d782110dca06b40d486df0a62295c13bc26b16f107162a18549175e00f431b86470dca06b40d486df02d233c452b81c5173909d6108813f0a5e105a12cc78902460342077c13f082e084409f872f042e072407e8091005e00dc2a485430a5e14c40c08a591102295c531844f14c203bc01783ab007a084409f872f22720e7c6298c59184e021c31a85e70f8216fc3a74181842214bc2878217039204fc08880fd012200f432386e50a9206b40d486df0a8609d40c0873f0e8a1e2c41186c517822e9c228834d143208e404b8b390a5e0a1412c90d502da461213ac2110a6214bc0e485430c1e2dc40e482110a62150c297860f06de2e3210bc13f0b1a00f2108c1c90a8a150c2a48bb90a8e2f4c01e90e101fa410c5ec844f23bd076e3d48086839300f42a485450a8e08440e490e11766410c7e886eb0a6e415433041c9807a04fc10b81c90c6e121c0ed85290cc1072601e813f042e084408885270e5e3ec4888850503921bc47e84217897a12ec7b390568423113407e41db8cea0b7a0e4c03d0c8e1b942a481ad03521b7c2a38bab14a62edc0e28b9a827f04fc0ed81c9007a430c29b8660841f3ec440d413f81fa085c001845f04ea15142a185491772076c107803d042219843ba813f0c26140c3c442118e121ab423e82110c26206c8c6816909c909d62a182170a92076c5d7820f0a92150c1068bbf09de02bc6254217807a085c1fe90e0842f03f42128aed041d0856024823683b7072407e803d097608540ed842515d9076e07e81c9007a12ec0ed8215041647bc82a4215a2ce083e2a285470a8615741fe8bd283b703f410781db042a0ff42ae421588ae03f2107c0fd08ae150c2a480fd089e00f425d81c90a8a2ee48648b9d08023dd45ca8b75003a083c1518ebd0595083e01e85490a86196c32e8b79177e1ce45e041db8a9215142a3854317a6114c5d941c9881203f20e2c36f20b1069601e91390f5a15242a285470a8612ec8648f7517a611345d940fd805e0f7418d40af879a00ba034c1db2335012e62a80f718cd00be62380af091a0714622835d012200f42a28543005e1efc3ee852302f6300c25d8c3f188243f41f483d3184a2f9461b84c104ee36540d281491fc500be1ae80910a921d643d59109187600bc6098e57041e30846208d9507a630da017c0910a921eac8848c3b0ffe164c0e28c45007a169c00086210e3e17d461186c1185a09e48988be506ba0f5c61b8d951842012c10b802f0e5a037c03440ef800203c2057c1c5188a024462083e907a62f9461b8215188e00f48e98c1306ba137c07e84251b2a07243918c210afa083c72b875b0fbe03bc6168663015e199210acc4107a630dc1f48be506ba02442a48c290d1609d43eb87d906863d846238593221230ec6ca81c9184216ac10a85ce84eb31041f48be507a630dc0e28c4506ba024401e8c4701de30b413b81c904ea1b2c367847c84ef071420b427586ba00f43ba81c8838b311c0488549038a30ec88481db8baa0d0c3fd8480838b10241ae40fd987603de2a491090686)))) (q (q (ReplayFast.packedGroup 6 0x46c55a80f515c6095445c88b50c361c5c06f8dc6823740f4546800313820ab402e8ade81eb45a406eca7b00ba037456f40df96ea270421b84411eda2af206ec00303c501fe03f80e6813b02ec15b407f9866000c2218065070630cc56f8faf15c640f455a86a706d2000c4e0849915c62b1c21090748093000c4e0402585e60bc46ad4015863219ec89b401380260ccc00a401380820f9c024804121463f5c0ab878f242a058400a80450026003c21b8025195e0c6414285570aa20d4c11c857d01ba0f1408d4025802a04d400980450092055c00a81610082428c21b828505120de41cd86eb1fae1e3c90a823901ba003c18e91370aa215f408d820300fe034a00ac02506760052012c161002b049c07a80450082012400a918d0026055c1448379059a0a1411c83630f1e428c7eb921502220274001916500ae032c330906307de03742488025031e1a140ad80df064e2a8a07ac0411eaa0aea012c33101ba0c240c74015867e0044024804502ae003c00980150082000c14481450bba049c11f80f50af6076402e839106f20aec7aa9063057611f41f3802508bd03d62d4828900ba0de416685dd050a08140068057048a418c1d480f5078e0aea07ac3910c6203d428381f10299015e02b808c82c3010410a415781ce0124020862c827b00041b940358c5e08f46ce84ad1e2d00ce01a8d050066353a036ccaf00da0f9207bc33b01cd034621f812707ea048407b400b827a00ac06883bd001610d200fc6a70d3a007a0a0c15b20f503b603780ec827f000c0ee811d88be0ffc21a40ed8b660fd205bc1350c6500ee00283e31cc500160028721199200ec05b811d1bea03b47608ed70002134476683cd072a3b243ab8d951f1e0684765411d808645aa05bc0b7007608c407340b78e42332401d8005226100ee7608f89007637d47608ed704aa13441ca87571f1e02dc2ef8e7b023902de05b803b046102de39080b7199100ee01d80ed9f123b0201dced70e423324766813f1a3e03b413f840b081e09ec0928ec11d6a348476a80ef0d8200ec25881ee827f3b3476b8141027e39620a0c5930e423324002871f0ff600248a68e40827f1c846648043000a09c40f4412d808204a208ecd951d95036e06d87d281bf047459780df1a320b94680411d83a2323a01ec42b0079045e17a82f7049103f617881a281ef153c14e40f180060072077cd7f07ba360a074c1b30019039e8b280e90c36039a074c00101d2017453c40e980ba000c8b285cd0475026e04d8406814b04d48ad409787361c348b2839300ba000c7eb904d012e437c2fc8fe9001a029405640af80060a02056d1dd06f2015a052c00320c60fbc05a845f0259025e8269165072601740018fd701de02941bc8097069e02b2052c0ef209a45941c980af012e02940b880e902b2418c13c90450561025e4158096815f413405740ef87361bac1c9805d000603c41bc80ef1fc636b4814857d016a0b4a077c39300ba03c41bc839b0e1a459400180ef014a015e02b844309961ce436640f180064772074c05d00063f5c1f7904d07361bb40fe839302e203a41bc80ef00ee034c02182b081df000c1d340e9800620ac22f817e815f000c1d38392815b20ac0ac845f00020d140bf40a58dde3fe41ce800c812f01340008324812b069c22f4091891a18fc0ef408787ba1be2042c2630fa5020e21380a481030bbc153407f9eea159c7c14075828a050c056402f805e4362039c5b3082d01a60ce8bbd036a01cc7f8404b84be111c2248b34807b095c1e04039828a0daa017c02f007100de163868e805f00bc01b831b0816315463380010c420b8201ccc41006f0f740258c3700d200bc01e835d07d22f9401f80ed1f3a082400080370f5e1cac3ae80391826448c8e98c2d18520bac345832e8073082401c913c806f00dc1ae406987ba300c1ee8075005e000c00e807f00d2062408b815680d30f74001801d005e011403f83b1024a01d401e82ff04aa02041ae8c130106102c01b86370976121c870810500d230ec1a18c4701d200ac3fd859f1e8e0ef40e24083810200bc022835d187e00dc3d587bf010e30940d29152810300bc207835c80ff00bc01e8081010615fc3c487ad21e201fc61f81db184901d60258c3680d300bc022803d0976000c00e8105041e00aa025c3cd07a6310201bc02f08160214623402f805e03f42049167006d00be20b80370a4e00bc01b80fd0a92151422691d8805f00bc01b80fd0a921514226853914a900be01b80fd007a1b942a48545035a06a436f802f0da211345dd826b16ed00be077802f00960f74606404b805e02440bc84ab186100de07780fd005e024401e85490a8a150c08e80371772297c02583ab091a1144509809700d201d489485410d7602540bc8c071ebe304204ac549186a3d7c6174075882e01a601b85450a8600bc025811d14be03f4048840900d205ec2558c6480d300dc2a28543005e03f40778549177210941e68c04809715142a18037023a297c2a48bb901de03f4048804b084a01a40bd80af180901a607e85450a86152401b8bb9084a00bc2048c4f07963192025c02f0122165c04a403781fa024401e86470dca15240d686df0a8601d428784090a5614bc025872f006e01a45d78bcd01ee2e7c228844f02f22824362881d0f160d3411c81fe80d3) (q (ReplayFast.packedGroup 6 0x27400b800314160aa40b2409d811202748b48bd0813b01ec0478a5b12ee25e44978b8717920de403f8ba08123153c142408f8016022203dc0c100f501fe0008dc680f72f240018447141501d640d84f70252041401e4061a1d23f14133403180061a5200fc0190259005e03d8061158a000c4df81bb22ca012400b8ab3003e2b6428d87ed0fca3e6c0188a9c802f007c8b2804900c22b1454e864f023201d456684e3000626fc0dd8ad90196146c3f680670fce1f9419387c710122a9c25a801708c2118c5708ad501aa1cbc37183ed07fa41fc55d4075803e000c4df81bb00c22b1456c851b00ea2b8454e807f030e012406587ed0c9e1f9c3f288131f361c347ca8ab306fa005c1cb8aa70646471a03ac075153901fe56c806109d62b1203acad900c22b1409b80750092410c23084eb08d21f14242407580c22b14329811906ea146c00189bf037609bc3f68b1f09da0c9c3f387e50d46057c55387791f361a040e1830d030901863da8ad900c20124278807515c21ed456c807b00c2012403f8323153a193429a8ab307260de4044407f8f6a2b6403a8ae100f601840249009153901ee073800b145d018603a8ae10f6a2b64073807b145e14f406680bb07061adc7a28f3f15aa2a7419a8ab300c2144455383691d2501ee073807515c21ed456c807b153a1d0455983791e1901ee3da80ae80eb01d40738385016101d67d780030f6a012456c84f1153a26fc06590b70fc61e2c51780e70a762c1c3c781630d3e0ccc55980eb154d007e3da801f005e01d41bb853715c101d6562807b009205dc00189bf003e09740dd853715c21bf428f864b02ba2b5454e86610232092429380751df604bc6a2407b8a6e430c00f8ae1153a42ec562851f005e0ddc0bb8003137e097408c81850e7e1f3c2938ad50a2a061c566401f9f661c6400189bf03760d8c1c2837915c22a74559916500921ce45538333026a152c0a7850f0222007a008c01922a5002603f8091045a0e4c03f81ab04f209fc039807b07b601cc03f81ab012208b413f827904aa48547eb878f0e7a010c03781cb001200ac03d83b10006078404e845f002212341fa808f081205d407b407b9c9239a403d8d30811f105c262842702110046376800308be004420b8425084e04fa008c6ed0dd210242a085e50a9a05b4215808e801306ac03f827901221cf4376829b0dd6444c37486fb22ca000c1bc827f06c608b43c78fd7242a07840e58073014e0314067843708be10948188011082e179428785410146055400180f3018604441848009020f13c44dc40099c9e002473c40f78c42044c87c40f38cee0c2c156920c819f031404e82a5140d029e05380c58ada432a053c073023a10cc12d809c812306ac006804322ca01dc00191690036013c0798091072609e405340918356010c03b804f01e6014402a801b1ff215d48b4800322ca00340a480911b72029e1bc868300ad02461cc86eb20e602442e1810c813b39340048e7281130004017407f80e601f60008621005d01ce79b83dd1e2d019613c842e80971a64024400f819e003c352402f805e2cd449780e6805f03dc039806b1f5e2cf4380855301ce2bfc00180650032275c0258171037e42dc59687e30f1642cc1c9873d16760d8c1bd86eb0b6a19ac58a8b0b005e060c0f982bd15de0a3c904407380ca039c47488e522ca0cec1c9873d16760d8c3868b3d08d214743f2880915fe10f47ee85d30d4217042e2811b0add01968b284f116750136026806505e201fa038c3331fad00262eb848100121fea033c4e721263ff40fb4061862e041a005d215070612647d780610706409c199833b0032029c1608f8b0cc2000c05a80191f6200740c8901d0336041c033840908be41ac33e81950c92010c0f6800a80cf41ac00c8fb1000619f40ca86690c92010c12d8f9d03da476a030c383204e0ccc19d82c1003202ec80e819b020e3ebc033849900c1019e1c1833b0582409c83540618cc2043403081bd0b12193c329807c80c3031413682e700e10066093809d024e4854091807303d215c4001811f003a05240a28019076e17bc02f82ba8033048c08f81270112000c092807303d215cc0a2806102920e0c00c806680c3065c0c68287062a0a5a00cc01900b20aea00cc019028a048c03981e90ae6000c09284e5031a01840b48b8a8113049c08f81230006059c1bf8133029205140a08125050e022415d4141824e0dfc14480bb024d04ce90a812781ce01ce19d807303262e1a039c39300e61e1408f81231f62065c0c581d5046e13d42d9856d082901ce90a811f02463e142b88393032e062c0ea80731f32099c15d4073800604940394015802a0c7a08dcf8f090103d6001813c81d70d9c0a0408381d6020a064c59f04c1008e099814a802300440114033819200ca04fc4b9013d028638680a081bf03f43634087810e17ea06ec1cf07a101fe16d82f31a91019612481bd05b20132024c07f15b601247d88a30809301fc56d804920462b7a024c07f15b6019453d804908b2078a024c07f15b614dc571806514f6157c2938ad709920122032c0dd15c601fc56d80031f6201744e08a3115be06ec37f806501be2b1c150880f1569037e03f87b515b5037603f838b15b501fe06e807f01ea2b8c518811b156a037c56f8049241e019206fc07f1462) (ReplayFast.packedGroup 6 0x459431580b081971c6488c408f811e0a1a063c621006901760158230802f032c00b400380ba000a038c05d00e1005e02e801681130174044403180ba00c2061c05d20d5030602e8a4c817301745b940b180ba2e22057c05d16d1010e02e8042815b01745a9409d80ba2e4204cc05d16c501b602e8a4880b30174492404580ba24a201cc05d16d500ae04c81fb007201140a281490242144c01582bb01660164119804705320a7c06387668073026400c8039036e0524036409981320cec815409982920aec00c809904a2004c017916509ee04a414485ed0cc2412c0da8105082e46f47f6406d857601b41f34099897a12ec04c814907ce105c01e8d95084a08cc643829f008d02660a482ba812b428c060408f8506013e10f804704f609fc36485710aea1a34027839903061bb488e40258102009471c408d803a0a54171816f0bfd022e0a88f7480fb0a24017403b81160432003c07700fa00ec6f88ec30bbe00b41188d950b763aec20d85d5043a0004003848080fb002403b407985f603ba03bccc507ba001203ac24b00f901b600980748047071c011403d836e00f2035c36f0929008e01180f2807b016401e40698d0201b2033c213150900be073833b01ce42cc02e86ab0382019c0cc80e700023f5c01780570fd209940fa813701a24802017c00100ce039c0178b37209e2c241938004805f0004017806701ce01ac0348ae70696015c105809503ea035c0ac9045026e3e64075920080d7000401785c7167d01a628780670332039c000851d00d60064034917f017202c2033c00100ba00bc8b285c701e901962f080811aad018604087cb05e6353a02bc231001208d2027d03d0d1a45141c9404780ba011c7d991650186015c073800b22d2038c067804f002e037415680990c4a0182027c0e7019e45a407180650666002c02b804705560aa4006804f21b6406c1ba83a080cb011c1c9405780ba015c0238fb300ca19bc03b4065a2ca030c02b80650b92010a032c04701ce033c8b480e307260c8c00591650186015c3bb812a80af45940738049013a015c544805d002e112c067800b22d2288c07180618c4242b202bcfb3008f023402e80ad01ce0e0c1c2837901c6019c02380830556013a023d1650186193402b82ab011e1ce40238333011e3f5c07c8061015e019202bc64d013e1ce403c83331fae03e403b8057015f139c29a4067a2ca030c326832b056a0aa40958b530e722d340dd82a9056a459406186fd066610747eb8b5f0cde147403340ad81ce02b402e8017070603c2056c05d22ca039c1c28379015a038c19991650092193407680171fae03e406e920f015e14d2078ca23055a026200dc2dd1ae1000e001801a81d703c4075410d80061a22083c0f1040101b6078806c812b000c04a40d580060352056c003015903ce078817281db000c36640e38006132a06ec0030ce1033e00185628187000c22140b581e20772058c0f10bb502be001821a814f03c423840a581e20fd2051c0f10771027e00189e0805703c4015409d800626ba04cc0031349023e0018a028107000c4d440798006277a03bc00313cd01960018a1080c3000c50a405780062792027c0031355011e00189fc8087000c4f440298c76029c057401d9b4a0f74168401b827a19342334009803a0e4c0d5800d003a006c0218003045a474c89a9165019e02d42ba84ff00ba0e647d680090dd6162483985c2803b459400d80430356000c00e8e19045a36e405a800d0d0601740528379070a015a00ec0470036071c06180430006007402e8fd7029e1e241cd813107621bb40148f5b00ca010c001801b038e01747eb80c30f12053c098801d07620e6c3768051009e0ae408e404f8006007404c8693223d00a600e857100c2047434d81cc8037010c0d5814908e6003402e801b00ee46540f48591013a013c13c8575053209a4047401b80de11cc0a48003024a010c00e802900f21064209809f0b6600ac0ee842d00360f0203cc473010606ac01481490d321a4400080e30006050c3b983af00de01741b18019024a0444021801d00c610dc03a848d01a203b41dc80dd082e01e4287809f007a13d40aa824d1fae1cf400486fb0dd61c347e880f30612041c00285550fce1e941f5868703f22bdc52540838006050c014806f08e60064092804303d60ed4051841900ea020c2c640a3a16617b2041c149000600740414029829211cc04c806f00ba00640018125008600743028fd70e7a117c374870d0146105c21a809f005202c2041c5b301060772084d045046102f625d81088153092c017407ba09619846ac8252808f1aac13f8fbf015208a47de85730496011c8918003017a0024123807b08ce1acc326813c817b09fc8598fbe815309fc7de85711f7e000c0238125039608d405e80a908b502f60cc80bd224a45fc1c682068213041400f40f78006075a025c219009503ae02081e481ab0064279908a819f010c7ce400f844e003a066c6111c45032e2e385cb0091006e00d813b04ad031673d8eec818308dc02440bf8026145a058c54108121432034c01900d102be05f8df6814f0bbc16b8d7a814701040a48003003a16cc21381dc813b0524355408f800602b4046407ba3760a6a038d16501122f3c5bf808f14b645a45e8809d207a01ec5d087410e722f240388b96813b))) (q (q (ReplayFast.packedGroup 5 0x5401980d509e60064047835703a900760198035007200a400e403983a6009490b803f002a0004018821d05ea33b407b82af03621d5c7c7802f066e023c7b987fd0216090401e803b018a3bca01ac0150725009601280410022123400a80010062087401984f3017e05243e9806f0a32012a019c01503a601f2012c0150062045c0e9821d000200e42e880850d5209b417d83db00ea0b1477a4015800200c410e81d3002a052401291650ad200cc1ca80450eae3e3c3e9805b091a29bc18384a3022900ce00a81d3029200c4012808d00530cec0164025802a051c0a481d3005e009431c876f00a2093c1a985511ee60cdc049402583a6194400a9165005e051c0a48001043a00a4289827d004a0e543e9809b0eae00d406381ae804b08740128017020e15dc08781df00e100a6000821d03a60d4c32184c303be01c43e98025806218846ce82fb00e50056000821d03a600540128143005e006c8b28029017a17b401987d3091a0e14330403380620874031800705ae3a7c74d8e991d3a188400b848f014601c2014c03101fa01540538001006208740e980fd01b601e2012c015006208740e98029005e4594310801700ae014c1e6803304fa00dc012403380a6074c01880290b3e0134000821d006637bc3ab8f8f00b7000410e85f50fa61aec8ce40538062018c1618006804b0b2407782e31d0100560e980250286005400d802e802b040c0208011014a07540298014804b009431c80b7029d00960008031043a018c0e98651010200940778007005e021417d8ced1db61d6c3ab87a11f1e016c13e840f1cba05fc31180c880b70d4c691864309423f3a022c1d307ba100a005c1d30015010e0188063000e0ba416b8e8c8073074c02d401b89e60242005c00b05ea079a005c01b04d9000e8b2800b008600e40014043808e24bc04c85c716c9000e0018b6c8073000c00585c70071002e386873d008d000e001800b000208ba005c0030086011c0058083008a00c404f84450e81000e001806b00160004578406b8006171c00580888007000c52585c700d9000e28e81bf0e02011c0188003011202bc3268b8706f202b43a080e100d5000e018844b241e1aec02380a90006193404e40a98c420a4204ec04516a901960328004802b0d4400a907880ff1d8c309407981f6037c1594025804a37dc03c8edc807710b401d40318062032c49780c280b30cec02b403180620392022c379170d00c62e38031000202a405880cf013a034402c804506f20e0c05c807f0181034605880010152033c04e8b8700b20114023903d017201fc00580c0819f00048b480a880ab001402a852c8163) (ReplayFast.packedGroup 4 0x22c1674015802209e4000803d007200aa008c035000f0004016802a800b00040038009007a00c4002802b04f200e2003d1650002001c009803b009203a404a40078062459400080072146005a003c097000300045c34005950a05ac176801100090006015800100b200540f090ed000d005602c8001006a017c00981490286006c28b80a7016a00dc110801e80030cec000800902a5001e13c8009046a0aec822868f06f204e2000c001067608dc02b8007007e00ac08480ab00d2009c1c94007846e018c02b803122ca0a2430280070056365420b8015060e12dc11080210045005603283dd00c10006000803307b60052015c02b00120aea008c01100c6001e00283dd000d00ce1ec803280070d7c001403d8516011a000c0010199008601080028077000406c4039876a000a01ac001010d00ce00083ce8057000414a402981a6000a012d0630005007e1498002803b090c00140159c1e000610e800b0002074c316401187d201da005d165002d000600a801100160074015804300160074019803f00220054000821d03a60354279808f01761f4c246801f09ee024c080916500f60a4c02e400b802a00c4008800b002a074c018801107ba0c4200ec011002a00c40e9819502920b52008c025003a02f40208011097a44e4864802b0206)) (q (ReplayFast.packedGroup 2 0x88c00691690bf2001c008807721ba0ccc14640038002005404780110012003c00982bb007a0074001800d09aa0414059400380020044002800f1f4e15c40278009057600c400a8a85007a000c03f808f003a006427286af01fe0284358400f800200140088009002a00c4033819f001e00f401280030052) (ReplayFast.packedGroup 0 0x2f00064594000800b044a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25361 : (runProg 6 (evenMask 217) (s25361,get4 s25361 0) p25361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h52 h76 h88 h90 h96 h98 h100 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s25361 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z965,Z4845,Z965,Z965⟩,⟨(R u102 Z1905 102),Z6127,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),(R Z7243 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4173,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1123 u88 88),Z5209,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2125,Z6737,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z7569,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4348,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1313,(R Z5338 u90 90),Z1313,Z1313⟩,⟨Z2338,Z6905,Z2338,Z2338⟩,⟨(R u63 Z3267 63),(R (R Z7736 u98 98) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z694,Z4676,Z694,Z694⟩,⟨Z1535,(R Z5570 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2533 113),Z7111,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z986 52),Z5057,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2001,(R Z6255 u98 98),Z2001,Z2001⟩,⟨(R u52 (R u24 Z2872 24) 52),(R Z7267 u108 108),(R u52 (R u24 Z2872 24) 52),(R u52 (R u24 Z2872 24) 52)⟩⟩,⟨⟨Z275,Z4206,Z275,Z275⟩,⟨(R Z1181 u95 95),(R Z5234 u90 90),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2146,Z6766,Z2146,Z2146⟩,⟨(R u63 Z3125 63),(R Z7596 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4404 u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1393 u95 95),Z5398,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2369 u38 38),(R Z6980 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3322,(R Z7787 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z721 u80 80),Z4728,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5690,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z7137,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3988,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,Z5085,Z1051,Z1051⟩,⟨Z2039,(R (R Z6551 u98 98) u108 108),Z2039,Z2039⟩,⟨(R u113 Z2956 113),(R Z7338 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4254,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1248,Z5292,Z1248,Z1248⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z6816 u118 118),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3197,(R (R Z7647 u98 98) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4452,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,(R Z5424 u90 90),Z1447,Z1447⟩,⟨Z2397,(R (R Z7029 u108 108) u118 118),Z2397,Z2397⟩,Z3452⟩,⟨⟨Z811,Z4782,Z811,Z811⟩,⟨(R Z1813 u100 100),Z5834,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 (R u36 Z2655 36) 52),(R Z7178 u98 98),(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,Z3704⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,⟨Z1083,Z5187,Z1083,Z1083⟩,⟨Z2083,(R Z6655 u108 108),Z2083,Z2083⟩,⟨(R Z3014 u90 90),(R Z7444 u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u24 Z369 24),Z4298,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1295,Z5311,Z1295,Z1295⟩,⟨(R u36 Z2244 36),(R Z6847 u98 98),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3237 63),(R Z7691 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4624,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1499 u95 95),Z5499,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7063 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3517⟩,⟨⟨Z903,Z4801,Z903,Z903⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5872,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u113 Z2744 113),(R Z7217 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z4885,Z970,Z970⟩,⟨(R u102 Z1952 102),Z6143,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u127 Z2834 127),(R Z7248 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4184,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5218,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2134,Z6748,Z2134,Z2134⟩,⟨Z3087,(R Z7576 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z447 65),Z4358,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,Z5348,Z1357,Z1357⟩,⟨Z2344,Z6910,Z2344,Z2344⟩,⟨(R u127 Z3292 127),(R (R Z7749 u98 98) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,Z4688,Z702,Z702⟩,⟨(R Z1551 u90 90),(R Z5581 u90 90),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2537 113),Z7119,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5061,Z999,Z999⟩,⟨Z2009,(R Z6455 u98 98),Z2009,Z2009⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7278 u108 108),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u102 Z282 102),Z4232,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1188 24),Z5245,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2150,Z6772,Z2150,Z2150⟩,⟨(R u63 Z3136 63),Z7617,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4411 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1403,Z5402,Z1403,Z1403⟩,⟨Z2377,(R Z6990 u118 118),Z2377,Z2377⟩,⟨Z3327,Z7807,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z730 15),Z4753,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5705,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),(R Z7147 u108 108),(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1063,Z5099,Z1063,Z1063⟩,⟨(R u36 Z2049 36),(R Z6567 u98 98),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2972,(R Z7361 u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z331 79),Z4262,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,Z5297,Z1274,Z1274⟩,⟨Z2189,(R Z6824 u108 108),Z2189,Z2189⟩,⟨Z3203,(R Z7655 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u76 Z605 76),Z4464,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1469,Z5436,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7040,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3460⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4786,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1819 36),Z5847,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2665 52),(R Z7186 u118 118),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3713⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4048,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1089 24),(R Z5194 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2090,(R Z6687 u108 108),Z2090,Z2090⟩,⟨Z3018,(R Z7452 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z383,Z4303,Z383,Z383⟩,⟨Z1299,Z5315,Z1299,Z1299⟩,⟨(R u36 Z2250 36),Z6855,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3248 127),(R Z7700 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4638,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,Z5506,Z1507,Z1507⟩,⟨(R u49 Z2511 49),(R Z7080 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3536⟩,⟨⟨(R Z914 u90 90),Z4810,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u52 (R u36 Z1838 36) 52),(R Z6012 u108 108),(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨Z2762,(R Z7222 u108 108),Z2762,Z2762⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z976 24),Z4891,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R Z6163 u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R u127 Z2846 127),(R Z7253 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4191,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1155,(R Z5222 u90 90),Z1155,Z1155⟩,⟨Z2138,Z6753,Z2138,Z2138⟩,⟨Z3110,(R Z7583 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z459,Z4366,Z459,Z459⟩,⟨Z1366,Z5356,Z1366,Z1366⟩,⟨Z2351,(R Z6927 u108 108),Z2351,Z2351⟩,⟨(R u127 Z3296 127),(R (R Z7759 u98 98) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z706,Z4708,Z706,Z706⟩,⟨(R u96 Z1645 96),(R Z5585 u90 90),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2541,Z7124,Z2541,Z2541⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5071,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2027,(R Z6515 u108 108),Z2027,Z2027⟩,⟨(R u49 Z2920 49),(R Z7283 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4242,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u24 Z1195 24),Z5254,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2154,Z6778,Z2154,Z2154⟩,⟨(R u127 Z3162 127),(R Z7628 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4415 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u96 Z1425 96),Z5408,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u102 Z2383 102),(R Z7000 u98 98),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3375,(R Z7836 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z741 15),(R Z4770 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),Z5822,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2608 49),Z7162,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1074,Z5134,Z1074,Z1074⟩,⟨(R u102 Z2060 102),Z6603,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2983,Z7411,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z341 79),Z4282,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),Z5302,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2229,Z6830,Z2229,Z2229⟩,⟨Z3222,(R Z7673 u108 108),Z3222,Z3222⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4492,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1479,Z5450,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7044,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4793,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5851,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2700,Z7191,Z2700,Z2700⟩,Z3735⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4128,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1093,Z5201,Z1093,Z1093⟩,⟨Z2107,Z6720,Z2107,Z2107⟩,⟨(R u63 Z3036 63),(R Z7472 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4310,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1303,Z5325,Z1303,Z1303⟩,⟨(R u36 Z2259 36),(R Z6883 u118 118),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3253 127),(R Z7710 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4652,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1517,(R Z5528 u90 90),Z1517,Z1517⟩,⟨(R u113 Z2525 113),(R Z7097 u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3553⟩,⟨⟨Z940,(R Z4822 u90 90),Z940,Z940⟩,⟨Z1891,(R Z6063 u98 98),Z1891,Z1891⟩,⟨Z2775,(R Z7228 u98 98),Z2775,Z2775⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z981 24),Z4900,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R Z6215 u108 108),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨Z2855,Z7258,Z2855,Z2855⟩⟩,⟨⟨(R Z270 u38 38),(R Z4198 u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5229 u90 90),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2142,(R Z6759 u108 108),Z2142,Z2142⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7591 u98 98),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z478,(R Z4392 u90 90),Z478,Z478⟩,⟨(R Z1388 u95 95),Z5390,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2360,Z6959,Z2360,Z2360⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7771 u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z717,Z4720,Z717,Z717⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5647,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z7131 u98 98),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3980,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,Z5075,Z1023,Z1023⟩,⟨(R u36 Z2035 36),(R Z6536 u98 98),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2947 113),(R Z7292 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4247,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u24 Z1204 24) u32 32),Z5288,(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2169,(R Z6791 u118 118),Z2169,Z2169⟩,⟨Z3175,(R Z7643 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z550 79),Z4424,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1430 76),Z5414,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2389 102),(R Z7020 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3415⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4777,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u36 Z1774 36),Z5828,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2635 113),(R Z7172 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1078 24),Z5174,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z2071 102),(R Z6623 u118 118),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3003,(R Z7429 u108 108),Z3003,Z3003⟩⟩,⟨⟨Z349,Z4290,Z349,Z349⟩,⟨Z1291,Z5307,Z1291,Z1291⟩,⟨(R Z2238 u108 108),(R Z6839 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3227 u118 118),(R Z7681 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z620 15),Z4504,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1494 u95 95),Z5491,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2477,Z7049,Z2477,Z2477⟩,Z3493⟩,⟨⟨Z886,Z4797,Z886,Z886⟩,⟨(R u36 Z1829 36),Z5864,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u49 Z2712 49),(R Z7197 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3743⟩⟩,⟨⟨⟨Z194,Z4160,Z194,Z194⟩,⟨Z1107,Z5205,Z1107,Z1107⟩,⟨Z2112,(R Z6729 u118 118),Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R Z7482 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4322,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z5332 u90 90),Z1307,Z1307⟩,⟨Z2326,Z6895,Z2326,Z2326⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7726 u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z688,Z4663,Z688,Z688⟩,⟨(R u96 Z1528 96),(R Z5562 u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u113 Z2529 113),(R Z7102 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3566⟩,⟨⟨Z951,Z4831,Z951,Z951⟩,⟨(R Z1896 u38 38),(R Z6083 u108 108),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),Z7237,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,Z4846,Z966,Z966⟩,⟨(R u102 Z1906 102),(R Z6131 u98 98),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2823 63),Z7244,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4176,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5210,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2128,(R Z6738 u98 98),Z2128,Z2128⟩,⟨Z3071,Z7571,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z440 65),Z4350,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1314,(R Z5339 u90 90),Z1314,Z1314⟩,⟨Z2339,Z6906,Z2339,Z2339⟩,⟨(R u63 Z3269 63),(R (R Z7739 u98 98) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z695,Z4678,Z695,Z695⟩,⟨(R u96 Z1540 96),(R Z5573 u90 90),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u113 Z2534 113),(R Z7113 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u24 Z988 24) 52),Z5058,(R u52 (R u24 Z988 24) 52),(R u52 (R u24 Z988 24) 52)⟩,⟨Z2002,(R Z6311 u98 98),Z2002,Z2002⟩,⟨(R u24 Z2875 24),(R Z7273 u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z276,Z4208,Z276,Z276⟩,⟨(R u24 Z1183 24),Z5235,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2147,Z6768,Z2147,Z2147⟩,⟨(R u63 Z3126 63),Z7599,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4408 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1394,Z5399,Z1394,Z1394⟩,⟨(R Z2370 u38 38),Z6981,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3324,(R (R Z7789 u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z723 u80 80),Z4732,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5700,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),(R Z7140 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3994 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1052,Z5086,Z1052,Z1052⟩,⟨Z2040,(R (R Z6552 u98 98) u108 108),Z2040,Z2040⟩,⟨(R u113 Z2958 113),Z7352,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4256,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1259,Z5294,Z1259,Z1259⟩,⟨(R (R Z2186 u98 98) u108 108),Z6817,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3199,(R (R Z7650 u98 98) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u76 Z593 76),Z4456,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1452,(R Z5427 u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7030 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4783,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),Z5839,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 (R u36 Z2657 36) 52),Z7180,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,Z3706⟩⟩,⟨⟨⟨Z141,Z4042,Z141,Z141⟩,⟨Z1086,Z5189,Z1086,Z1086⟩,⟨Z2084,Z6659,Z2084,Z2084⟩,⟨(R Z3015 u90 90),(R Z7446 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u24 Z372 24),Z4300,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1296,Z5312,Z1296,Z1296⟩,⟨Z2245,Z6849,Z2245,Z2245⟩,⟨(R u63 Z3238 63),(R (R Z7692 u98 98) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4628,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,Z5503,Z1500,Z1500⟩,⟨(R Z2504 u80 80),Z7073,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3519⟩,⟨⟨(R Z911 u90 90),Z4806,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5959,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u113 Z2745 113),Z7218,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z971 24),Z4886,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1954 102),Z6147,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z2837 127),(R Z7250 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4188,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨Z2135,Z6749,Z2135,Z2135⟩,⟨(R u52 Z3091 52),Z7577,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R u65 Z449 65),Z4360,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1362,Z5349,Z1362,Z1362⟩,⟨Z2345,Z6911,Z2345,Z2345⟩,⟨(R u127 Z3293 127),(R (R Z7754 u98 98) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z703,Z4692,Z703,Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5582 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z7121,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1004,Z5066,Z1004,Z1004⟩,⟨Z2010,(R Z6476 u108 108),Z2010,Z2010⟩,⟨(R (R Z2909 u88 88) u118 118),Z7279,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u102 Z283 102),Z4236,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1189 24),Z5246,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2151,(R Z6774 u108 108),Z2151,Z2151⟩,⟨(R u63 Z3140 63),Z7622,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R Z4412 u90 90),Z512,Z512⟩,⟨Z1409,Z5404,Z1409,Z1409⟩,⟨(R u102 Z2379 102),(R Z6992 u98 98),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3328,(R Z7818 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z731 15),Z4765,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1726 36),Z5817,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2594,Z7157,Z2594,Z2594⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1070,Z5100,Z1070,Z1070⟩,⟨Z2050,(R Z6583 u108 108),Z2050,Z2050⟩,⟨Z2977,(R Z7365 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),Z4264,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1280,Z5299,Z1280,Z1280⟩,⟨Z2191,(R Z6827 u118 118),Z2191,Z2191⟩,⟨Z3210,(R Z7662 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4468,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1470,Z5439,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7041,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3462⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4787,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1820 36),Z5848,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 (R u36 Z2666 36) 52),Z7187,(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4122,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u24 Z1090 24),Z5195,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2093,(R Z6695 u118 118),Z2093,Z2093⟩,⟨(R u63 Z3024 63),(R Z7459 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z386,Z4304,Z386,Z386⟩,⟨Z1300,Z5320,Z1300,Z1300⟩,⟨(R u36 Z2253 36),(R Z6864 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3249 127),(R Z7703 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4640,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,Z5507,Z1508,Z1508⟩,⟨(R u49 Z2518 49),Z7081,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3545⟩,⟨⟨(R Z915 u90 90),Z4811,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u36 Z1840 36),Z6031,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2768,(R Z7225 u118 118),Z2768,Z2768⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u24 Z977 24) 52),Z4894,(R u52 (R u24 Z977 24) 52),(R u52 (R u24 Z977 24) 52)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),(R Z6195 u98 98),(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨(R u127 Z2847 127),(R (R Z7255 u98 98) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,Z4192,Z244,Z244⟩,⟨Z1167,(R Z5223 u90 90),Z1167,Z1167⟩,⟨Z2139,(R Z6754 u98 98),Z2139,Z2139⟩,⟨(R (R Z3118 u108 108) u116 116),Z7584,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z465,(R Z4372 u90 90),Z465,Z465⟩,⟨Z1369,Z5359,Z1369,Z1369⟩,⟨Z2352,Z6933,Z2352,Z2352⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z714,Z4710,Z714,Z714⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z5586 u90 90),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z7126 u118 118),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3911,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5072,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2028,Z6519,Z2028,Z2028⟩,⟨(R u49 Z2921 49),(R (R Z7285 u108 108) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z287,Z4244,Z287,Z287⟩,⟨(R u24 Z1198 24),Z5255,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2156,(R Z6783 u98 98),Z2156,Z2156⟩,⟨(R u127 Z3163 127),(R Z7632 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4416 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5410,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u102 Z2385 102),(R Z7004 u108 108),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3378,(R (R Z7844 u108 108) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),Z4771,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1771 36),Z5823,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2632 113),(R (R Z7165 u108 108) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1075,Z5166,Z1075,Z1075⟩,⟨Z2064,Z6607,Z2064,Z2064⟩,⟨Z2984,(R Z7421 u118 118),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z343 79),Z4284,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),Z5303,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2230,(R Z6834 u108 108),Z2230,Z2230⟩,⟨(R Z3224 u118 118),Z7677,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4496,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨Z1481,Z5451,Z1481,Z1481⟩,⟨Z2454,Z7046,Z2454,Z2454⟩,Z3488⟩,⟨⟨Z864,Z4794,Z864,Z864⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5853,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u49 Z2705 49),Z7193,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4130,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1094,Z5202,Z1094,Z1094⟩,⟨Z2108,(R Z6721 u98 98),Z2108,Z2108⟩,⟨(R u63 Z3037 63),Z7473,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4312,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1304,Z5326,Z1304,Z1304⟩,⟨Z2300,Z6884,Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R Z7716 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4656,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1518,(R Z5529 u90 90),Z1518,Z1518⟩,⟨(R u113 Z2526 113),Z7098,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3560⟩,⟨⟨Z948,(R Z4823 u90 90),Z948,Z948⟩,⟨(R Z1892 u38 38),Z6071,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),Z7231,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z982 24),Z4901,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1977,Z6219,Z1977,Z1977⟩,⟨Z2859,(R Z7260 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z271 u38 38),(R Z4199 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5231 u90 90),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2143,(R Z6762 u118 118),Z2143,Z2143⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7592 u98 98) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4394 u90 90),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1389 u95 95),Z5393,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2361,Z6962,Z2361,Z2361⟩,⟨Z3317,Z7775,Z3317,Z3317⟩⟩,⟨⟨(R Z718 u80 80),Z4722,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5681,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u49 Z2546 49),(R (R Z7132 u98 98) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z5076,Z1025,Z1025⟩,⟨(R u36 Z2036 36),(R Z6539 u98 98),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2952 113),Z7321,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4248,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R u24 Z1207 24) u32 32),Z5289,(R (R u24 Z1207 24) u32 32),(R (R u24 Z1207 24) u32 32)⟩,⟨Z2172,Z6806,Z2172,Z2172⟩,⟨Z3177,(R Z7644 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4440,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u76 Z1437 76) 96),Z5415,(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨(R u102 Z2391 102),(R Z7022 u108 108),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3417⟩,⟨⟨(R u15 Z760 15),Z4778,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,Z5831,Z1808,Z1808⟩,⟨(R u113 Z2636 113),Z7175,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1079 24),Z5175,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z2072 102),(R Z6635 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3005,(R Z7432 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z353,Z4292,Z353,Z353⟩,⟨Z1292,Z5308,Z1292,Z1292⟩,⟨(R Z2240 u108 108),(R Z6841 u98 98),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3228 u118 118),Z7684,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4508,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1495 u95 95),Z5492,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2478,(R Z7051 u118 118),Z2478,Z2478⟩,Z3495⟩,⟨⟨Z887,Z4798,Z887,Z887⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5865,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u49 Z2717 49),(R Z7200 u118 118),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4164,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,Z5206,Z1108,Z1108⟩,⟨Z2113,Z6730,Z2113,Z2113⟩,⟨(R u127 Z3057 127),(R Z7488 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4338,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,(R Z5333 u90 90),Z1308,Z1308⟩,⟨Z2327,Z6900,Z2327,Z2327⟩,⟨Z3264,Z7729,Z3264,Z3264⟩⟩,⟨⟨Z689,Z4664,Z689,Z689⟩,⟨(R u96 Z1529 96),(R Z5563 u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2530 113),(R Z7105 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3572⟩,⟨⟨Z952,Z4834,Z952,Z952⟩,⟨Z1897,(R Z6095 u118 118),Z1897,Z1897⟩,⟨Z2806,(R Z7238 u98 98),Z2806,Z2806⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,Z4879,Z967,Z967⟩,⟨Z1912,Z6135,Z1912,Z1912⟩,⟨(R u63 Z2824 63),(R Z7246 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4178,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5214,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2131,Z6739,Z2131,Z2131⟩,⟨(R u52 Z3085 52),Z7572,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨(R u65 Z441 65),Z4354,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨Z2342,(R Z6907 u98 98),Z2342,Z2342⟩,⟨(R u63 Z3270 63),(R Z7740 u98 98),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z696,Z4680,Z696,Z696⟩,⟨(R u96 Z1541 96),(R Z5575 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u113 Z2535 113),(R Z7116 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u52 (R u24 Z989 24) 52),(R Z5059 u90 90),(R u52 (R u24 Z989 24) 52),(R u52 (R u24 Z989 24) 52)⟩,⟨Z2004,(R Z6411 u98 98),Z2004,Z2004⟩,⟨(R u52 (R u24 Z2878 24) 52),(R Z7276 u118 118),(R u52 (R u24 Z2878 24) 52),(R u52 (R u24 Z2878 24) 52)⟩⟩,⟨⟨(R u102 Z277 102),Z4224,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1185 24),Z5243,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2148,(R Z6769 u98 98),Z2148,Z2148⟩,⟨(R u63 Z3127 63),(R Z7600 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4409 u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1396,Z5400,Z1396,Z1396⟩,⟨(R Z2372 u38 38),(R Z6982 u98 98),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3325,(R Z7790 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4751,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5702,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z7144,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3996 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,Z5087,Z1053,Z1053⟩,⟨(R u36 Z2047 36),(R Z6555 u98 98),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2961,(R Z7353 u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R Z4258 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,Z5295,Z1260,Z1260⟩,⟨(R Z2187 u98 98),(R Z6819 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3200,(R Z7651 u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z594 76),Z4458,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1465,(R Z5428 u90 90),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7033,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4784,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),Z5841,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u52 (R u36 Z2661 36) 52),Z7181,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4044,(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R u24 Z1087 24),Z5190,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2086,(R Z6675 u108 108),Z2086,Z2086⟩,⟨(R Z3016 u90 90),(R (R Z7448 u98 98) u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z375,Z4301,Z375,Z375⟩,⟨Z1297,(R Z5313 u90 90),Z1297,Z1297⟩,⟨(R u36 Z2247 36),(R Z6851 u108 108),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3239 63),(R (R Z7695 u98 98) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4634,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,Z5504,Z1505,Z1505⟩,⟨(R (R Z2505 u80 80) u108 108),Z7076,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3524⟩,⟨⟨(R Z912 u90 90),Z4807,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u36 Z1836 36),(R Z5991 u98 98),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2750 u118 118),Z7220,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z4887,Z973,Z973⟩,⟨(R u102 Z1959 102),(R Z6151 u108 108),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),(R Z7251 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4189,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),Z5220,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2136,Z6751,Z2136,Z2136⟩,⟨Z3094,(R Z7578 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),Z4362,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,Z5350,Z1363,Z1363⟩,⟨Z2347,(R Z6912 u108 108),Z2347,Z2347⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7757 u98 98) u118 118),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z704,Z4696,Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5583 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z7122,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z1010,Z5069,Z1010,Z1010⟩,⟨Z2016,(R Z6495 u98 98),Z2016,Z2016⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7281 u118 118),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z284,Z4238,Z284,Z284⟩,⟨(R u24 Z1192 24),Z5250,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2152,Z6775,Z2152,Z2152⟩,⟨(R u127 Z3153 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4413 u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5405,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2381,(R (R Z6996 u98 98) u108 108),Z2381,Z2381⟩,⟨Z3355,(R (R Z7825 u108 108) u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z734 15),Z4768,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),Z5818,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z7158 u108 108),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1071,(R Z5112 u90 90),Z1071,Z1071⟩,⟨(R u102 Z2058 102),(R Z6584 u108 108),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2978,Z7382,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),Z4266,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1282 u90 90),Z5300,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2192,Z6828,Z2192,Z2192⟩,⟨Z3213,(R Z7668 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4484,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1471,Z5440,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7042,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4791,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5849,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z7189,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,Z3722⟩⟩,⟨⟨⟨Z173,Z4124,Z173,Z173⟩,⟨(R u24 Z1091 24),Z5196,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2095,Z6714,Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z7460,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z392,Z4306,Z392,Z392⟩,⟨Z1301,Z5323,Z1301,Z1301⟩,⟨Z2254,(R Z6867 u118 118),Z2254,Z2254⟩,⟨(R u127 Z3250 127),Z7705,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4644,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,Z5508,Z1509,Z1509⟩,⟨(R u49 Z2522 49),Z7095,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3546⟩,⟨⟨Z917,Z4812,Z917,Z917⟩,⟨Z1871,Z6035,Z1871,Z1871⟩,⟨Z2771,Z7226,Z2771,Z2771⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 Z979 52),Z4898,(R u52 Z979 52),(R u52 Z979 52)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6203,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u127 Z2850 127),(R Z7256 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z4194,Z247,Z247⟩,⟨Z1168,(R Z5227 u90 90),Z1168,Z1168⟩,⟨Z2140,Z6755,Z2140,Z2140⟩,⟨(R Z3119 u116 116),Z7587,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z466,(R Z4374 u90 90),Z466,Z466⟩,⟨Z1375,Z5360,Z1375,Z1375⟩,⟨Z2355,(R Z6941 u108 108),Z2355,Z2355⟩,⟨(R u127 Z3298 127),(R (R Z7762 u98 98) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z715,Z4712,Z715,Z715⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z5628,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z7127,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3919 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5073,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2029,(R Z6527 u118 118),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z7286 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4245,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1201 24),Z5256,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2159,Z6784,Z2159,Z2159⟩,⟨(R u127 Z3164 127),(R Z7638 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4418 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u96 Z1427 96),Z5412,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2386,(R Z7007 u118 118),Z2386,Z2386⟩,⟨Z3380,(R Z7845 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),Z4772,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1772 36),Z5824,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2633 113),(R Z7166 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1076,Z5167,Z1076,Z1076⟩,⟨Z2065,(R Z6611 u108 108),Z2065,Z2065⟩,⟨Z2986,Z7425,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z344 79),Z4286,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1289,Z5304,Z1289,Z1289⟩,⟨(R Z2236 u108 108),(R Z6837 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3225 u118 118),(R Z7678 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨Z1482,Z5452,Z1482,Z1482⟩,⟨Z2475,Z7047,Z2475,Z2475⟩,Z3489⟩,⟨⟨Z875,Z4795,Z875,Z875⟩,⟨(R u36 Z1827 36),Z5858,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2706 49),Z7195,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4136 u90 90),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1095,Z5203,Z1095,Z1095⟩,⟨Z2109,Z6722,Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z7478,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4314 u90 90),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1305,(R Z5327 u90 90),Z1305,Z1305⟩,⟨Z2318,(R Z6891 u98 98),Z2318,Z2318⟩,⟨(R u127 Z3257 127),Z7717,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,Z4660,Z669,Z669⟩,⟨Z1519,(R Z5530 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z7100,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3563⟩,⟨⟨Z949,(R Z4824 u90 90),Z949,Z949⟩,⟨(R Z1893 u38 38),Z6075,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),(R Z7233 u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u52 (R u24 Z983 24) 52),Z4902,(R u52 (R u24 Z983 24) 52),(R u52 (R u24 Z983 24) 52)⟩,⟨Z1978,Z6220,Z1978,Z1978⟩,⟨(R u52 Z2860 52),(R Z7263 u118 118),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4200 u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5232 u90 90),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2144,Z6763,Z2144,Z2144⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7593 u98 98),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4396 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1390 u95 95),Z5395,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2364,Z6973,Z2364,Z2364⟩,⟨Z3318,(R Z7777 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u80 80),Z4724,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1659,Z5683,Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R (R Z7135 u98 98) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,Z5081,Z1046,Z1046⟩,⟨(R u36 Z2037 36),(R Z6543 u98 98),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2953 113),Z7328,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z294,Z4250,Z294,Z294⟩,⟨Z1235,Z5290,Z1235,Z1235⟩,⟨Z2181,Z6809,Z2181,Z2181⟩,⟨Z3194,(R Z7645 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4444,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 Z1438 96),Z5416,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u102 Z2392 102),Z7026,(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3420⟩,⟨⟨(R u15 Z762 15),Z4780,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z5832,Z1809,Z1809⟩,⟨(R Z2645 u116 116),Z7176,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1080 24),Z5181,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2076,Z6639,Z2076,Z2076⟩,⟨Z3008,Z7433,Z3008,Z3008⟩⟩,⟨⟨(R u24 Z356 24),Z4294,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1293,Z5309,Z1293,Z1293⟩,⟨Z2241,(R (R Z6843 u98 98) u108 108),Z2241,Z2241⟩,⟨(R Z3229 u118 118),(R Z7687 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4510,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1496 u95 95),Z5493,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2479,Z7052,Z2479,Z2479⟩,Z3496⟩,⟨⟨Z888,(R Z4799 u90 90),Z888,Z888⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5869,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u49 Z2719 49),Z7215,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4168,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1110,Z5207,Z1110,Z1110⟩,⟨Z2121,Z6732,Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z7567,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4342,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1310,(R Z5336 u90 90),Z1310,Z1310⟩,⟨Z2328,Z6901,Z2328,Z2328⟩,⟨(R u63 Z3265 63),(R Z7732 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z691,Z4668,Z691,Z691⟩,⟨(R u96 Z1530 96),(R Z5564 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2531 113),Z7106,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3574⟩,⟨⟨Z960,Z4835,Z960,Z960⟩,⟨(R u102 Z1899 102),Z6103,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2811 63),Z7239,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z4880,Z969,Z969⟩,⟨Z1923,Z6139,Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z7247,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4180,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5215,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2133,(R Z6746 u118 118),Z2133,Z2133⟩,⟨(R u52 Z3086 52),(R Z7573 u108 108),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5345,Z1355,Z1355⟩,⟨Z2343,Z6908,Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R (R Z7743 u98 98) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z697,Z4684,Z697,Z697⟩,⟨(R u96 Z1542 96),(R Z5579 u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2536 113),(R Z7118 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,Z5060,Z998,Z998⟩,⟨Z2007,Z6419,Z2007,Z2007⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7277,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z281,Z4228,Z281,Z281⟩,⟨(R u24 Z1186 24),Z5244,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2149,Z6771,Z2149,Z2149⟩,⟨(R u63 Z3128 63),Z7604,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4410 u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1398,Z5401,Z1398,Z1398⟩,⟨(R u102 Z2376 102),(R Z6987 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3326,(R Z7803 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4752,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5704,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z7146,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3998,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1057,Z5095,Z1057,Z1057⟩,⟨(R u36 Z2048 36),(R (R Z6563 u98 98) u118 118),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2965,(R (R Z7357 u98 98) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R Z4260 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,Z5296,Z1273,Z1273⟩,⟨(R (R Z2188 u98 98) u108 108),Z6820,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3201,Z7652,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z599 76),Z4460,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1468,(R Z5429 u90 90),Z1468,Z1468⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7037,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4785 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,Z5843,Z1817,Z1817⟩,⟨(R u52 (R u36 Z2664 36) 52),(R Z7183 u108 108),(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4046,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u24 Z1088 24),Z5193,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2089,(R (R Z6683 u108 108) u118 118),Z2089,Z2089⟩,⟨(R Z3017 u90 90),(R (R Z7451 u98 98) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z380,Z4302,Z380,Z380⟩,⟨Z1298,Z5314,Z1298,Z1298⟩,⟨Z2248,(R Z6854 u118 118),Z2248,Z2248⟩,⟨(R u63 Z3247 63),(R Z7696 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4636,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,Z5505,Z1506,Z1506⟩,⟨(R u49 Z2510 49),(R Z7077 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3525⟩,⟨⟨Z913,Z4809,Z913,Z913⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5992 u98 98),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2755,Z7221,Z2755,Z2755⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 Z974 52),Z4888,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u102 Z1965 102),Z6155,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2841 127),(R (R Z7252 u98 98) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4190,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1133 24),Z5221,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2137,Z6752,Z2137,Z2137⟩,⟨Z3101,Z7581,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z5351,Z1364,Z1364⟩,⟨Z2348,(R Z6915 u118 118),Z2348,Z2348⟩,⟨(R u127 Z3295 127),(R Z7758 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z705,Z4700,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5584 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z7123 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1017 u88 88),Z5070,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2024,Z6503,Z2024,Z2024⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7282,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z285,Z4240,Z285,Z285⟩,⟨(R u24 Z1194 24),Z5252,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2153,(R Z6777 u118 118),Z2153,Z2153⟩,⟨(R u127 Z3154 127),(R Z7626 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4414 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5406,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R u102 Z2382 102),(R (R Z6999 u98 98) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3372,(R (R Z7835 u108 108) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z737 15),Z4769,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,Z5819,Z1765,Z1765⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z7161 u118 118),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1072,(R Z5113 u90 90),Z1072,Z1072⟩,⟨(R u102 Z2059 102),Z6587,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2981,(R Z7391 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),Z4268,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),Z5301,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2214,(R Z6829 u98 98),Z2214,Z2214⟩,⟨Z3216,Z7672,Z3216,Z3216⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4488,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1478,Z5447,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7043 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4792,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1822 36),Z5850,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2669 52),Z7190,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4126,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1092 24),Z5200,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2104,Z6715,Z2104,Z2104⟩,⟨(R u63 Z3031 63),Z7467,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4308,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1302,Z5324,Z1302,Z1302⟩,⟨(R u36 Z2256 36),(R Z6877 u108 108),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3251 127),(R Z7707 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4648,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z5519 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z7096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3547⟩,⟨⟨Z922,(R Z4819 u90 90),Z922,Z922⟩,⟨Z1886,Z6059,Z1886,Z1886⟩,⟨(R Z2774 u38 38),Z7227,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 Z980 52),Z4899,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z6207,(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u127 Z2852 127),Z7257,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z261,(R Z4197 u90 90),Z261,Z261⟩,⟨Z1171,(R Z5228 u90 90),Z1171,Z1171⟩,⟨Z2141,Z6757,Z2141,Z2141⟩,⟨(R Z3120 u108 108),(R Z7588 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z476,(R Z4376 u90 90),Z476,Z476⟩,⟨Z1381,Z5361,Z1381,Z1381⟩,⟨Z2358,(R Z6944 u118 118),Z2358,Z2358⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7768 u98 98) u118 118),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨Z716,Z4716,Z716,Z716⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5635,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z7128 u98 98),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3978,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1022 u88 88) u116 116),(R Z5074 u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2030,(R Z6535 u98 98),Z2030,Z2030⟩,⟨(R u113 Z2946 113),(R Z7288 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4246,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R u24 Z1203 24) u32 32),Z5257,(R (R u24 Z1203 24) u32 32),(R (R u24 Z1203 24) u32 32)⟩,⟨Z2168,Z6786,Z2168,Z2168⟩,⟨(R u127 Z3166 127),Z7642,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4420 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1428 76),Z5413,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u102 Z2388 102),Z7008,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3395,(R (R Z7848 u108 108) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),Z4776,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1773 36),Z5827,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2634 113),(R Z7168 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1077 24),Z5168,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z2070 102),Z6615,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2989,Z7426,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),Z4288,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1290,Z5305,Z1290,Z1290⟩,⟨(R Z2237 u108 108),Z6838,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3226,(R (R Z7680 u108 108) u118 118),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z619 15),Z4502,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1490,Z5490,Z1490,Z1490⟩,⟨Z2476,(R Z7048 u108 108),Z2476,Z2476⟩,Z3491⟩,⟨⟨Z878,Z4796,Z878,Z878⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5863,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u49 Z2707 49),Z7196,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3742⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4140,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1096,Z5204,Z1096,Z1096⟩,⟨Z2110,(R Z6726 u108 108),Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R (R Z7481 u108 108) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4318,Z406,Z406⟩,⟨Z1306,(R Z5328 u90 90),Z1306,Z1306⟩,⟨Z2319,Z6892,Z2319,Z2319⟩,⟨(R u127 Z3260 127),(R (R Z7725 u108 108) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,Z4661,Z671,Z671⟩,⟨Z1520,(R Z5561 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2528 113),Z7101,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3564⟩,⟨⟨Z950,(R Z4825 u90 90),Z950,Z950⟩,⟨(R Z1894 u38 38),Z6079,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),(R Z7236 u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 Z985 52),Z4903,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z1980,(R Z6227 u118 118),Z1980,Z1980⟩,⟨(R u24 Z2863 24),Z7264,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z273 u38 38),Z4204,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5233 u90 90),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2145,Z6764,Z2145,Z2145⟩,⟨Z3124,(R (R Z7595 u98 98) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z486 76),(R Z4400 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1392 u95 95),Z5397,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2367,(R Z6977 u108 108),Z2367,Z2367⟩,⟨Z3320,(R Z7782 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z720 u80 80),Z4726,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5689,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R Z7136 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1048,Z5084,Z1048,Z1048⟩,⟨Z2038,(R Z6547 u98 98),Z2038,Z2038⟩,⟨(R u113 Z2955 113),Z7331,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨Z1236,Z5291,Z1236,Z1236⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6813 u108 108),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3195,(R Z7646 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),Z4448,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z5417,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R u102 Z2394 102),(R Z7027 u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3451⟩,⟨⟨(R u15 Z767 15),Z4781,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),Z5833,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u52 (R u36 Z2653 36) 52),Z7177,(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1082,Z5183,Z1082,Z1082⟩,⟨(R Z2081 u100 100),(R Z6647 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3013 u90 90),(R Z7442 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u24 Z365 24),Z4296,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1294,Z5310,Z1294,Z1294⟩,⟨Z2243,(R (R Z6846 u98 98) u118 118),Z2243,Z2243⟩,⟨(R u63 Z3235 63),(R Z7688 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4512,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1497 u95 95),Z5496,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z7058 u98 98),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3498⟩,⟨⟨Z889,Z4800,Z889,Z889⟩,⟨(R u36 Z1833 36),Z5870,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2739 113),Z7216,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4172,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1119,(R Z5208 u90 90),Z1119,Z1119⟩,⟨Z2122,Z6735,Z2122,Z2122⟩,⟨(R u127 Z3062 127),(R Z7568 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4346,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,(R Z5337 u90 90),Z1311,Z1311⟩,⟨Z2331,Z6902,Z2331,Z2331⟩,⟨(R u63 Z3266 63),(R Z7734 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z692,Z4672,Z692,Z692⟩,⟨Z1534,(R Z5569 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2532 113),(R Z7108 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3575⟩,⟨⟨Z964,Z4842,Z964,Z964⟩,⟨(R u102 Z1901 102),Z6119,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2814 63),Z7241,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25361 ok25361)
