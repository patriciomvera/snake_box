import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s30673 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 860169) (lf 8043708236831480463376) (lf 860169) (lf 860169)) (node (lf 51132458688525) (lf 105015306240008) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 9003001976861882023948) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 109962102800412) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325524299827) (lf 1116978477548601372) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 1004406082405629994) (lf 46734814781461) (lf 46734814781461)) (node (lf 113643749955258445950943320) (lf 8117414160427787976742) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537312389) (lf 107214463991860) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 918829987132964910) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 1044946177043005514) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 7969903268128231079992) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730829) (lf 1117004870861127756) (lf 121508719730829) (lf 121508719730829)) (node (lf 1614019) (lf 918844288031883328) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 103359462211592) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 8117540285406610391122) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898317) (lf 927827290380140572) (lf 33538124898317) (lf 33538124898317)) (node (lf 13758931085) (lf 120959097602056) (lf 13758931085) (lf 13758931085)) (node (lf 7718199347) (lf 9002812830075578630164) (lf 7718199347) (lf 7718199347))) (node (node (lf 918820095555379332) (lf 98966985670700) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134702859460787) (lf 1080962874132037676) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106488855) (lf 1004423675128807474) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238713) (lf 9002812842170206535722) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642887) (lf 1116999922186387510) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 900825490670485556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 1044957723592818776) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 9002893916859104002108) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564833) (lf 1080981571400237142) (lf 1564833) (lf 1564833)) (node (lf 1026932878448541828) (lf 1080976074177642572) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803303) (lf 120952453726216) (lf 136905372803303) (lf 136905372803303)) (lf 3350935))) (node (node (node (lf 1105927) (lf 107212047745040) (lf 1105927) (lf 1105927)) (node (lf 131403384971407) (lf 7527091322972686172188) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 1004423672578670604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316500) (lf 8117450179329202356244) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 44531361882121) (lf 117660831105068) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957911) (lf 963875879145439276) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 1099000916973879352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056427) (lf 6936804531906789441586) (lf 2056427) (lf 2056427))) (node (node (lf 3959660571) (lf 1080971125435793466) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 8855355988668131672116) (lf 12685107381) (lf 12685107381)) (node (lf 942187) (lf 882786895388639240) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 909834882237677636) (lf 3293443) (lf 3293443))) (node (node (lf 270353) (lf 918813493921415184) (lf 270353) (lf 270353)) (node (lf 8486466157489704943750) (lf 927853679062138956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 747674509326467084) (lf 1958123) (lf 1958123)) (lf 3227975))) (node (node (node (lf 5033517067) (lf 963877532305375248) (lf 5033517067) (lf 5033517067)) (node (lf 11289920815357093109778) (lf 981894680399265820) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 102158438002440724053245970) (lf 1004423673115541524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 8560280123490093989908) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 927848737299611694) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 981897974504865836) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 1004423676336767044) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248788669) (lf 8117540267814424346674) (lf 17248788669) (lf 17248788669))) (node (node (lf 51131384569877) (lf 112163609141324) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 9150449851752004452406) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1597603) (lf 846770192460890120) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 8117513257211776352326) (lf 3293461) (lf 3293461))) (node (node (lf 6912663591) (lf 9150404794865009737744) (lf 6912663591) (lf 6912663591)) (node (lf 99739700883462732043010058) (lf 981902372551442516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957100675276) (lf 8117414146134136815628) (lf 131957100675276) (lf 131957100675276)) (lf 3277139)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 981863889644453904) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458639373) (lf 105015977410568) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723024) (lf 7231871355800711905300) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 86321394720907) (lf 918841536836894748) (lf 86321394720907) (lf 86321394720907)) (node (lf 4094107701) (lf 109962840096812) (lf 4094107701) (lf 4094107701)) (node (lf 51133264076821) (lf 1004423674591936554) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445145505848) (lf 9002893904764476096550) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 1080971125033140276) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 900819993112264756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 122610042732624) (lf 6241869909) (lf 6241869909)) (node (lf 2056415) (lf 1044936275599687736) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939724) (lf 981897979403911246) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 1117002671636545600) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 107757508788232) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 9003002018643323879512) (lf 3522863) (lf 3522863)))) (node (node (node (lf 73733) (lf 3539321) (lf 73733) (lf 73733)) (node (lf 61026049810471) (lf 1080949679992438812) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523139655) (lf 134153237331976) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 828743700665794580) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 107214866432044) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025301) (lf 918834384642424876) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617969311018801217558) (lf 1099000916571226162) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 141303956054201) (lf 846770193803214890) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139159) (lf 109964250529850) (lf 14564139159) (lf 14564139159)) (node (lf 35738222026781) (lf 8855301945472603127860) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827031) (lf 1099000919389798492) (lf 1827031) (lf 1827031)) (node (lf 2105593) (lf 8560199080687033729084) (lf 2105593) (lf 2105593))) (node (node (lf 1564827) (lf 1117024662070427760) (lf 1564827) (lf 1564827)) (node (lf 12027736546106338197510) (lf 981897981886939214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835899593) (lf 1044953867785797640) (lf 136904835899593) (lf 136904835899593)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 878301992559493136) (lf 4765048839) (lf 4765048839)) (node (lf 16174669969) (lf 7527109337371195686940) (lf 16174669969) (lf 16174669969)) (node (lf 7583965263) (lf 1004393986301149204) (lf 7583965263) (lf 7583965263)) (node (lf 16712114419) (lf 7748542319452104507412) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389081661512712200) (lf 131954482479148) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135801968418983) (lf 113263120072748) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 122608163618876) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 846774591849726002) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 109964250579008) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 8043708256622689763380) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 1098959680723648520) (lf 1990885) (lf 1990885)) (node (lf 3227913) (lf 972885277557784644) (lf 3227913) (lf 3227913))) (node (node (lf 12953329821) (lf 1116971880478507024) (lf 12953329821) (lf 12953329821)) (node (lf 128107668906181) (lf 981896874993287244) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 7969759128750899150860) (lf 16040943819) (lf 16040943819)) (lf 3244363))) (node (node (node (lf 13624254603) (lf 89620667007004) (lf 13624254603) (lf 13624254603)) (node (lf 102816485367955) (lf 918820091528314908) (lf 102816485367955) (lf 102816485367955)) (node (lf 981902380672499858) (lf 1099000914557960212) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 8560054953404329705510) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 981891932828155950) (lf 14161436819) (lf 14161436819)) (node (lf 8120705081) (lf 119852807913516) (lf 8120705081) (lf 8120705081)) (node (lf 12765696388745191374874) (lf 1004413780866187334) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1810621) (lf 7305757431078695960632) (lf 1810621) (lf 1810621))) (node (node (lf 85837127663781805736280076) (lf 13423370324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 918834385179476022) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 860261) (lf 1044932977064558600) (lf 860261) (lf 860261)) (node (lf 3490077) (lf 990902974870585418) (lf 3490077) (lf 3490077))) (node (node (lf 127005875298439) (lf 9150449830861283524624) (lf 127005875298439) (lf 127005875298439)) (node (lf 113813212455051) (lf 8855419057754612645974) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960495) (lf 8117450174931155845132) (lf 7449960495) (lf 7449960495)) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 129204361715851) (lf 9150666003643397701648) (lf 129204361715851) (lf 129204361715851)) (node (lf 121509793849541) (lf 108864469516296) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974511) (lf 6567806583544469602324) (lf 1974511) (lf 1974511))) (node (node (lf 112709673787525) (lf 107212853379100) (lf 112709673787525) (lf 112709673787525)) (node (lf 4094074901) (lf 837768490630152236) (lf 4094074901) (lf 4094074901)) (node (lf 64327672045637) (lf 860288695843356722) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 1044926379995037734) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 878307492667850806) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 9150404814656219037748) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398294557) (lf 134155384815696) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 8560262128882793775160) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 1117005970372755534) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 8855355995265201438784) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 1098986069003108360) (lf 16577781959) (lf 16577781959)) (lf 3309875))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 6862999529118679597084) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12322920481182758551566) (lf 1004403881369075724) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846315699) (lf 9002839851673342902292) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 13423370284) (lf 13892722831) (lf 13892722831)) (node (lf 1098979476296319124) (lf 109963645501484) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415315) (lf 1004413779926663224) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 7453367404769078444074) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139169) (lf 927848738104918074) (lf 14564139169) (lf 14564139169)) (node (lf 35738221977645) (lf 109963243061300) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241787937) (lf 765688905285599240) (lf 6241787937) (lf 6241787937)) (node (lf 17249018049) (lf 1044938474622943292) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826967) (lf 7526974222785304559632) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 119860189937748) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 6789068428839538032652) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 878307490117713936) (lf 13355901063) (lf 13355901063)) (node (lf 16107552912) (lf 900825489059872796) (lf 16107552912) (lf 16107552912)) (node (lf 5436448785) (lf 1004403881905946644) (lf 5436448785) (lf 5436448785)) (node (lf 136905641205941) (lf 1098959680724140052) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1204243) (lf 878301994572759086) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 136352864600108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 1044957721713770556) (lf 14564384969) (lf 14564384969)) (node (lf 2056437) (lf 9002857882564526833714) (lf 2056437) (lf 2056437))) (node (node (lf 14698111123) (lf 927848738507571264) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 981883680853753908) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 846767993437601800) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 8117513256112264724548) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 900818891184701456) (lf 1368227) (lf 1368227)) (node (lf 1044953874296258756) (lf 9150548943038434689100) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15772246187) (lf 7969795157547918180364) (lf 15772246187) (lf 15772246187)) (lf 3490125))) (node (node (node (lf 13624369291) (lf 810737553593761820) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 9150503880653881835548) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076883) (lf 1004413778718703654) (lf 51133264076883) (lf 51133264076883)) (node (lf 9150697582724241866934) (lf 828753596270444582) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801187861) (lf 837768497676632116) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 1080983764853276716) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439131) (lf 1004423676470984774) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 9002857885863061717048) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186381) (lf 136352864952440) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526433) (lf 864793388674187322) (lf 12953526433) (lf 12953526433)) (node (lf 1908965) (lf 909828284765110280) (lf 1908965) (lf 1908965)) (node (lf 3522847) (lf 8117540281008563880010) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981061849222) (lf 1080973871396290576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 105012755791880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 8117477196528920117260) (lf 16175194319) (lf 16175194319)) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3178869) (lf 1335435) (lf 1335435)) (node (lf 1053944578863022218) (lf 837755296490553372) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849485) (lf 12818448392) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105585) (lf 6936777493816350752788) (lf 2105585) (lf 2105585))) (node (node (lf 7526974222789667537028) (lf 1080953531236483100) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447603) (lf 927840484519739436) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974726248130400632900) (lf 1004410480989077554) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956283625) (lf 8560262118987189125158) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1761431) (lf 107214598209590) (lf 1761431) (lf 1761431)) (node (lf 7010609527555859234970) (lf 7600896326860307644468) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241755165) (lf 1044957723190165586) (lf 6241755165) (lf 6241755165)) (node (lf 9445859000902036996286) (lf 7453367414664683094076) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10551816850932691550222) (lf 131952334995540) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1026932878649893058) (lf 927853686846767180) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 972888576092618760) (lf 1908841) (lf 1908841)) (lf 3506487))) (node (node (node (lf 10000375941) (lf 3506559) (lf 10000375941) (lf 10000375941)) (node (lf 11745419407) (lf 810733700471226396) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770998051014) (lf 105012756348940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306159669) (lf 8560136008302017871892) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892706439) (lf 113262784528428) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 109964048203820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 1004421476508172344) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255266907) (lf 990885382684540970) (lf 8255266907) (lf 8255266907))) (node (node (lf 118759605059732) (lf 963877535123947578) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115557187765) (lf 1117002670831239220) (lf 106115557187765) (lf 106115557187765)) (node (lf 1585337443753263136) (lf 1044912086343319560) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3195139) (lf 8117540273311982485564) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 8855139796094808195088) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489772093634) (lf 1117010368754810966) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 8117234002149041668108) (lf 1925227) (lf 1925227)) (lf 3293509))) (node (node (node (lf 1188959098322862084) (lf 927831143100301328) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 1004413777510744084) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 9002956945263654748180) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 109964250431534) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 981896874993221676) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 1004413780731969604) (lf 1794139) (lf 1794139)) (node (lf 16846135485) (lf 990889780731052082) (lf 16846135485) (lf 16846135485))) (node (node (lf 8043618171440365453450) (lf 981891934036115520) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 9150566944242804670516) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 972868784883023880) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 8560262135479863541828) (lf 3490065) (lf 3490065))) (node (node (lf 1315106070263595012) (lf 8043591143241168617488) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 50033081294923) (lf 1117005965339295822) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974501) (lf 8560117989505461846028) (lf 1974501) (lf 1974501)) (lf 3490127))) (node (node (node (lf 15944059559947) (lf 837759151358033948) (lf 15944059559947) (lf 15944059559947)) (node (lf 1482805) (lf 8855364982673246896156) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 1004423674323501094) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077785) (lf 7231970444888118886438) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981059645553156100) (lf 109964250480692) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622837) (lf 810743596075876398) (lf 16711622837) (lf 16711622837)) (node (lf 138003407855771) (lf 122609103142986) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889000144529899582) (lf 8560172056890246201400) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 103914654638221) (lf 112163272949836) (lf 103914654638221) (lf 103914654638221)) (node (lf 565315) (lf 927851486883987514) (lf 565315) (lf 565315)) (node (lf 1876165) (lf 1044936275599491080) (lf 1876165) (lf 1876165)) (node (lf 3326245) (lf 1098993765584617552) (lf 3326245) (lf 3326245))) (node (node (lf 860199) (lf 8855355968876922372112) (lf 860199) (lf 860199)) (node (lf 51132727140427) (lf 105014500835336) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911055) (lf 7969939272735994298380) (lf 16040911055) (lf 16040911055)) (lf 3408225))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3539297) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 7046897673) (lf 8855364976076177129488) (lf 7046897673) (lf 7046897673)) (node (lf 51132727140421) (lf 122607492284424) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323209296) (lf 6567788569145960087572) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 81000833945388945089052676) (lf 109964250284060) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187605) (lf 8855419025868775440412) (lf 3557187605) (lf 3557187605)) (node (lf 64327135158293) (lf 1004410480452206634) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943288) (lf 8560136018197622521894) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147990677) (lf 963877534721294388) (lf 12147990677) (lf 12147990677)) (node (lf 67623924949035) (lf 981880382318870574) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 1044957722653294666) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 8560199078488010473528) (lf 2105535) (lf 2105535))) (node (node (lf 6936696433977169445004) (lf 113260637093966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630403) (lf 927851487286640704) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 972880879511109640) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 9002984000946279481426) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 4094009357) (lf 85767544471580) (lf 4094009357) (lf 4094009357)) (node (lf 14832738445) (lf 122610311200776) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 6936804515414115024916) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 107214463729708) (lf 1171471) (lf 1171471)) (node (lf 134702322573461) (lf 1116991671687872556) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003847) (lf 1044940128856637490) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641107641) (lf 6936804527508742930474) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429905047) (lf 864793393975787578) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 864790090139303988) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1099000919121363032) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 8560181066288524214332) (lf 1056881) (lf 1056881))) (node (node (lf 1826977) (lf 1080983768276009050) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 1117004871196672076) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 127550328799240) (lf 132506789404873) (lf 132506789404873)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 783715955024183312) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 819740899725983772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 1044940126306500620) (lf 5436465229) (lf 5436465229)) (node (lf 112434528969722038816768052) (lf 8560172037099036901396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10035172900632860393480) (lf 119857706909740) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 981890277923356716) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 1004410481660166204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 828760193340211250) (lf 2056411) (lf 2056411))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 9150503893848021368884) (lf 12685107357) (lf 12685107357)) (node (lf 13060808272824844976194) (lf 945837291111350280) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3482023) (lf 8117477227315245695044) (lf 3482023) (lf 3482023))) (node (node (lf 532513) (lf 927820693310373904) (lf 532513) (lf 532513)) (node (lf 119310502125765) (lf 7896134317226884448332) (lf 119310502125765) (lf 119310502125765)) (node (lf 2056427) (lf 8560036924712169029644) (lf 2056427) (lf 2056427)) (lf 3293511))) (node (node (node (lf 9597722763) (lf 981891930814890000) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357227327506) (lf 1080973872201596956) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 102158438020455122562727954) (lf 1044940126843371540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 9003001981259928535060) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 95668451049518) (lf 14161207443) (lf 14161207443)) (node (lf 4362543157) (lf 1080977167783411756) (lf 4362543157) (lf 4362543157)) (node (lf 51133398212635) (lf 1044942878508122180) (lf 51133398212635) (lf 51133398212635)) (node (lf 2007261) (lf 9002983983354093436978) (lf 2007261) (lf 2007261))) (node (node (lf 51131384569869) (lf 112163609403468) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 918844287360794678) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8929278100447367282850) (lf 1044928579017981960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 8117540278809540624454) (lf 3326229) (lf 3326229))) (node (node (lf 100617059360903) (lf 837748701165731856) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 1080981565829988436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 8560136003903971360780) (lf 1957999) (lf 1957999)) (lf 3424597)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 10994736881380184383498) (lf 1080943082922999824) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 100344237589254090412032012) (lf 122608163454984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132323209296) (lf 747678907372978196) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 112709673787531) (lf 927831143905607708) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286613) (lf 918829986595848236) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 1044940128319766570) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955257345633878072) (lf 8560199068592405823526) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691175955) (lf 1116991674574110772) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 7527091336166825705524) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 122610311200848) (lf 6241869901) (lf 6241869901)) (node (lf 2056383) (lf 1098979471933440056) (lf 2056383) (lf 2056383))) (node (node (lf 8117414155484147122316) (lf 981897981551394894) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565911115702338) (lf 7600977398250670227520) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257831) (lf 945863679390810120) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 9003056061838852423768) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 1116978477548273692) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028331806791) (lf 134155384815624) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880275) (lf 7748461254658811691028) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 105564055535660) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460757) (lf 100061195714604) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419557713788950) (lf 1004406083345154104) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136904835801273) (lf 7969840210036866383914) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458901) (lf 918836589504331834) (lf 12416458901) (lf 12416458901)) (node (lf 33539064504365) (lf 9150449850652492824628) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827023) (lf 1099005865245966440) (lf 1827023) (lf 1827023)) (node (lf 2105585) (lf 945859281344397372) (lf 2105585) (lf 2105585))) (node (node (lf 1826971) (lf 702640709660016656) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 1080977173689270350) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 1044956066809085960) (lf 136905372803273) (lf 136905372803273)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 837759150552727568) (lf 11208351879) (lf 11208351879)) (node (lf 16174817425) (lf 837755298235498524) (lf 16174817425) (lf 16174817425)) (node (lf 5436465169) (lf 1004396185324437524) (lf 5436465169) (lf 5436465169)) (node (lf 16443662517) (lf 945837291111841812) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956877) (lf 136350381572140) (lf 9731956877) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 13422460972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901719) (lf 1004418178241675324) (lf 8120901719) (lf 8120901719)) (node (lf 16846250203) (lf 7969840214434912895026) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 918839888039215168) (lf 12550643867) (lf 12550643867)) (node (lf 12685058205) (lf 8855364995867386429492) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 765703198936973320) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 990899676335702084) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 6715425569931664982032) (lf 1319057) (lf 1319057)) (node (lf 1044953874296258756) (lf 1080976068271833164) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943787) (lf 8117333081340843999244) (lf 16040943787) (lf 16040943787)) (lf 3375437))) (node (node (node (lf 11476787339) (lf 85766403620892) (lf 11476787339) (lf 11476787339)) (node (lf 133603213615283) (lf 7896125283639350624284) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089988771729391762) (lf 1004403883113906214) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 6789203551122010554406) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 1080971124630487086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 136347495596076) (lf 106115288719541) (lf 106115288719541)) (node (lf 12765696388745191309338) (lf 122608834707526) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153058959936684220) (lf 7453331383668640809016) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 86322065875085) (lf 117661167542358) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559225) (lf 1116992771199762486) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 1098976173398310920) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 1044946171204337738) (lf 3522845) (lf 3522845))) (node (node (lf 819750800901554310) (lf 918844284810657808) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 9150566962934502342742) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 8560172032700990390284) (lf 7449731119) (lf 7449731119)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 783712100156801052) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980293) (lf 122608834625544) (lf 13758980293) (lf 13758980293)) (node (lf 16175194345) (lf 6789167512429386874900) (lf 16175194345) (lf 16175194345))) (node (node (lf 112710479126669) (lf 963877533110681628) (lf 112710479126669) (lf 112710479126669)) (node (lf 7852236853) (lf 864790088797028396) (lf 7852236853) (lf 7852236853)) (node (lf 51132995510293) (lf 1004403883919212594) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456473) (lf 8560235097389424853030) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237139) (lf 109964250497078) (lf 1237139) (lf 1237139)) (node (lf 102816351084699) (lf 7084387492795500675124) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398229021) (lf 1004421478253002834) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 8560280143281303289912) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 117660831105108) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 8855365002464456196160) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 972886377069330440) (lf 16577781927) (lf 16577781927)) (lf 3359031))) (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (node (lf 11745452199) (lf 7084360458003596869660) (lf 11745452199) (lf 11745452199)) (node (lf 12322920481182758518798) (lf 1004406080392364044) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16309182643) (lf 846758099175309332) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 112161125400620) (lf 11745222795) (lf 11745222795)) (node (lf 1098981675319574676) (lf 102260219002924) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415303) (lf 122607895183416) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302006923448) (lf 882798990822244394) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 101165808402580) (lf 102265520816186) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738221977629) (lf 963880283500363828) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443753328720) (lf 828739301008310280) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 17248952513) (lf 1098981670956695612) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564815) (lf 7600761199080276983824) (lf 1564815) (lf 1564815)) (node (lf 127007083520135) (lf 131954818023508) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129425608) (lf 666609716033650700) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 109964250185744) (lf 13356032135) (lf 13356032135)) (node (lf 131954281660560) (lf 7527136358968959959068) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583965201) (lf 1004406080929234964) (lf 7583965201) (lf 7583965201)) (node (lf 16443547829) (lf 7969939277134040809492) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 837765199141748782) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 927853678659469356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885015) (lf 1098983325056270396) (lf 16711885015) (lf 16711885015)) (node (lf 16846332093) (lf 7748524321546269409330) (lf 16846332093) (lf 16846332093))) (node (node (lf 12550627467) (lf 107215269298240) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 1080962874132299828) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 882796790993436680) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 8560235113882099269700) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 7527082309176361648144) (lf 1400995) (lf 1400995)) (node (lf 127557845983430) (lf 963883575726997582) (lf 127557845983430) (lf 127557845983430)) (node (lf 1974507) (lf 7231952416195958210572) (lf 1974507) (lf 1974507)) (lf 3359055))) (node (node (node (lf 13624500363) (lf 878300893853155356) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 927827290783072284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369477) (lf 122606687223846) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 7969822193439333613606) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 878304193998700596) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 1117024657037197356) (lf 16711622839) (lf 16711622839)) (node (lf 121510733373595) (lf 1044943978019749958) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 882806687403638840) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 136352865214584) (lf 121506572230797) (lf 121506572230797)) (node (lf 17248559289) (lf 8043645209526441345082) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 101160438923272) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 972892974139195472) (lf 3178789) (lf 3178789))) (node (node (lf 8486322024707295297670) (lf 1117002668415320080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 122604941836296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 8560199054298754662412) (lf 16175194287) (lf 16175194287)) (lf 3244381)))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 8633913991695749628042) (lf 864776894657429532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13758980237) (lf 14965932040) (lf 13758980237) (lf 13758980237)) (node (lf 1990771) (lf 801722102901522452) (lf 1990771) (lf 1990771))) (node (node (lf 918813498284261508) (lf 1080971123422527516) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973740181) (lf 98961684070444) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 1004413779524010034) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303956283609) (lf 8560280133385698639910) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159251) (lf 963877534855512118) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 837768492375031860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51132995575837) (lf 1099000918718709842) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105473) (lf 882808886426894396) (lf 2105473) (lf 2105473))) (node (node (lf 1319067) (lf 131954482479188) (lf 1319067) (lf 1319067)) (node (lf 918844288368394372) (lf 112163608494156) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032807) (lf 1044946171204288520) (lf 8121032807) (lf 8121032807)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 734172510832263184) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 8855247889082935050268) (lf 16040452263) (lf 16040452263)) (node (lf 999912930287337614) (lf 122604942393356) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306045013) (lf 9002857866071852417044) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892968591) (lf 10939433004) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 918839882200645676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 1004423675531460664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 1044928579018293290) (lf 8255135803) (lf 8255135803))) (node (node (lf 118759605141654) (lf 981886984287633466) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115557187741) (lf 7600977391653600460852) (lf 106115557187741) (lf 106115557187741)) (node (lf 1585337443484827680) (lf 747678904554258440) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3219847) (lf 8560262131081817030716) (lf 3219847) (lf 3219847))) (node (node (lf 4362346525) (lf 9150287701274697891856) (lf 4362346525) (lf 4362346525)) (node (lf 7896134315035445444742) (lf 1080983770759037018) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960523) (lf 9002677717688710758412) (lf 7449960523) (lf 7449960523)) (lf 3342661))) (node (node (node (lf 1138699) (lf 927848735286345744) (lf 1138699) (lf 1138699)) (node (lf 32439284441139) (lf 918844285615964188) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834460741651) (lf 122605479264276) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147447) (lf 8117540251321749930004) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 918829992434565166) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 1080976068271767596) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 122608700489796) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105589) (lf 1044932977064804402) (lf 2105589) (lf 2105589))) (node (node (lf 1286173) (lf 1080969474624847936) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 9150666023434607001652) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 990883183660941320) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 9002983993249698086980) (lf 3522833) (lf 3522833))) (node (node (lf 1368103) (lf 8855247882485865283600) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 8043744299713359953998) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175112397) (lf 9002839847275296391180) (lf 16175112397) (lf 16175112397)) (lf 3539279))) (node (node (node (lf 24740957921293) (lf 878304192388087836) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639475) (lf 963856087936303132) (lf 3825639475) (lf 3825639475)) (node (lf 64327672045651) (lf 1044940128051331110) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 846767994779959334) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 918841538447507508) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 9150395804158429397038) (lf 16711688377) (lf 16711688377)) (node (lf 138003407790235) (lf 1004418179181199434) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105595) (lf 9002893914660080746552) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 963882483530252364) (lf 121506840682637) (lf 121506840682637)) (node (lf 581699) (lf 918836584202731578) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1098979471933243400) (lf 16443547845) (lf 16443547845)) (node (lf 3522857) (lf 990910671452045392) (lf 3522857) (lf 3522857))) (node (node (lf 7046750217) (lf 9150503874056812068880) (lf 7046750217) (lf 7046750217)) (node (lf 44535388921869) (lf 122606686879752) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911023) (lf 8117513225325939146764) (lf 16040911023) (lf 16040911023)) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 1333122668064718856) (lf 9150512881256066826256) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 44535388872717) (lf 105015708942344) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657395039200723048) (lf 6789149498030877360148) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000834017446539126980612) (lf 918823944650850332) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852171315) (lf 810743593928343596) (lf 7852171315) (lf 7852171315)) (node (lf 51133264076869) (lf 122606955659306) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950812216) (lf 882796791798988838) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12147925125) (lf 981891933230809140) (lf 12147925125) (lf 12147925125)) (node (lf 94905178124558541550665770) (lf 6863008549512073887796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 1099000918181838922) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 972878680488017976) (lf 2056439) (lf 2056439))) (node (node (lf 8117288054694580748428) (lf 113262784577614) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 109964048367680) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 990895278289027080) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 9003002015344788996178) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 1351112876580225036) (lf 963856087935975452) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 990904631520952460) (lf 127556167467016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846332147) (lf 7231952420594004721684) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 100066497314860) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447573) (lf 864791188308672556) (lf 103916265447573) (lf 103916265447573)) (node (lf 47834326425623) (lf 1044957721042681906) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956185305) (lf 8560118005998136262698) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416376981) (lf 878307492936286266) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026805) (lf 7896071253637961613364) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666272924) (lf 1044956072647655516) (lf 121510666272924) (lf 121510666272924)) (node (lf 8657969217) (lf 909830484191166524) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 1080983770423492698) (lf 1269911) (lf 1269911)) (node (lf 56630687948871) (lf 113263120121934) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915977) (lf 990907372917112840) (lf 136904835915977) (lf 136904835915977)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 878297594512916496) (lf 4764803079) (lf 4764803079)) (node (lf 12953444497) (lf 7084387479601361141788) (lf 12953444497) (lf 12953444497)) (node (lf 62127843434573) (lf 1044957718492545036) (lf 62127843434573) (lf 62127843434573)) (node (lf 13724904574675183108148) (lf 9002893894868871446548) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389081661512728588) (lf 119859854393388) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107859607) (lf 1116998268757737516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1004411581171810364) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 8117396152626348228658) (lf 2056379) (lf 2056379))) (node (node (lf 6107389979) (lf 1116999922454822970) (lf 6107389979) (lf 6107389979)) (node (lf 106115557138589) (lf 927840484922605620) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892581) (lf 990873288056143880) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 8560199085085080240196) (lf 3178761) (lf 3178761))) (node (node (lf 1319069) (lf 79170474704912) (lf 1319069) (lf 1319069)) (node (lf 128106595147973) (lf 8855365009061525962828) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925323) (lf 6936741460621285212172) (lf 1925323) (lf 1925323)) (lf 3162443))) (node (node (node (lf 10403029131) (lf 1080971122617221136) (lf 10403029131) (lf 10403029131)) (node (lf 102816619602099) (lf 1117002669220626460) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361377491) (lf 1044957719029415956) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 9003056024455457079316) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 107214061338670) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 1117005965339246636) (lf 66524816023605) (lf 66524816023605)) (node (lf 12765696388745191374922) (lf 1044957722250641476) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2007229) (lf 9003001997752602951730) (lf 2007229) (lf 2007229))) (node (node (lf 85837127537679366701088780) (lf 113263121031246) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 109963377279030) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852597349) (lf 828760191729549320) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 945866977925791818) (lf 3391773) (lf 3391773))) (node (node (lf 127005875364007) (lf 7527136352371890192400) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 1080983764853276756) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 7453367388276404027404) (lf 7584211023) (lf 7584211023)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3375473) (lf 1597573) (lf 1597573)) (node (lf 102816082649227) (lf 1116971880478834704) (lf 102816082649227) (lf 102816082649227)) (node (lf 12249052440094493458444) (lf 107764957872136) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1657395039200673872) (lf 7748380189865518874644) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 112710479093899) (lf 927848736091652124) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825639445) (lf 95663149137964) (lf 3825639445) (lf 3825639445)) (node (lf 48933972254741) (lf 1044957720505810986) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775554793) (lf 972868784883367974) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659603) (lf 1116999922052169780) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648923) (lf 819754093865517108) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 127556167467088) (lf 6241869853) (lf 6241869853)) (node (lf 2023663) (lf 8560235107285029503032) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615890572) (lf 1080977173353726030) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953868503918561476612) (lf 918839882737614912) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 990899676335603720) (lf 16040911047) (lf 16040911047)) (lf 3227955))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 7527055294175667142684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535523106831) (lf 1004384090159480844) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880243) (lf 8117396136133673811988) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 107215269134380) (lf 9731956871) (lf 9731956871)) (node (lf 846777897163571348) (lf 1116992771199516716) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12618104419557713690646) (lf 1004410481391730744) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9445854497302812360920) (lf 8117414162626811232298) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563942549) (lf 918841538850160698) (lf 14563942549) (lf 14563942549)) (node (lf 33539064504349) (lf 918844287226576948) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241853521) (lf 1099005867393450088) (lf 6241853521) (lf 6241853521)) (node (lf 2105537) (lf 972880879511273532) (lf 2105537) (lf 2105537))) (node (node (lf 1237135) (lf 6641530507245635469328) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 1117005970708299854) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063176) (lf 1098999263142838280) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522881))) (node (node (node (lf 13355835527) (lf 878304191582781456) (lf 13355835527) (lf 13355835527)) (node (lf 12886327440) (lf 8043618171436002656284) (lf 12886327440) (lf 12886327440)) (node (lf 62127843434513) (lf 860285395295158292) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712114405) (lf 990873288056635412) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715085) (lf 136352529055788) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925158) (lf 117661166649388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1004423675799896124) (lf 8120901717) (lf 8120901717)) (node (lf 16846250171) (lf 8117414167024857743410) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 918841539252813888) (lf 14698127515) (lf 14698127515)) (node (lf 864795044787683484) (lf 9150512901047276126260) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1876131) (lf 801731996492808200) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 1044942872669454404) (lf 3178765) (lf 3178765))) (node (node (lf 1581217) (lf 6862999522521609830416) (lf 1581217) (lf 1581217)) (node (lf 118760746303684) (lf 1117004865827668044) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250187) (lf 8560054939110678544396) (lf 16846250187) (lf 16846250187)) (lf 3391821))) (node (node (node (lf 13624270987) (lf 783715955829489692) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 8043699236229295472668) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970752647314) (lf 1004406082137194534) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 6936777503711955402790) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 1116999921649516590) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 981902372551442476) (lf 12416639157) (lf 12416639157)) (node (lf 121510733439179) (lf 1004418178912763974) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 846777890384609336) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186389) (lf 119860190797914) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559201) (lf 9150666024534118629430) (lf 12953559201) (lf 12953559201)) (node (lf 958565) (lf 846777889042399240) (lf 958565) (lf 958565)) (node (lf 3359007) (lf 1098989367538090058) (lf 3359007) (lf 3359007))) (node (node (lf 1035927981531652258) (lf 927851484065415184) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 122605479125012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 909804095912099852) (lf 16175194347) (lf 16175194347)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 810733698323677212) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 112713566560397) (lf 111063492804616) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 9002776801278559600660) (lf 17248952553) (lf 17248952553))) (node (node (lf 112710479093893) (lf 981874339434151964) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299797) (lf 109963242799148) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 860290894866645042) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775456441) (lf 9002956955159259398182) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237127) (lf 918841538581725238) (lf 1237127) (lf 1237127)) (node (lf 138001260109979) (lf 900822192135553076) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820749) (lf 1004423677276291154) (lf 6241820749) (lf 6241820749)) (node (lf 1958079) (lf 9003002001051137835064) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 119857706909780) (lf 221199) (lf 221199)) (node (lf 112713432342661) (lf 981890277923520576) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 1044943972181000200) (lf 15503777959) (lf 15503777959)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 11745452175) (lf 900818891990007836) (lf 11745452175) (lf 11745452175)) (node (lf 131405532717255) (lf 1004410478438940684) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 7969840197942238478356) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706443) (lf 112163272884268) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675520925844) (lf 981886979388424236) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119311441649815) (lf 1004418177973239864) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056315) (lf 8560172049193664806954) (lf 2056315) (lf 2056315))) (node (node (lf 118757994446996) (lf 107214866645050) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738221912093) (lf 981894682009878580) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585317652275527712) (lf 846753699786227720) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3162371) (lf 8117513251714218213436) (lf 3162371) (lf 3162371))) (node (node (lf 1826959) (lf 702640712344371216) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 136352864600148) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465800) (lf 7748299120674179547148) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3227973))) (node (node (node (lf 891803995751956615) (lf 918823943845543952) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 131954281660560) (lf 864776895999770652) (lf 131954281660560) (lf 131954281660560)) (node (lf 12396716465226540220432) (lf 1004410478975811604) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1117027414004498612) (lf 8117513229723985657876) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570207763) (lf 864786796906020910) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 112155823800364) (lf 1515577) (lf 1515577)) (node (lf 16711885001) (lf 1099000917242314812) (lf 16711885001) (lf 16711885001)) (node (lf 2056413) (lf 7969903264829696196658) (lf 2056413) (lf 2056413))) (node (node (lf 14698111115) (lf 963877535526600768) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 1116991671688134708) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 909818389160312840) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 9002956971651933814852) (lf 3408145) (lf 3408145))) (node (node (lf 1466531) (lf 7600869285471334072336) (lf 1466531) (lf 1466531)) (node (lf 127557845983428) (lf 981897974504915022) (lf 127557845983428) (lf 127557845983428)) (node (lf 16175161549) (lf 828739302619283468) (lf 16175161549) (lf 16175161549)) (lf 3408207))) (node (node (node (lf 7453250302387237781643) (lf 819744752848519196) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929061900174174208146) (lf 7896134290838605381660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610195) (lf 1004418176765280294) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440393833) (lf 8117396146029278461990) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981059645083369476) (lf 864790095440904244) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 900818893197967406) (lf 12953526453) (lf 12953526453)) (node (lf 138003407855819) (lf 1044957722384859206) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 7748515317645549535288) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 927853684363739212) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 9150449853951027707962) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15638241477) (lf 972878680487821320) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 990907372917112912) (lf 3260709) (lf 3260709))) (node (node (lf 466983) (lf 7600977371862391160848) (lf 466983) (lf 466983)) (node (lf 1679437) (lf 105013292728328) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 990868890010124300) (lf 16040943823) (lf 16040943823)) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 4094009387) (lf 109961632120860) (lf 4094009387) (lf 4094009387)) (node (lf 14832738501) (lf 122609640030216) (lf 14832738501) (lf 14832738501)) (node (lf 7852679251) (lf 7969795161945964691476) (lf 7852679251) (lf 7852679251))) (node (node (lf 918820095555379338) (lf 1116999920441557020) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 134702591025331) (lf 963869282075574316) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 122607492530226) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956283577) (lf 6789203553321033809962) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 981891933365026870) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 8043618184630142189620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839352759550854397980) (lf 1004423677678944344) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 8658034801) (lf 7969876248729490063420) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319063) (lf 136352529055828) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 963882483865796684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121032805) (lf 115454224498696) (lf 8121032805) (lf 8121032805)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 878287698908119056) (lf 13221666949) (lf 13221666949)) (node (lf 16040452239) (lf 9150395794262824747036) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998050958) (lf 1004418175020449804) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306044981) (lf 7748515297854340235284) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 7600842263877932630150) (lf 13086916652) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 927847081589604396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191327264458147414166) (lf 1044940129259290680) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13946292525157864652858) (lf 8117513241818613563434) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 118759605141652) (lf 981891933633462330) (lf 118759605141652) (lf 118759605141652)) (node (lf 12953559227) (lf 918833285667848244) (lf 12953559227) (lf 12953559227)) (node (lf 843877) (lf 828743699054886920) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 9002983988851651575868) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 810727101253910544) (lf 270365) (lf 270365)) (node (lf 8486430125394151096454) (lf 1117012567778066522) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266891) (lf 6272640659568023879692) (lf 8255266891) (lf 8255266891)) (lf 3162439))) (node (node (node (lf 2885787659) (lf 89619862028304) (lf 2885787659) (lf 2885787659)) (node (lf 30240126951443) (lf 927851484870721564) (lf 30240126951443) (lf 30240126951443)) (node (lf 63228026216531) (lf 1004418175557320724) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 8560262109091584475156) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 918841538044854318) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1117004865827602476) (lf 4362543159) (lf 4362543159)) (node (lf 67626206978131) (lf 1004418178778546244) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105565) (lf 1098976173398556722) (lf 2105565) (lf 2105565))) (node (node (lf 33537050976269) (lf 1080971125838446656) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 900825490804703286) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1044926379994693640) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 9003002007648207601732) (lf 3178773) (lf 3178773))) (node (node (lf 3691372583) (lf 9150395787665754980368) (lf 3691372583) (lf 3691372583)) (node (lf 58829979623499) (lf 8855401038958056620110) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974477) (lf 846753701128798220) (lf 1974477) (lf 1974477)) (lf 3211601))) (node (node (node (lf 42333143965709) (lf 864780749122306076) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579221) (lf 981870486714220572) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995624981) (lf 1044957720237375526) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305946681) (lf 7748479278952925855782) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147925139) (lf 927840490224205876) (lf 12147925139) (lf 12147925139)) (node (lf 1116998273120780468) (lf 918844286823923758) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956933029675210) (lf 1004421477716131914) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 7969885253729721565240) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 981896882039767116) (lf 103914386137229) (lf 103914386137229)) (node (lf 614467) (lf 927843783457488954) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 891816085010481160) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 1044956066809086032) (lf 3244331) (lf 3244331))) (node (node (lf 466953) (lf 927820693713305616) (lf 466953) (lf 466953)) (node (lf 51132458688581) (lf 105014769303560) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 9002956940865608237068) (lf 16040714415) (lf 16040714415)) (lf 3473761))))) (node (node (node (node (node (lf 1138821) (lf 3260771) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 963849490866536464) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 122607894986760) (lf 51132727140365) (lf 51132727140365)) (node (lf 1657386792662138960) (lf 6936723450620822208532) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 81000834017453136196747268) (lf 918820090991370268) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64324987412501) (lf 864786790262095916) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672078421) (lf 1004418177033715754) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643491687329514818043960) (lf 7748515307749944885286) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 810733704834072708) (lf 1080962877555081268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 7084369478396991160372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 122609640030288) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 990893079265935416) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 963883583041880142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1728707) (lf 1080973874617516096) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1044938474622779400) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 9003056058540317540434) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 981870486713892892) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 127558314950664) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 7453313349478921994260) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 102265520603180) (lf 5301739535) (lf 5301739535)) (node (lf 134702859493557) (lf 109963377033260) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419557713788998) (lf 1098983324385181746) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956185273) (lf 9002839863767970807850) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563860629) (lf 109963646361658) (lf 14563860629) (lf 14563860629)) (node (lf 35738222026797) (lf 8043645206227906461748) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827035) (lf 1044957723861254236) (lf 1827035) (lf 1827035)) (node (lf 1056833) (lf 8117477222917199183932) (lf 1056833) (lf 1056833))) (node (node (lf 1269903) (lf 1117012567442522202) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 963883583377424462) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803301) (lf 1098993765584617480) (lf 136905372803301) (lf 136905372803301)) (lf 3440961))) (node (node (node (lf 4764917767) (lf 878300893047848976) (lf 4764917767) (lf 4764917767)) (node (lf 16174817455) (lf 900822190524940316) (lf 16174817455) (lf 16174817455)) (node (lf 44535523155985) (lf 1099000914021089292) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087123332661300) (lf 7748524305053594992660) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10035389081661512728584) (lf 131952334995500) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 135802102669479) (lf 112163608428588) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401685) (lf 1004413780195098684) (lf 5973401685) (lf 5973401685)) (node (lf 16846315739) (lf 9002839868166017318962) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 109964049014848) (lf 10537361555) (lf 10537361555)) (node (lf 12953559221) (lf 7896134304032744914996) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 1044916484389896200) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 945863679390908484) (lf 3211529) (lf 3211529))) (node (node (lf 10805813393) (lf 1080943082922672144) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906183) (lf 963882476215369804) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925291) (lf 765688907835981836) (lf 1925291) (lf 1925291)) (lf 3195211))) (node (node (node (lf 11476770955) (lf 1116999919636250640) (lf 11476770955) (lf 11476770955)) (node (lf 133602945179827) (lf 7600977378459460927516) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970954113218) (lf 1098983322371915796) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 6936741474914936373286) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 963877534318641198) (lf 14161240211) (lf 14161240211)) (node (lf 8120639541) (lf 117653516222508) (lf 8120639541) (lf 8120639541)) (node (lf 12765561280206010400794) (lf 1099000917779185732) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16443482301) (lf 9003056040948131495986) (lf 16443482301) (lf 16443482301))) (node (node (lf 85837127663781805736280084) (lf 13423108180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 1117002670965456950) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258181) (lf 972875381952888840) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 972888576092667978) (lf 3473693) (lf 3473693))) (node (node (lf 127005338427527) (lf 7600923328666862616592) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 1117012562409111636) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 882782498147827724) (lf 7584210991) (lf 7584210991)) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 129205167055019) (lf 8855401004873196158992) (lf 129205167055019) (lf 129205167055019)) (node (lf 12249052440094493409292) (lf 122608700391432) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175194345) (lf 9002758786880050085908) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321394720901) (lf 89620667334684) (lf 86321394720901) (lf 86321394720901)) (node (lf 7852204085) (lf 819754091852234796) (lf 7852204085) (lf 7852204085)) (node (lf 64327403610133) (lf 1099000916034355242) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554777) (lf 990883183661285414) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838659591) (lf 837769597188259894) (lf 5838659591) (lf 5838659591)) (node (lf 103916399583387) (lf 8855256909476329340980) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 127558314950736) (lf 51133398294605) (lf 51133398294605)) (node (lf 2023647) (lf 9002956965054864048184) (lf 2023647) (lf 2023647))) (node (node (lf 270359) (lf 1117005968225271886) (lf 270359) (lf 270359)) (node (lf 11953940561512599404548) (lf 8043699256020504772672) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 1044942872669356040) (lf 16040911015) (lf 16040911015)) (lf 3277107))) (node (node (node (lf 106501) (lf 3309947) (lf 106501) (lf 106501)) (node (lf 11142328850567594852366) (lf 783712102706954268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 43435743043599) (lf 1004400582834143244) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 8560117993903508357140) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 13423108140) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675520925874) (lf 864793387331960876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119311441748167) (lf 1004411580903374904) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445854497302812360888) (lf 8560136020396645777450) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14564139157) (lf 927843788759089210) (lf 14564139157) (lf 14564139157)) (node (lf 33539064438813) (lf 927851486481334324) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657805393) (lf 747674506507681800) (lf 8657805393) (lf 8657805393)) (node (lf 17249018097) (lf 990895278289190972) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 900805697044971536) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 117661166649428) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664621465828) (lf 1099005860212703240) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3547567))) (node (node (node (lf 11208417415) (lf 864780748316999696) (lf 11208417415) (lf 11208417415)) (node (lf 16107700398) (lf 9150422815860589019164) (lf 16107700398) (lf 16107700398)) (node (lf 7583965261) (lf 1004400583371014164) (lf 7583965261) (lf 7583965261)) (node (lf 16712114357) (lf 1044916484390387732) (lf 16712114357) (lf 16712114357))) (node (node (lf 87970662170764) (lf 810743601377476654) (lf 87970662170764) (lf 87970662170764)) (node (lf 9076653869361651925142) (lf 131954818023468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043081) (lf 1044940129527726140) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846119099) (lf 8560136024794692288562) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 927847087293972544) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 963869282075836468) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 828753594659684360) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 7969939303522319876164) (lf 3244301) (lf 3244301))) (node (node (lf 12953329809) (lf 7084360451406527102992) (lf 12953329809) (lf 12953329809)) (node (lf 127556839325892) (lf 8855401037858544992332) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846250155) (lf 6789203536828359393292) (lf 16846250155) (lf 16846250155)) (lf 3457357))) (node (node (node (lf 11476885643) (lf 878297595318222876) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 8855355975473992138780) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8929206034056095482002) (lf 1004410480183771174) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 9002812839971183280166) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 819754099167117364) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526455) (lf 1117010363385823276) (lf 12953526455) (lf 12953526455)) (node (lf 138003542139091) (lf 1004421477447696454) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 8560136028093227171896) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 131954818703472) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559293) (lf 900825491073138746) (lf 17248559293) (lf 17248559293)) (node (lf 827461) (lf 882806686598234120) (lf 827461) (lf 827461)) (node (lf 3490079) (lf 8117513259410799607882) (lf 3490079) (lf 3490079))) (node (node (lf 1035923583015338118) (lf 981894679593959440) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 122609103093823) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 7969903243938975268876) (lf 16175194343) (lf 16175194343)) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 1053937981793255562) (lf 819740897712635932) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832738507) (lf 122609103093768) (lf 14832738507) (lf 14832738507)) (node (lf 1974505) (lf 6789203541226405904404) (lf 1974505) (lf 1974505))) (node (node (lf 702640716170477700) (lf 981891931620196380) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7852171285) (lf 918833285130780716) (lf 7852171285) (lf 7852171285)) (node (lf 64327135043605) (lf 1004406082942500914) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775325369) (lf 8117540261217354580006) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1499287) (lf 927848737836482614) (lf 1499287) (lf 1499287)) (node (lf 138001260044443) (lf 7527109350565335220276) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 1044950575089516626) (lf 6241820701) (lf 6241820701)) (node (lf 1827007) (lf 9003056044246666379320) (lf 1827007) (lf 1827007))) (node (node (lf 188431) (lf 119859854393428) (lf 188431) (lf 188431)) (node (lf 125907571875973) (lf 9150666030031676768320) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 111056043720712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719))) (node (node (node (lf 565253) (lf 3408255) (lf 565253) (lf 565253)) (node (lf 16040452267) (lf 7527082315773431414812) (lf 16040452267) (lf 16040452267)) (node (lf 113813078204559) (lf 1004413776973873164) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 8117414150532183326740) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 113260637044780) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1116994970222805036) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 972882535221231672) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 972870983906623530) (lf 8255332443) (lf 8255332443))) (node (node (lf 972878685320429716) (lf 963872585778118714) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 33538661785629) (lf 1080973873812209716) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337443753328672) (lf 76971182751752) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3187075) (lf 9002956967253887303740) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627507527822) (lf 8043483056850111528976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 981902379933450326) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621449416) (lf 7969660049559096819724) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260741))) (node (node (node (lf 1140924423) (lf 918841536031588368) (lf 1140924423) (lf 1140924423)) (node (lf 16107700368) (lf 8043645193033766928412) (lf 16107700368) (lf 16107700368)) (node (lf 1728595) (lf 1004411578487455764) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 8560235087493820203028) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 878307492130979886) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 963882476215304236) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354006221000) (lf 1004411581708681284) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056381) (lf 972875381953134642) (lf 2056381) (lf 2056381))) (node (node (lf 14698373275) (lf 981890282822516800) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 9150548929844295155764) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 91264834125832) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 8117540277710028996676) (lf 3457297) (lf 3457297))) (node (node (lf 434221) (lf 810727103401459728) (lf 434221) (lf 434221)) (node (lf 1663051) (lf 1080977167783460942) (lf 1663051) (lf 1663051)) (node (lf 1925325) (lf 8117396131735627300876) (lf 1925325) (lf 1925325)) (lf 3457359))) (node (node (node (lf 1155085) (lf 878301993364799516) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 8043708243428550230044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369429) (lf 1004421475300212774) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621122665) (lf 8560118003799113007142) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83418980840616371454885892) (lf 878307492533633076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136902151184565) (lf 7527082325669036064814) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410684874907) (lf 1099000917913403462) (lf 120410684874907) (lf 120410684874907)) (node (lf 974959) (lf 8117450199120411656248) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 927853686511222860) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 918844287629230138) (lf 1597507) (lf 1597507)) (node (lf 2007269) (lf 990893079265738760) (lf 2007269) (lf 2007269)) (node (lf 3309861) (lf 1044950569250865232) (lf 3309861) (lf 3309861))) (node (node (lf 319497) (lf 918813494458548240) (lf 319497) (lf 319497)) (node (lf 44535388921925) (lf 122605478772744) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 1044912086343876620) (lf 16040943791) (lf 16040943791)) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 918820090991181852) (lf 3020251149) (lf 3020251149)) (node (lf 121509793800333) (lf 122610042732552) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 8560090972305744085012) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095354028164) (lf 95668450738220) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103915996995733) (lf 981883680853491756) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 1004418177570586674) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238745) (lf 7969795174040592597034) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 9150422829054728552500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 1044953873624399960) (lf 14832853197) (lf 14832853197)) (node (lf 1056889) (lf 8117450201319434911804) (lf 1056889) (lf 1056889))) (node (node (lf 1319055) (lf 981902379597906006) (lf 1319055) (lf 1319055)) (node (lf 1026930679425286276) (lf 981896882375311436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098345) (lf 118753162035208) (lf 8121098345) (lf 8121098345)) (lf 3506491))) (node (node (node (lf 107762072780933) (lf 89619861700624) (lf 107762072780933) (lf 107762072780933)) (node (lf 96218744414351) (lf 6863008536317934354460) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998018190) (lf 1004421473555382284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528305913909) (lf 7969876226739257507860) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187857) (lf 117658683621420) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 105558753935404) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 1044957721445335096) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 8117540263416377835562) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 1269787) (lf 1269787)) (node (lf 103916399665309) (lf 8043699249423435006004) (lf 103916399665309) (lf 103916399665309)) (node (lf 876645) (lf 846758097832804360) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 9003002003250161090620) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 109960826814480) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 1117024662405972080) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 6936723446222775697420) (lf 7181262891) (lf 7181262891)) (lf 3211591))) (node (node (node (lf 5033271307) (lf 107212048072720) (lf 5033271307) (lf 5033271307)) (node (lf 11289920813158069854226) (lf 109961632448540) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 50033618214931) (lf 1004421474092253204) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 9002983966861419020308) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 927837191689322542) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 113255335444524) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398278171) (lf 1004421477313478724) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105533) (lf 7969939293626715226162) (lf 2105533) (lf 2105533))) (node (node (lf 51129237020685) (lf 1116999922857476160) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1098969576328445960) (lf 1990819) (lf 1990819)) (node (lf 3277077) (lf 9003056050843736145988) (lf 3277077) (lf 3277077))) (node (node (lf 3691307015) (lf 7084369458605781860368) (lf 3691307015) (lf 3691307015)) (node (lf 58829979639883) (lf 9150666037728258162766) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876173) (lf 7969840193544191967244) (lf 1876173) (lf 1876173)) (lf 3162451))) (node (node (node (lf 42334217707533) (lf 878307490923020316) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074931) (lf 1080949679992766492) (lf 4094074931) (lf 4094074931)) (node (lf 64327135158341) (lf 1099000915765919782) (lf 64327135158341) (lf 64327135158341)) (node (lf 66527500640313) (lf 7969840207837843128358) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339626131) (lf 927848737702264884) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 927851486078681134) (lf 1531963) (lf 1531963)) (node (lf 8191345281055680184474) (lf 1004423676739420234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 8560181064089500958776) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 1080976073842098252) (lf 121506572181645) (lf 121506572181645)) (node (lf 680003) (lf 981886979388637242) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 909830483788398600) (lf 7047274567) (lf 7047274567)) (node (lf 3391789) (lf 1098999263142838352) (lf 3391789) (lf 3391789))) (node (node (lf 860217) (lf 7896134284241535614992) (lf 860217) (lf 860217)) (node (lf 42336231399437) (lf 122606955347976) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 8117540246923703418892) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p30673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a260698a589c1b383474450e1846a01ac10b50df8ec2207286ec5930b161aba3dfc5790f7d436e2e985d90ac505560aa8fdea1b3014c2ca83c0a1af075436286bf04ed435605b80b300410e461bc8390a1a7154c00a902aa1a30d6c3328117059d433e3938536a07b113c81e4e3f9c7e11d4247848b1c793d3e19490ca9c7f3d3c241847f1c7d3d3e72984971e9d3a1e36185210dd511ae1c3846a9c1b433c70684971d0d433e241847f1c11433619a90cb8a2e42aa74ac1191d2943262418f509ea7125c2418f52a18f1c7c86184590fd61fb441a88310fee1f9483090c5831e12aa2d9c5710b651dae38f84cd0a2e42bc0de880302ce1ebc3b550ab838642aa861c1450d76116427450c1839604ca85fc6c5063542f629484d6a177162c2d950b98bde17b42b150b786b6045c16550b5837a145c859c71f20c21a04858c7fb1047209441150af837a145c29b50698b1616ba7aec23304293d6e7228f5b08ee3d5255bce631eba12047c24a5986f200d407a9069072111ae319846a949f2adc52c8a4f064e28aa74ac5290cd60ec42604e899c1e3a542408e88a15b31a468d848119cd11ae074846aa1571c9c29b901906cd42a60a1845909cd429e4af832912892dd61c285d10ac52ade5ba8ac506522ada852c553002a07c21d0c03b07410c761ac831ca147066c0d28132a14311b4233811d09a2130284fc1a3036204ca84ec1c5034a061a84dc0df08d94266293852908cd425e2c9858f0e3142560e2813296eb0cbc19a8b74a1270e1c06f846aa1231b1418e500b8e56402a847c72d06e942361c3846aa117072c09d5089822e0b42843c1d10b1607b2842c357039a0d1c1ba4fc9814a0d4c2f3872308a6408c30587819f921e02841c0a5046142060e383430a4641f218fc359063d41fe1ac86c5063d41f60a58188a0f717440398218a0f317ec2fb8562871b0de41c6507793d6296c03d8ac6a0eb101c20283fb1e8541ce38286fb0d6541c608c84bea0df066c0d281348417018410547b98fea1ee2836c19b034a04ea3b0c7f50ec141ae1bc840902be3fb480290698f761d8e3d087629b5b36b424a847d1b4d36b66d284831b593ebe2ca8faea0cf03c40b350658ae2162c81650638e161c1c0f38242a0c3133429b505f8bce1d0a82ec5e706aa0294117505b8bce182282cc72308a614e282bd02d0e521c6282ac3830a5614a41e050538d2a1a9c38c5051891e03d2827c24300da02ec1f7478b90561e2a826c1cb027b02c406741398272067409e504b81d211ba15dc35305751ece015838f00b21d1c3d95015869e4052824c02b071d411e1c1804d01760f020f7c1d100a608ec0f75045857e3eba821c06907d941060a6814907d940fe2948fb90042051c0db503d88a611244fa503b8f4640e641a8780a06f06840d980cea06b14e40b290338ff21d964188764a063046409d502f9f921f4a816c6c10d7e158a050c5c90bfd027604e8007014140ae0e881eea05301a41f74faf83a23eba813c5730d4216ba0cac195018940960a184eaa047179c0ee8230887b14ac05d843ca04301a41f8501f8ae217142f0501d8386405480dc53920331eac3ffc8010ffd405e1a982dd202b070c1b45013807203640105011822e0734177813aa01f1aec0a28306a01b0d64366900b8bda1c62804c52706b21b3c38c50078c6603a4139418d8c46158c33086548317062c0cd818ca00b0a1c24b80d301ed400e0e580ce8e8f20b43a3500181ba3ffe01c817d020d3c162148f049ffb02fc1284ffb8d8a1c627fcc2011ae93fde24a86449feb0a4c10e81d89fe7025c0b58175036d3fc630082508e7f1cfc40d86449fdf19bc09182ce8f8b1f1441587b09fdb15ac01a849707250e8620f83a09fd7120c06a80f69fd319bc09184be9fcf06f40cc85370eda20d43fb477581ee1dd43afc80b0ebd3f9634686990e313f8e01d839c9fc31a243c9883510413f7e36185009fbb1a4c35287189fb30e147ec4fdb825604940db4fd98ba201cc1f7439f87020f241cf4fd78d9a0c6a7eac0670466085a06cc0db01b206da21ec5fd08793f4e29585fd08810e6e1c0839a9fa307541518fa29f9f045c17681329f9b14ac21e47c38fea1f0a7e5c6f90c1620cc7e4c83510193f1e41587c48f7b0e041d047378e6e1ef23e7c8130f9d1e361c0878c9f8b1cec3e34fc3823206da3f0c73f0fc13f062bf83a88f7f10741d0478f8e7e1e3a39dc73b0f7d3efe1c0839e8f1b15ec1d0477d8f1a207c3be4fbd81be041a064c0c91f771ff43abc8130ead3ee608e812100413ede08f811b00413ed608a811300413ece361814d0a013ec605280c69f5f014c0f84fad8a4e0f9c21e4367869e0d9a7d5c5e7089e3ea639181c11f4f14e43a1c7fd0e8620443044fa580d608d410d4b73853603741394b6185c60b9c16c8b60956b2dcc1988325156a14245594b739f4a2dcc195850915852dce2848b729f4b2afc5b8c32b16e13e8e06e862904e53e860ce81a503113e7e0e2811702753e760a4814d07e13e660cf81a703113b1e7638f9d1f313e4e7c9828904f63b227cec28f04f63b42763c2891d8d3e6e22c897a9f333e64763c29304fe3b1a7cccec1050a3bc27cbc45313d53e5622889f09f273b0c13f8eec9f23012c02781b697d713342638bea9f1b00ec7c64f8f8072041a7c6c4150741) (ReplayFast.packedGroup 6 0xc8c51e8b2b225a1eac3b48453089227745a6860d221628f459581bb069a1b1488c813f02862d6489ec3e70a054466191816900ee4132306c45313ba2ce419185070a3e2d645aa81cb02864452116ca3d16b60c8c19e8aa3163e0504306822d13ba01ec88581bd223108b61918b5b15460cf458f910b045944c62f28b4c845b06f439181410a721fe43ff876502d2087c116460d947a442c551833d163e0c8c5ad910f147a114c4ee8449169a18340de872302822434485822d0ffe14dc2629130845b1e1c3cf881506121bd4122860515f607e4116513ba26e2d3289cc3e7087944de0e080a70bca182440a87ff0fb214ec21984c5226b0e8c1e6513387ce055c3678502a26341341b5809101163ed4845512f875610fc895c70d09811836104912a8c0f18343788606a25b06ec894510f96862d6c1918723089e443c51e83491656070c890510f864606f428c853920361fe45958765221d44ae1228afaa2531c941b35127814602bc57d85e7224b082411751238eb21eaa890d01b223f14545aa511d8e4e0d9a88dc43d04a1446682c9117a06605a2865c1cb037a147c5ac8b55028644545ad824b16561c9c1b390ab21961eac263876916ae059c08c80ed026944560de872308922d34058813d00ee10640b4843b0eca0eac3fc8b57098e14da80dc72720360d9a889c0a708614446405860aa21f0cf45518b1f010244360a08168a217145c5aa510980d2027a883c169206614e240bc7ad102d441629d91038ffe2052880c5eb046143fe063875b8eb6182a87ec7570ecd1f863f087b6a1f7179430150f98ff61f9c25550f7a0b243d67dd80c6a1e70e3c878c7b90edd43be8418b56a1db20143fb50c7829a2d6285ac7410fed42ce03580731f9903260e0845100fe032429c50a180061dba844c5710b5d420e2638b54a0d7114c0649058a0cb06644035061818a18243adc75b102d41462f8843e8c8715ac321504f9012150a824c57120d140d61d584c0a03b029c063501781d218cc13a500b800a00440834ff380723fca802c38721413fd62858faa9fab19648634fc1899a42ca7d8c35b21113d760de90348f670de43d94f5b870a413a41cc4cd216920de71f8f5a906b009c82848338e3e4182418c34f203920be360900a905b07447ae482b86aa420a412c1d120c9207e1bc9048903700d4835481386f63f02408c56d1fe9200639390168feb00d480247f183a63f521b4c34f06d108be1aa822e8f5f06fc7d842bd86a60af2118c355046108ae1aa822a87c70df41f142b986a60ae2182c351060908b61aa822c86cb0d3c1b24363869e0d8a1b0c34f06c10e3e1bc838e87170de41c5439386f20e4a230c37f08c10ea61bd83a88edb1ebc3b647ad8f5e1eb23c4c7af0f111dee3d7877a8eb71ebc3ad4199900206623b4c8010ed11f4640087d08fb320043ec47a190021fc23acc8010eb11de63d087788ea31e843a8474b8f421d2a001c7f50005202e40988108faf204c3eb478590261e123f1c8250fc51f9e41287e68fdb20c43f647cd90621f323cec8310f391dfe418877e900b20d44024741906a1d023f5c8350fd51f4e41a87d28f3720d43cd4793906a1e4a404c80b10351fce40f87f28f93207c3e4474f903e1d3a3eec82d0fb91dc641587708e6b20ac39a47df90561f7a37cc8370df1201e41c86f8900b20cc37c46bd905e1af22a1c8070a851dc640285428edf20242a141998ede06623b6c77103311d063b6819880071d04001473d8e7a000a39cc73900051cd639a8002a1c300f43de430786a20c1a184c35106110f861be83e087cb0df41f2446386fe118a867c1d321c11efe1c087be82ab149c0aa50bf8386433a84dc359217d3f7e2938fdea11f0d5c84743a187020e82838c52920e12dd60e98b74a1230d64848508181264202842c3872135418e17a9084a08b165482250598382416280ac7272029082e2df820a816f02dc8315041870a4102821c3852085412e319904aa0430e148104fed86f23fb2807c351201d40a61c290289fc70e047f150d98aea0e7a7ebc3591fad3ece2908fb284870d7412144418a561102109c1d30425085e0e98216842b074c10a4f8d870a3e321cec381073913f629384fc87330e041cc43f3870a0fca1f6c38507d90fae1c283ea96e707545b94fa383aa3e8a21dc52b087510e62958438887f14ac21f42cd86b60b32168c35b05a10b4e1ad82d288cf0e1c233432186b20c8218dc35906350c661ac831883e307440f841ed83a207b20f9c1d103e508660e982189f4b074c7d2426f83aa09ba139c1d504e511be1c3846e88d30e1c23441eb83a207aa1dfc383077d130e29484c2898314a426044bf8a5212fa165c35b05950b3e1ad82ce84ef075413b427183aa09c213ac1d504e9086e0e9821a87830e0c1e043bd87060ef21dcc38307710eee1c183ba87df0e141f743f1870a0fc2236c38708d912ee29484ba897b14a425e437586ae0dd27d6c5f11f59141629385048a03149c28044ff8a4e13fa281c5270a053e761c28f9ca1a30e0c86c50a585e6434274ac4d11d2942661c39098a0f7074c83d45618ac242927f4c5291fd1401e0ea90069fdf0d6c7f750eb807a1e320f7c59503dd43a63cc87e990021fa23cac8250f29432e26290cb16a9439e0a58182a1cb04bc1ea46438c86438e1c887b91039)) (q (ReplayFast.packedGroup 6 0x224486890b0a0e05fc41882d51f6a42523c4c7d116562a8c0ca8197038e08947d18b5b04922bec3c4907d03122c7c0a483270412084c7544789832a3e8c5ad824915f61f4459581971546071c28385230a4245745a18b59064e2c7c36287888fa32a8c0ca8197038e0894486890b06ae092c1228b5b15f6179c80d80930112023c0658b431f6a1c8c3048815101a1ffc3e8903920b6431c2858b590a4e05340db50c78a723cbc0c8821d045d416e0cb819501262d0c03b81c70a0e05fc0b98533081e2d540db848d18b5406e0ca824b16b6091457d85e706aa065c0e38225211e1c8c80d8b43218e182440a87ff0a720644811916aa0372bec5518195032e071c11285232102062458f814923513e8e0cb8723032a071c11280cf027a028c7cc8b4d0a4614845a1918d16b11f6e0ab831c832f28f40cb8b43154606540de91931656092c5ad8195037a416a3c4c195044a033c09e80a3034e2d3418f917d040e1f6c3c491449873151c2ab8654832f06545518a3d032e0cd4595824b16b6091457d85e70e4606f430488150ffe442c29c4197947a06f40cb91191655065e0ca8225049636040fb82011cf63cc42ef9068832b277455181950382065c5959131168630e40a6814b16b22c7c2858327203530e68988195032e2cac7d18c39154608948908327163e1b1418f8067013600e489bc1c5030d44864ee81c1032e2cac8989121168544c62ee8b5b22ae065c5958727187201dc4ee81c12335065e61c807713ba455c1238b5b032e45844ee8195187201dc8ab824716b6065c8af890b121a06540e49157187202540468fb5048e2d6c391835700ee27740e09131036e2ce42958b4d084244da0cbc723032d455e0ca8c3900ee2a8c4ee8afb230e458457d915722eb17745ad515793ba06540e08c3900ee0294062875320722a8c112915720ba2c7c10391849f4730e403b89dd032a07045518507235a461c8ba8b2a987308940ca8aa323062cac8d88ddd064e2c7c0a586c5121624348d6818b187630e418e82570e561bac3148fa30c22436c3368718a363460c4ee8aa300fe2d0c8d7c5dd04ad46b60ca872713ba070455182250a0e148c290901b0a722d0c19387fd00fe2c7c3ab918702961b1418f80c515f6083c10680a707e210f45a651a9a35a08241098dc6a307089455191a9032a07248c191aaa35b2c7c551822515f6084c10482231d5146ae6fa82231e5d46a64ee819503822a8c2838523168601fc8c3917595f6091c8ba8b5aa2e7368c0fc8d56832f07048b98538832b2a8c4ee8225147a01ec0ca8b5b032e2cac19a913b1bb9469e2b98654a277177404e4197832a2d6c308819516b61cac55189dd147a01ec0cb85191fe317745a14195832a3fc404e89dd0e46106c210843d22762ce20cacaa3147a277403d8195221637d20cac9dd147a06545a18ff1154601ec0dc850720b21ff43ab80c5014e2d3420b843c9f773eec8b451a58fda1fe28d1c367234305a43b487aaa33f029c062519da2b60e428cdc41b087a2d348ccc5e5014e41828cbc119098546563168670a327146419a901aa07f023c81f50238bce408c3c08608a323051c0a48020a18f0894283850b218d416e39185190a721ff4405824520b62bea8c7c627212546362f283d90c1240bc218518b8fda1f528c4c80d0c11461e0e08225014a03143a9875720721ff429c86f1045e081c1048b1f230b052c83f51838a0e08940c4915f829a457a8c0c57b0ca944c605180bb226241828bfc6670e3145f61ec917b8bd610c28bcc62d0e3145de2f5822ea2eb41648b9d06b0ffa202c1008606a2e3072483e516f8f561ffc29d50c7a18e06228b6c7350ee60762588c0a50bce41820cbc1b9044a0d5c1238afb1546029406287530eae40e43fe85390de208bc41582070412077458f8b110d8a41fc18d819b0356423c1618718832b146403e81b920b21fe43fe87650eae06540cb8b2b04070cd45514197837201f428c90590ffa1d5c062819710161fec3ca906b0e4608943048607039a1bdc0fd8203211e0af48b5c2ef162145a605280c4a2cf1c3412151658b8e08528b1c57b1f7d3f0e2948fc2a29304048a45161a23e2d0a8afcb590a122d528aec1c3203544168828608a267050c0a08b5922662c7a1cdc03b07351dfe392877ea2b71de43dd51599f7614ea8abc0a50412031482e9155a0721d4a8a9c1ad0265454635d83d909d5453e0548432a29b1b3c28244ad8cba04442565113822e0b3a87ec5e5222543be01c8098a1070d9c89180c48eff44b4116c8170c11089611685dd045a0c8c5a190ef06920d0c59581c32242070c88e87a50efe2ce45518b1f08a2110c4ee8b4d049217c4058843f15f60eac1048b572106101c1125083a10642aa877cb43045a0c8c51e81bd0a3243bc80d8b2b067a092c1238aa3163e277457d8081028202940b490fd018943be5a18a3d0a3208b4191845108862ce44ee8b4d049617c4058843f16560eac87790aaa2970514275514981f600828a3c19f035a04d28a2c0a3016208bc2f58b4c832b06540b451438b1640aa8a0c579073144fe0a68502a24f16541df510f834e033a116c32316b6443c116834906862cac39281c306ce1e8c81c825716b62a8c58f91270c1b071c04980ce845b2d6c8878323147a08b459581bb0c1a4466885901a8c1b) (ReplayFast.packedGroup 6 0xbf268bc7030e221abc0ca8201185219ec6024c91a406345c6268c9101da0d6c1ab8d1f184a07fc60291ad05f9347e069820114b2124c3718d249a2f31348f58c9123fe481c1008c631a2e04bc65e91fd237e322a68bc1af0e2213041e88d1f1666127c8c78d16a3fb48148fe5207a3d60804679520586b20d6c1ab830116262c1458a82df07a213540ca51ff984a18dc64891eb06b20d6c1ae81ff23fe07ac0f68c05001e153c5fa812f04360f445fe83011629480e671920184023032626c279189a324413f91ffa3f634ac1008c28a3f747ec8fec6e5199d47ee10086e5181132464098ca304023002626c279102618dc1428297051e32446268c7b86b60d5c63d51f986b20d6c1ae81eb002209dc2a881ec90270d641ad835d04e209bc2a8801103e5109e8f5835b06ba07ac0f68041001e153c6088c1507de109c40951f7a3d615fc60851ed97f20d6c1ae91ed0a8a07b28fad1e717f147ce2df83e2a3e300143de51eda3da2fe28f7c7270a1620c28f6c35b06ba1ef400281eaa3d70d6c1ae91e98b2a014c0f951e786b60d7484351e58b561ab28f1c54f001e07ca8f0c17d0dd5477e2e29020a3bb15e43de51db86ba0d5c12651d9807a1efa8ebc56f006e07643bb87b9071d47562769020a3a701842df83e4a3a30f242da51cf8af60e828e1c4210f792fe68e18bf8a39b06bc0d08132a39700cc07a51c9879215d41cc51c781d218cc13b51c580761ef28e1c35d06ae185c12750d9807a43628e0c35906ba46e28dfc35906ba45928dec62904e146ee0bf8f8ea1d343a437b51b980ce084a8dbc15f147146ce2bc841d073131ee8d982fc97f331ec1008bf8a36b189c84250f98926120487c90bea35b06bc0d091aca3671c0c38891b18d5e04bc35651ad8d4604d24f8c1bf210527b64f88453089227b24f8c9f108962eaa8bcc63122f146a632d825b05b60ae28bdc0a922f5467e08c813496b307040538b590a75466e0499199838e0622280c1570d9e14028c9c0ab015a0082891d12306d1463633682d2a30f142c1ec84431ed146160e0844b233d1bde32e81110579180e3fd87fd1046202c34486f70c05404e0718020977f019c0e99012975b2efc2248baca30711245315175837a050c2869117a22e14da3cfc1bd0f3d36de0b081631b6d43ee2cf90faa2d7048c26151618cb21a128afc1470305038e07380e3036d455e0c4907d029208628a2d113022e0a7c09b513d85ea04ca885c14b067e060a5efc359029606da5ecc14b063d28365ec844b1419284610b85f5221528165028a1108962f7a502c4530892281288ec5fd017610fa595c11116551e763ce83668f4b070c184c209064e1aec0a2911d06121e763ce87a4a267019c898c5c7042d448681d822ea23f0d0c8c25119838644724f9c9f308962eb288ac44308a227b2865c14b2121278616b89e0a0b718a432a4ff1828614448334d85834e433c18f479f82821aec28683090f3e05a22dbc805231116d62da85450b6d2d6e39181c123312d6621887d70ff92d5e12d900e96ab20543044b4d81ba09ba5a1c12309812ce608c84c089ff0e1c1c284fe9657197415d4b1f837201ec8304aa38df61bfc486c503034e3f323cfc7690f3d242e0ed882a8fa300e404b476784b20b3a112c14309d1080e1c78197810a1d443dd419584061d9c0cb8225121a242c3e881c7032a2d3405885f1087e2ce41d78aa30112023c010814701f6061a551c1c70279065610181c7032a1d9c11284431686024c4eecf99019d065e5ad819713ba2a8c5a68203038e06542278b4315f7024c09e4aa3889206523b3c203032a141c3b38b431546277457d824b165614845ac8b550886070c3938b39169a02c42f88fcd087e0f5c1d183ab16ae116426385370ff61fdc3f387eb094e1bcc2724afb832a1d9c5a1844f16b52a8e3b38b4308a2065251ec03b0f7d1d9e2918203963e1f443b38b2b147a06541128aa316861464227844316b62ce45a680b10be210fc1d783ad040609248158d8503ee3a02551d1750ece2cac51e87d11fe22a8c19a808b012201dc3938b1f037606542248b39169a02c489991a30a1a2d6482d8afa9fe345d40ca844922322d3258fc767165628f410190cb16863fc403b876716561c9c88f8b5b0a0e28f40dd82252346445409f814120fe2c7a7f8d0cb1fe22d0a865c767165628f41018b390a0e1f4451e90cb0329447e0ca911f089e2d0a88fc76716561c942838a3d0376065428f8b590892050c5a6911900ee080c8d15119a09a1f4288ac0670fa206542218b4d0492032c2f88217221717447e6501b8b220efa7f8c7d1032a110c8268b4c95f71b0c89e4767947a1f447f88077044a092c5ad81cf06ae0654486890b037a113c391844916862ce45a68091011614ac0588aa3048a3ed457d81b7027e406c82d8767065e2c7c0a780210836431e1d7843aa0b72434485850d16b2106c0a8843b075e00823b3c5e702d236143b382011016181280dc13f032a113c5a18aa308922d34058808b01222ce4486890b0a0e106421d8b55075e4454010832f029e2c7a7f8c1950fa2092c5ad81cf089204f45a64fa3865e082475647d193ba065c5ad819508a23fc23c4cfaf07a5065e2298195832a065c3e88b2b0f12024c5a18fa3223e1c9c6d081fd10613e8e0ca87d11656065c3938789011e))) (q (q (ReplayFast.packedGroup 6 0x3fb4672841d240f149437481829fd700b47f586e919a1480e63185290a4e0e1c8258469194a002406882870f7e03d4672875f0f6e3fb2631c5290a4e125c2418ce51a32206e3df800908d11d866468d0307f6343a079c0f3005a00c4632876119c903ce69680f30ec2480c6468d031a5a3394248850700ee1c2421284568ec332346968579007a47e468c8fbf08f603de68184db0a4e14ac5ea8d0f0a5a10a469083c319e903ce6468d030a52149c632815f092a03cc67283810ada0a5c07b80f91a321d84825881d18c63292079c49502be3234681840110363fb465287bb23fe1d8c68c80d501e532362948527191a3464295920707e6005c2345207991a34642ab9098991b149c646853f18894816293852b00e617441f94c8d8a4e14ac8ed85c508260fd420b8d0f07e63394693805b00e600c423c8c8d071a1eec3a8821f010a03046135203a3f234621f6c5270a560fb41f580070a8e1ef2900c6f10a7147fe294852723c545de2048392a107112c0e080a721054486054917697bb15e48704bdb882e476a507c1bd0c1614e21d0c3a10bba283a5e1c0bf07ea14a42958421184e33942b787b30086011463e90d119e90e861d08bc2979f02a42f59120978714a42958bc31a1e476c6818429184e33d40fb90d118f90e8629485270a56476c68191ff17b6142c6938bcf19ca343c1fd8579074231125e7c3f71a1d283e5078bcf0a5214ac6878449089e2f0a3a4c05901061d3c3a44bcf8a5214ac5ee8bcf23ff110c6875111a2220da25f1c72308a64164305d1030c15283e0da8529034614ac6878be323fe2f7422580cf141d47fe0da8529034614ac2248453019e27fa5f1cd0f17c6108c6934be980861eca5f1cbe90a5214245f185290a5611245e94be98a52149c2958be908922f6a8fec72506c5444688887a8a3f7477c6224c2f8a52149c06880d501a630f4617863308dd47e6294852723d547de24b8481188e30f48fac627213147b60c18524a3d7037c23451e78e7e0e428f1c3872095477e1008bf2a3b7149c29591d58b8a0faa8dfc6cf02ae0c7a893c053224d46b68588684a3470d048485183a30629728c7c72f0d653fee3958ffaa21f038c846453d8336443a231c2ff04310f9602f84010a7903de02f80d502be100426d80f70eba3f1c3ef83e50a82118a8b5c5c722d51dd61118774a1f3155c10c445788ae141c87c516b861608627f5c29502ba3faa8adc6c309f943e627e84db08022f22850c4db1791416e2e385e09f8b3fac695c761103a1912692c2332261345e30085e08eeb0a440ae877503b134362e283ee9a03153c8154cf38ba20fc2671c2332055328e0988129036d32460a6850499170a1470d4c4d8afe01141d443798afe0de2621c119097930a6337916a984b00dc0ec4c218546416a3f0c017013d07863f0839283bf077c0f090a0983306ec8d14c1581ae18842314c1186b20d5c5488a9306522852606c7ad10512fc65f88260980b10648ea4a3f83ba28fa5fec8290f5a0da25fcc72106d12fc63c588190c891cfe39f87b695ff185c2f048118012005c04d4777801e026a381c703061207dc1ae8357049e185c612470b861207d40fb8c048e0707e4184453f8836477a29ec4db07c90de6022853c86130de4184842118410c2638183090e162fc45fc8811043e2ff2184c309040214fc57f853f061215a41bc83f50eee1ee41c78c0c95ff0c242b491f517f231340ec47038a7e1c0c5fc8811061215a41bc83f523d60e3c3d88fc70e1630445fe841b182a306403085bf08520f8a385c20106111c0e90083088a7f00dc017802917e2303421083788a7b10a41d44309a3ea2fe48f58cf306f21c2c1ac8715036606a41ae8357184a00a429e853f0842108c20d8c4d19c6140c2208d011a1a0f3c614842915fe2ea45c18b790f76070c3bc830903b114fe8fa837908421c0a29ed1f5184a310c645853f0a79322e8fa8c4319463094014837917f2324468b8c8b0b7e34042098c4d19c607648ad8c289a2f20445fc4ca3a3ea2fe410f8811191514f68fa8bf923d633cc022837907ea14f438184131a1a3404214805f18020ea2648d1f5188630940148bf9192207648fc8ca3050a09fc8fd8d2a992347d45fc91eb19e60de41fa87730eee3f1c3dc8c2919c6104c6868d010852017c1f14c2980520de41fa838e984340dc8ed4c019f8a0f8a5fac62721190e7e2b9839e8f871a7c09d437997f2479c1bc476f8f861dba408c35906b60d7410a91e304250de68f683790e0715a42b78ce286f347b45fc837923d633cc67181b306b60d741ab81eb03da003c2a7824f20a20fbc68683cf1a0210a41fb8b98884f193c357437997f247b43818c4d17ea308401b837906b20d6c1ae820103d607b48fc91f7000a003c2a78c010436187c5fe88110ee61cdc3b885bf084d20461ac835d04362ff440881d91812087c5f8834b013d30868f6920097eb2fe48f68703189a07fc10091f9180a30a46068c0105522fd437180d31842124c52c4c7b8a8a153c2f04c638c3e19125b5c2dd16d5204e2e290288e073134648835b06ae480c68b870305fa30940fe8cbc8e07345c4098ca30e061c443578d2b18f6318c68fc4971d11345e38187111a2e347c3568201098a0d6c1ab84d509a604bc5908b0916662cc45fa865d022243e268fc35b06ae) (ReplayFast.packedGroup 6 0x47e4380870f0a4e1ab433d8a0709b611c45f3467b8a4e348c689847b15ad137622e842b01be28348fc867b09b927be06089ee89bb14a429384dd1a46346c2388c4489bb01dc07986791a2611ec26e467b8ce647e403b80f3036a14a40d185270a56135c09783c3019e19ec68d8c2b1a2233dc26d873e8cf7149c295867b196a32cc657847b09b610a45ea4a0d81e6341467a8a0d0cf619e4658812f19f933d6380870f2361283668291f919f611ec03b81b5034614ac67c80cf1419037e07991f901be32fe1008c1c81bf03cc06f8201182d037e21580f318fa10ac22e80df197e11e407984db193619ec0978ce98402301a672c44b014e07048ac80c6997f03cc66c8ce7197e19ec0978cac99a314a429585810afe332663790d119ad32fe67391f919ba11ec26d8c9b8e021c3c26f8bd281bf117421580f30e021c3c35680df19b2339c66f8679090e2f4c26d8c8da3f233725e9c52717cd037e387842b0e021ab422e80f30ace00c45e991770f621cdc64680df0cf2326c0fd8c1e993703cc63b8cfd183e31342148d0898ef14a42958c7721a233ba646c0f318fb08046154c4589b6132c5f04bd38922121469140df81be3414691848523f2149c68d8ad789b62f9a06fc0310ace1c243808527092245dc3db880901be2f9c28686410c8e2a0430d861f0c3a09e43758343193e117e06e827481bf12442b385290a4e037c237861b0c811176215802f1a5247e468a861d01e6159467f805f08ba2f74670847f07fe14a4293852b178e2f245e0839308be0f7c56b87b088bb34a422e80f289bf04bc357445da3f2345467f8077036a068c295845d19c200f42bc8fbf1a16137c68e83c3019e311226fc47517a5117603b8389084910b663c90d119e110ae03b80f3191a10ac26f842d19c2109422e4ad79f8e0df463e83e288bb0ffc01880f30ace47d468a805f06fa14a4293852b15ae2f1c5e48bc10726117422f83df0f6231f639a877100820e9c63e4ad787fe47d468a8c730a52149c56c845915ad31ce11184578dca3332216c4df00be47d4384840118e6326c2b3803108ae10b41c787bb0ea2145c0438223194b1b94665442d880201dc216445788f2115a64dc40123ea01dc38481a30356149c66e84db08ae145c64d8a6c98e701dc21244dfa3ea01dc67d8cff19b2102423c8425085b068c0d585271792143464d8a68885715ec01e8fbf085610b426f80f30a5214ac6528c7319e132961d183d297a7342c294852b194a2f4c6784ca58a5214ac639d0d117df31e40fd8c2289bf47d426f8d13140f14b468344df80ee136c26e84711a12137c0608c1e89bf01dc0da81a3019e145c65244dd89b606d40d185270a562f5426e844b019e282226ec5270a522f84079852b1a12127c67590d1094731cc0fd8c1a885b33f467f852d19f110ae03b857b007a3efc8fa81b50a52068c29583c3019e33245f78cfb19fe33e460b8ce9197e030426f84dd0a1227f4503852f0a6210ac21684a3094a4192664c077036a068c067857b007a3efc1e191f50a56332468a8d0b188b308c6228cf0999301dc0da81a3019e15ec01e8fbf078647d42958cbf09b6341c60e8ced018210a428489fc997f01dc0d181ab0a4e32fc66486e50312289a664c5270a2e2ba265fc077036a068c0678527197e01ec28b8a08997f01dc0da81a3019e06ac293852b194a1b940c48a770896088c6644ca5834606ac29389b719371b940c44c8da3ea01dc0da81a30356149c6308c59030a317426d8c8d17ee316c06780c1136d323663081630dca314a0ecc569005e076260ac4db182931f62be905519e131c631480dd054609d2632ccc704fe31c46588c9b057e3f42612c56f1849318e8e781a30356149c87591ec988b030421480f913f92f4e24f842917a5012602485830751309e30e8fc48feb00ec2bc91c28ec3149c295842909b629da14ac5290a4e11a484c80110aa2415207cc5290a4e14ac4ff8459140103de858868881e703cc62285290a4e03dc68c8387209647e4234909923ea3294632800901a2186c2a48d2d050e03e469384950ec2108414a4761892a1ef414acce50ad6296207cc2870a4e108c51e8c630a4a33940ad856b0c8a437c3fa40f781e6311429387611a5a187407b8d27084628f429286e919ca056c0bf8cd10ad611fc6328295006a34ac07c40f78ec234b46468d0309b611ec07b4bc388922f923b0c6e31a4e03cc6228c8d1a06136c07b847d08f2319467283a1884243aa07bc0f3188a323468185270a562f5468783f908962f245e18a0881e73234681852700ee03cc3718d27080203dc67291f51a32136c23c8425179103de3718d270aee01dc6468d03036a068c293852b1a1e47d468c84db0742319401e8fbf01ee11c469083c3184e033c67a873f818210a450043a180ee068c0d5852701da057c0c284db08fa29f2079cc8d1a06017c69680f31a4e1d848fc8d1907424764672847f0e7e00c42b58feb051e1ec465f812f18fa348239fd1f91a324764672847f191a340c2b6802f0e7e3fae1ff83928e7f15b48fc8d190c3a1cfa1d0d1f91a320e8422d845f1fd604bc65f81fd184d3fae29387010e1e348435684cb17cd31f629585290742127c67a90d118fa3234681837d0e6a010c61347619a5a1d84632802d00ee068c0d58527240634647f5875f0f6e)) (q (ReplayFast.packedGroup 6 0x5a25e9c71f22c12ede40187ad2029020e2cc80830741282e8218cfc93df00dc1c74763853a09ca3b0c44915910e4606a80d3193d020e07680831419097e8fa8cdc8107080c0ff876104be020c1c880ed034606ac1008bf3180e0dac35182a70b721b9c601818518460a0c8db439187221fd42dd4761872216640008677025e32b43fa8c308107097c3b180ed072247d44f781a30356080460e8c0f1816020c8e78c171836308c0c381610ec11d8e2b48201006647d460e80d518161dd45f94391872247d465f43918b320e8401a856704be0e443dd876301aa296414881ff14161b946554a0b8402097c101859914152d8638f917495af0a0c1488c96941704bc33b80d50d46472c13c82910506302c601836b0b71206e5eb844b14151e3e11982128a8714a4293909908d215240048fbe87c3107421543db86d60bf215bc233063d097e12f83e10b7647d42408cbe84bf0f842dd80330ad20f8407689ef06f6160429485270a56125c24990ad1a5231fc1c3904b08d2426465480d1002e00442a8861b0aae0a0c1f98d0507b6097c15b81f087b71e443c787b90a860e3c1ed86e905650f86294852715ae206c1008c1d09060f846154ad795ae29d423e8cbe87db104c1f64ad7a3ea29d424a8c7c94eb08046114a65891211f46894a0d8362068c09a4a078a5214ac66443e1883a0f82254d0e9095116e615f82fc88c71e2c3b882610b72118a2c0c5810afe27ba500c12f0ced27be100867b8a5214ac60990d117f5137603382168947171c3f843a18cee03cc33d82790742128c37184dd197609ec1448ca12002333226ec6e50dc6333413f8ca11fa20afc5f744a3800247ea1d0c67b01e619dc000852723f614fc25183a109ba1b940fc8c6489bb0a243728cc6894747e42518cb505123292251c0f30dca47e4665827f193e3f4415f81f918e90e8626d83a101e614a4293852b13de0f545db84dd21a2128c1008c1e894714b425144dd89b6137424f852d19d5137668484dd19dd27be1d0867b0a4e14ac4f78bb1175211e428a8cdb173e11242ee8bba93df13544f747738ee609ec1448c9693df19dc2bb81b10e02068c3878c21025e0b3c372837516c21dce655827f19250e8633b800101e60e848ef473f88f20ff4850467b8cee000407981ff03f208045f98bfb180e0e84293853f0552306c295852921a2304c1e78c1708522cba33bc0f304022fda1eec57901bd0f6e293852b07ba0f6c5a441d98a4e14ac03483f281bf00ec7df40838a4e14ac20a904280b707048354001805e03cc2b48001240a149c29591db0b8a0fd420983f300b6076410f82231896320c642838f0f761d4406f815b010603045ff40df81e6481464080df0a4e14ac2e283f3002e001c152810683b300048ed83f5005e03cc2b481d90f760e3c33b41d98a4e000429585c507e6005c02d800723b60fd45ed802f01e61d443bc8087010a0764100815b017e07fc13c867b0e76308c0b18c0a8e770dac8d7467b820e314233bc00123b6104c07985bb8402303a024c4290091011e32d88048003011c00082230b7519d63748cd48b7703cc37482011815037e0ff8ce88003011c06f80008a83171c10c40dfa3f21b8c0798c7d005e03cc2b480df0b7615043dd877903b20a4c14286e9192d16ee079856901be476466c8cdd19a232641be80d70c420a140ec87730f161dc413085b90b7e0bfc641882d03f231ba2a0c5bb0a8233ec23f8d048b773fac1c9840519f115061ff838e81bf03cc06f820383f208045fd40f983861c9c1b49019217d037e8ec80df03fe0804603829b0e1206ac15f8b4d0dd20c7a06fc7010346171c119882d22620c2c02d800f03d60afc1ba824d017e07fc0178569195a32c41ff82028003011c0798c590e7e017c06f80f918aa159c01883ff071e1ec439b878b1f8e316c21483a900920f8c0008041189215042dc85bf189608cc41681eb05fe0adc1318c4f057e07fc628456586d6095a215c1a30356149c90343e18dce318a07ccc5b07f610a420e8c5b17ee01dc0da81a30a56030406789f481bf315c079852b0a520f82023c07701e614a40d181ab0a5610ac06f8c6118b2061407c867b008e315c1f0d0d1189207ec5fb404798d2318462a84910aca00c48bb87b11f8e100402f8077034606ac0c284c5008e0f842148c5a808f1cfc2488565006245dc3db88090f621cdc1be8bed0a52149c26d84e118ba0e1c8258c4f0c3e1cec33a86770ee216ec1ef88070fd227bc25384ab008e0ea24f7c5290a56143453a473f8a5214ac2c0857f1892434462b473b8c3e190233dcc6918c2315424880f30e021c3c2938c5f0d5a19e426fc4df17cd03e663480f30e021c3c07c8c5f0d5a19e42438bd309bf1434540445d8a1a299207cc0f918ba136c03b81b50346149c62d845d17ee033c4f744dd8a4e14ac2148ba888bb316c03b81b50346149c29583c318ae2fdc067873e81f3017c1be85290a4e4264234855101a2004482a8bf718ae316c0128429008a1ce439d8c4c81bf10ac03b81b50346149c295845d01be47e450684dd0cf6137c1e180cf01f2341c6768c1d085203044fe8509140103e6215845d01be283426e867b09be281c23d80f889bf1c0438784df217903e66888077036a068c1e18cf7019e30ac21480c101f1281e215845d141a136c26e8c9b0cf7) (ReplayFast.packedGroup 6 0x1c342c68121174d390672a847f1c812e0e5c18b86a55b10a44b252ab8e4a0da2954c44917314a9e3928608a207482c8818606a54b170438a87070e26464c06781b70836108c045815909fa12bc23290130b1e158a5c1c44917054a8e3919104a543070c94fc7270a76406488c529d959e298c94dd0cd17654a6621180cea52f1c9430252958dfe1c3421352938e4a181440b9128a52305640db5243a136490c848528f833a06b4067528d826649b4082809e9e4f19642534f199e4e100c1fc8f189e4f3c9c1fb8f1ea5170e0c1c083cca513480c13b528784ee0aca854c71f099642a45e952858022056203ac1a5035a01d47da528383260c1a883c1c100fa14648835017a02e30a28b0c64b056530366069160a5030a447284ec19c460a0c76049e9838614ea07bc71f0cb2132c07b49e181d211b24efc9e113be27a24f0c9e105ca0b7c4e549e193c2065293fd11513d549f60819094a4c30994930831ca4f7196c16f9174a49b49344b2522b8e0e1c349154169828205a2858c14b21620c72901c7150e26038490152798aaa156c2ff4b8f8a1a2e3a76ec27f1db949de76482851e6549d62c683c0a4e718a41395271816210ea8bac72122e949be05680549e93143428b8bb0974f16341dc497392e6132c4b5473f9ece3d247b9873f1ef52e762658b9d08862e9a5c8cb910892113c5c5523d8ae248f2926c44312c546860dd833323424932809c7150e261c3402a84c3070e404a936c7150e2649ae0328063036d013602683bc8b97172c10b4b2b84b62caa934c3cf07aa13441e0526780de06da932c4d11671492e7da924b0041489626692249fcf132c0888fe6a4c705ac04f5261834a0b3a92fc005001e027a914d229170143a64a6844312a142668748c649fcf14340a18fe68d0f4264343525d8c96496e38386ff08461baa92cc1d505a5495e1998ff0a4ab22c44578562a4a7077437b52518b0a16c2927c013077949360dd833306c9492e07e813284cf0bb413352498382112c29d51ed85ca47b2923c5510aae17fa37ccfb30d761be23edca9908862a5a135c26b0fb549169228a1506522a42922c333064a2862921c153042d09b6383870d04da490c169506782820cb48335243834a0c82920c58d079d0cfe0a5833f04ca0c7237cc7ed0df148fe2c285aea47b16142d6523b8b821782626c5f9189936ee31f80f100fa36ea8dbd1b71041048625f84bb02420ef291cc1d5070e18cc2b151ad8c7e46b291bc8cb119a158a85ec005001e05cc04f46ef85be42f2345c11705e6422a133c26722251a1e34586ef0d0d48d637f870d0ca20be435752258e3e18fc28a9224a46707747065231837a48c20b4c1690a6948c629a87f901021d945f6411d8982047425d522f80d6085a916d08d0a09462e7d9918b1f8948ae28281a5098548a62218b82a44f2b242218ac6a44b46b4299522388b23de289fc521227d488622189b2a43f1c7c29d521d80fa287205ec017002202f290dc2651fdd486609182d2a42f146403e8df4a42b0444255503388a640ca909c2f10d5d40ce22489c282d340cc0b45211867a0d1c13a411d823a11b23a3c26523451ce63a38738a21b06f4197910c82a3140c27e81512119483e19890eca41b1c8c29d520b8e4614ca827d04f0c890af63ca82bca41304840f952078e46182c29d520381ca06da8f6c33322112fbe2a6854b17dd477e0ab814f08d9473e09182d09fc33f8437b51cb8d5616d23b5c0f10ed5470e5a5844b13b5277e4ef82db139d46de3c986f6a363013c0f8517d85f616d25c9d01705a52e465c88443172545de029902aa2b3013c8ac4a039406110c4fc517586ca303434444b580a212d41df516f800a45428acc2c503e143b60e190eca2a301940b8809ea28b208441487930f5a0af40c78364a27b0c3c10c510f81ba09ca884d0bf203234b2876c72722de34b2874c6bb21d9437e00b809681ef03dc29d50bd8cb61a22858c29b030542b62258ae2a15342c429d50a1883240a284cc823101d41ae033809aa0cb071c0c15063801e085a825c14701d5309e2418c26a00b47d48875001a13240125ebc50917ad12a608884a88eeb00bc3ba4b5988962d625adc44d16b53fee17691449fab132c7ea4f5b86ba3d6a663c585198d31f60728c7c98cb06f46324bed8a1a2fb27f5c0311fd53fb61ac8ffa9fc7073489e4fc5815245f27d9c14522a1398628890a89c3b15bc4f74d67866a44b2696c72706c534ae05890509a4f1cb48314d218a4e3eca68cc03b082a4422687c4ed07e1340e06c810693bb071c4ee4b438cde2d0a67ac5850b0e1c6214ec629053a1952671c58b19c533ae2ba8fe299d31c34383863521710eee02883ba99a306940ce8184999317241f94cc78b8215c42b14cbf8b1a0ef265ec7150e1a14a409084c1196701340db4caf852209fc70e4ca5838e02b40db4c9f8922125c7304c8b99160a0c14b8edc9917322c7284c9b861207e40fa8cbc9903425c7c881f098fb06ac0d4917904e931d60e883830b2a40b2632c50d0a6d2f4e2658bd298c7359c13f8d82989b17d42b148318e4e20c2625c0a7089a17942194c4580e213cc1f84c3180ce086260dc7290d592bee0e38afa982707241ba4c038bca2f8a5f7cfb50265097e23b848f091a097c6734bed828605a25ebc4c72186469429a4169837a)))) (q (q (q (ReplayFast.packedGroup 6 0x19bc8e750cb8b2a45da811c34321952ee61aa9022975f2ebc92084c717712d9e2fe85f1049d2d765b382e105d22d725b3cb6705ba2e22946c2ad0dca0ac28b9c60f22e54a262cf927997761434531526d8dd21b8c15a4e719e1207e4738525d8e3e14da748c1f51d21495620484031ba939d673a81f91e2549062668baf976a132c5d75239955607745465235868e093a919cad308922b6a915c1f91bed38fe0fc8f86906f0eac5a1448d906e38fc24684731cb147ce6f1821f1d5d474e52a850d17291fce83d84248f6b1fcc3da519d87fa37b2517ca4303ba28ba894c21f1d51440e111821d1b1a07e46e64f879f0e120473250e388fe125c0fc8e56a17b38240fc8f531ebd382670481f91c85191e8718646a14301a420d809e8243184409050138e46400e3a1920a9ab7356c10081f71d353fde2c781ec9cff39fc0fb8d829f0b1c8c7d34e899d124aaa787c26521351d863b08ace9ab336a40fc8d589deb167c8814eb59d1244a2755d2a917413a2640b92a69cef01848f94e2b88ee12247c24dc3891e121c23a8e549b230c0450c4d8f957e288c1948ab29b1b088c10e8dbc9af3377c10f8eaa9a6308746984d6982aa34326adcd5b03f236aa090cd27024135760fb8dc29a8f073c1a3908e824304846a3824e9aaf15e491d4d2f9a5e07e469c4983933211244c14d5383ee38326a3c0af200535067da90c09a7730942b780372339327e7128e3108fe38aa5d5c2e905c22a92090c6110241207606a848114b11ee615a82bf05651d2e23f86428e8b1ee40fe820103ee39da26cc58f047640aa090d01302421bfc386923b084213641ea8585175616ba26cd01302423bd406684d90b0a13542d744d9a476355c2108121079e16341c180cb0846106c04580930b8202fc787823709b2192c2b1801324d113661e7858d07060fd413c925b068242f491c84af24ea010400990a10ac6136430d874b054a1d143dcc7b91aba07d46bc47b983fe07e46a7474b8e8a1d2c6d78d8f1a8e35a42b68c9f1d111d2e2b487b90e9607e46af8d3b092e19123a5cd8d1a823fdc6c84745805201643a2874b1f8e1eec70e82011e8a474c75a47b9903a1ee470e81f91aa542f61a083cf0b1a1c1c27e926921431c54389801100a24a42787c5c1248e17fc93c8cc724813bd62c780cd2141369e6d3849709023c3a6d3cefb09063bd26c5cd8b1a82350c23f8d489b17362c24b84811b4d362e6c884831b151f8600487e0a02703340658121217a08dc2fe922b0696404a915c5df0af215c42a2925f24d1358e6b181f91a953a0e30e86449aa33a0c6c381f91aa13a0e0fb82011d051f163e283e2a32f0aa409a4b79864e2de42218b76a2e71614818c5710b61404e38386ff0ca61bac2a6854b0a921c54389911f011e02240bf8173056606dc0708fb704ed39ce6ba81f71ce53a368cb84d69aaf17f485e4cbd86524ae25d5c64f13c30be435849739b3e07dc746494792e607f44a349739ce207dc6b949718bea40849384967a58245ca4a3c1f51aad220600e81d52136056221ac44317550486308870d086a177c4a392330bf616c4090864f1835048621a85df24660334049808b128e048412280910b821c3459c88810aba157c92e8fb5257e0a9409a4881910225cc83c8971099a259a440c5fb24aa22044a48969219a220a090c5fd0bf60e0c1dc8cbf0242004c0088cbd20f24974232834102b1251e21a85df0c22349c12785fb0b62278417c9294910317ec92a907912ce251c866888093c3184406684351a4e093c11d84c50122022c04980cb09ae04644f0901312ce251c44090cd115d27862fd84b50bfa024404985df019a0e0c65f8013002241e4952834124b910d63fa86110b82033438386ff0e1a17842a286530ae242844f08c1b24561bac1a5834724be093c2fe9029197e40c459c8434a4571c3430885c10bc215c432980cd0a8a42844f08c1b0a9a152c2a487f501961c5438986e9246608dc12285fd205248d4915817f02e6447c0478089056606dc7db9288a4571494818922b086b10d45cecb9b099a2e8a21ac43525822e745d65235877232fc09092bd09e232f2919c611217b349c12750a18476093c0f6834705d6423a4f0c61113c217042f085712469278626286110b8217842b886530fea033438386ff13c21bac26b834b068e0464127926d0bfa3434818d031158e2e045cd90cd14b540c621a92c1089e4a7481849e18c2217042f085710ca615242a287f5019a032c03b87150e26141c3748d27049e08dc2fe90a1217a48cc15a82b305da04a494481b7223e04fc4f08ba1158e2e0452d8ba30e3a0cd460c49e1886a27846aa5233825e049c081928c93c30acc961846b2456278285ec7150e2612d465f90bd036d39a65b18b9b24662bf26aac20103ee39a221ad173086a07e46aa83f71aa54b0e10081f71d06383410e8acaa58308040fb8e90886b363c1fb8d9a814310d405052bf9f6a04ea95eccbf0242004423646338c6627825b7c2df1061291e5238a5115720cbc5b75031970e113c5c04bc989a240c2558c50d1791291e523833506522ac2523ca1d064e291a95dc4cd14d14ae60a08c18a4f706ec93d522b8e2a3f0c278922aa56f04cc09c811909ad4ad61a0831ea20b1c8c88252b381c611a2958c65922e94abe0058019013d441622791048243) (ReplayFast.packedGroup 6 0xcc30b93288067034c019837f1a1500ce61180430ade00cc40f87bb265207dc0fe877918f232ec612858b204e34a41498ccd0aca02fc3d9437f8a4e14ac1fa83f7208633fa069c0d318450c2e30b89ec81a731040698d2908ae33fc18583ed19c10c2e9028c8900ba15b4017803306160dfc0cbc197103d115e0698d290ada310401780330a5214ac02f932903ee31e4868858b19e2115c67083ff08c1115e62081b50a52068c2958575061610b41e48d0b019e347421489ff098e27f2216c6170b61034e06980438a5214ac02180450859034e62080d306fe33fc1fd8d0a86ff0fd48ed40d398821c240d5857d19fe4814644805d08c633848fa8d1506fe115c06880d301ae160c630457d988200cc1be805f08c6338422b80d30af9160e650803d18e20a8c0838343063d115e01780330e7a1d3c22b457d8af631040da81a30a563184000803d1f7e0f1468580cf19e2030421489c288c700bc019856f08c3207c3dd875108af0214185c0c11a1500ce0198463188100ce01987df226500ce0198cff06163384294852b191201842df8d0b08c210a467890d1265d00ce019920508ad127e94e81f901e5115e22b8c8888c731cc019430b80661fd46398c40806700cc644821f18823224293853f19fe16fc0308d290a5214ac9968c7921a20c2c678446187ee1f1470e430b9a16149c29f8cff085215b43fa8ce107ee1f144f740339a52481467f92ab08c2118c620805f0b8e0a5c01980d3240a33fc1be861f0a5214ac9968c7921a220b4678830b0f22000c0228c2286170bfc18582611941118e6948461052e034c955920519fe0df430f856d00ce127c40c8ca10eba1e2c23182610afa160c17f878f18f11d763ae932d0fe231e23aec2970eba206406981b10e1e153c2a3932d18f208cc0f68c23059e20d41008d1d01e61aac1e490ba9033019c18582130fbf08cc99745838a5214ac2c0858301e633c41e283b8893f019c9558ce1093e45ac650449f88c234a4069861f092e0a5c2b6854105fe2fc2230cd290ada4aac63085c714ea03cc2b886170bc24cac90281d30c3e1c243878425070247e486c8d151a3a11d40eb8e8310321f7c9988ca10c6a035c2b184610b12127c6785331861620b4997cc79265b07dc611532b87ea171c033817d0fe210843e88c7919c2308c05f8be8a5571c2438086ea88af087422b40d381aa034c955532994ea03ca30fc61f0c3a4aae65091ff1a2949fe227927ea0334b5c80c92aa844b144411247e58fda1f92993c35d0bf61c6288bc1bd222d4c962c483b8a0e3134483853238bba27b2990c119263f071409a531d85e2304a98dc1570d9e0c7298cc2fb262f07341ba50358cc6133c81a49e18e522782969d2d30ac54c562e283f0a29b10e421d870d035a130a282c6c30a091b2e0ab914c8d8f1b1c3658562a62717c47e65311816210fa987c03d1f7d4c361a3824ca617161c3338562a61308cc86547dd8c221c623e3c7dd0f8d4c1e39786630d594bee01c92fa80d301a401c809aa60b106c034809aa607089c1284d0f8b8a343c00387bca603018c0348fcca5ff108404e52fd807a15e420987bca5f705f485044f189e211b4234866716714be6209901e8f6b134c3da527f8e4614e2859c5f1216644c288ad27f222a112c5cc52f786b6199438c4cf380e633ca977c05325dd4bd62d385a10ac54bce005801901353e467c881f2a5e301f403f8a14a43b01fc90e52ef8b2a0ef2976c66b09814bae8bc8270a5d318bc3158718a5cf199c38c862f09854b962c581f08c4b18943118718981b06fc3908c0d06d14406362832086cf06fc1938366997302a48804b478a52149c2958b47169211645a24cb7997232dc0db52e38cc2197c2b152e18b8e30c21a2c73105ee0d1296fc72f21b6197c32486aea5bb17942268608818f06fc06352db85f216d2891c2f31f610aee2d5918e818f448c063425d84ba0aea1a2c34518254b662d292d8823b1b0c35f8705099e306c326811d076240b296bc72325ad2ff638f82e517fa2f4a96cc5a920594b5e0e084530a754b4e00c83f0896f4b4c05885f11f9a34ac29581c7019e2bec25b852b0be21c0c96b44b78e2216442e28f9d204206dc25b8d20a5af1cac41787190d86408296ac64918354b4e2e985f10bba02c47e692d31a42408482652d39a560e0c1d685d925a640b42e985630e5617c4295862b0e061c62969c5f11a5617740588fcd0ba60eac00c83f11a42157c00e908c896f12dc02883be8f6b198c260451d8f6a1472968c03b0aea3efa967c5c507e54b361dc8ba72597164438c52c9a0de0612963c425258b15e47df52c3820203ec1ae90d5036e05248a452bd8a9e07c295cc1d10485459e8b382d2921740e448552b5822e04ca7c3c62708cd2dc65b88f8715360c945594f8786620c9c58d4b71957e2dc45914f5f9f0e3d7a927c555249d4aa62f2822ca54b22bc4588020a52330c49488218a5070d1417a8c1297271e9c3d187950f364a0c15d4b4382462d0c7f490cb172545ee890917b0fb21e1a5e7cbcf22314a7604180f2845b1c941168362a52b45f412b529180de0622920c5710a9e170c82985ae941f1c8c5074a578a2e142452b4a838a2e14245414fd58a123f5291ec6c52569473e307923c84d71b3c135514f8bd6453a133c66904cd44fe361913ea2ef)) (q (ReplayFast.packedGroup 6 0x141c1238c9102b6006c00680972522016c45c88c91806167c17d88cc80b706e49488385070e01ec02d898d230a48043aa87570eca1ff4886853912824ae436582f7134a242419b8bec80b701ec00a855305f60bbc30f81f100b635761008d5c99231cb4374931686770cec123886486770cec41e81bd2522216c28388498bca1c8c2248fa6906b212461488608d6b167c507434583360dd219dd29110b6141c2ae801f003600340e4883510920d4c1a288670e3e196c12388650bca112480987f7100a1ad4648884d0676052c18e82730a46499c04d90b0a0271c7c29984cb10a64c644304c91870a0e1c35a86bb1922218a1a2c2470a0e20d41a2855d003e09cc948885b070a21942f287230892148c811913f10ae21340c88862906b157400f901310ce0d141788665106a0cec13a9112a0270e0c1c38c2910c24a4442d84cb048e21942f284492025182e3058532929b103490b894ca5731c7c39189a8a42f485c933c1c90692423a90bc24706d60dcc17d80150aa6187c90b81c90036156400692b90316061c04d81a702960864121926724b54ae69488381070604bc1e889ed12cd485e17781f0929b103400d800d012e2532900c44b08a6263269ac8771852224a4a6c385070210944a64d319a6234d285ac385070e456a4afc5e5254525362a58559048e17823e7c8fb10e624140ca92f116c1103620685f3257113fe00d800d013510361c38385081a2564365892506a2149c27f850710a2070494889512656253422392b9014e0d743958d210d8621fc38c895302821f3c4af871f099a441c45647cfa5ee198c4888955098e044485a8534881b13fc283885103824a444a8932b129a111c05383d90f96103403f88ac8f971f2c3e787d30ffa480421844ffa52225449958851129a111c00d800d070a461c4ac84ff10fe026490b532b8bba4ae2994c01b070200341c2809708494c7625e895488b71cd4086845b09554c661c183870232134425e52b9a5722522983c59f18054ae61c0838325160f3c26a861ea52317f494852ab8d962562948c383070a02ec2204f5787020e1c7c08f5708fe3e22933c55d0a9631e4941865489ff053427f521f9122418683084d9029a265c90f885f07020e1421288bd12f2142c03f84511be9487e45e906109b205344cb814b126a0e041c2926712a6092c90f526787020e143d288e50492487e212921d8a9615642f0506189b205344cb814b126a069c1c0838520c2254c90e885f012625e445e850b064e3c64797521d8e4e01dc3d4921d130a112c45e832713e148761c18385088217f447287a51179418603b84d9029624d41c18385243a217c8308247117a23941049121130a45562f88438a24346148aa9120a0c313640d3921d10be1ea40e0807707060e144cd872308a610ec4c285e520c148762a585590496024c2f047a987060e1405280a70f510a8e8d186c505461baa26cc4d9210224027e9c0bb1fa542060e28103030d118e132846298c7246461489928f5326147e988e489b309e42ae854b0ab20e0c1c284d9133a195463186c50dd61c6c37f872b0e5a22f44cd85e112a60cc4840843905ca34b442f87a91309318e13c854b0aba136432a899d003e0e0c1c3893504ea07140c38ec7025e049425e89930cb2132c631921d1232096c77182931d95487616a82ef12a60c940e1820122e9136613c84ff132e157400f84d9123209cc81189350d76096c1c38c791a3a254c4c982d7064a19745c98d2c89b309e42ae801f002a429413a86c517b213640d78c9e89b3071483e411f85e219941ad82cf059a06c408f84d90e3103fe0a380ff030d48662d584cf260d46960e28bdea2ff3c2c1448f32a2d715dc2f044f58e3213d466651238dba1b5438c511785de42da883c1410a320cbc0409116a177142c28c851514f942b62e085c30e3126de22989b6a0c73c647978f1b0812377282fc7290d65271e85689c681d333fc0748fe8a02f1c3437f86b29fcf192432685629da311444ed4e8386ba02cc03881b69c43173c18e4e198cc612fa409c41b1025021602f80849b4f02c405583ee9a5302c49894d1d8232198c26984be9a2b06f428685389a17070490f4d01822e46c267fc66f243133c61d5931099c3073495a45d1a43a26fa039c0730ba2085a666d2e908d932ee1428293052e3862650cca105060a447684ca19c7609fc7104c9f8cca448a644c4c90d1131e6398931898e7405c7f74c1980be058c20080868f531ea440592dc8fdf14a48bf47d7a2f209da28dc51b20cd13ae0408c1883230f6435d81451f6613ac3f781910fae10c2630c2392055310625c83c098473e847cc81c517be4a425f8c95105d226420d7c2331a021fc20d0c1a1035e04d25dcc1a5063929d628583d909d714e48d284ea947f1c7c7f349ff88a2441a4f7c1ed03d6153c83149e181522ee241ac731263901a60a6913f0a42061c0c4841b00d1207e109806b24cd206617490148fbf1c8c96b845320bd1f166d38c9e8f2325344a580208f1f4b3c212475d8a9e151c2d7461f8aa6152c2d745838aaa15342d7457d8486093a2b2c1d32571118e33282ce88c30c241ac835b147d00b6016815d010d115e1ac835b053609ba1bfc11706b61c647d882d305da0c5463e40d38c9e2782021c5290a560f149924033806633843fa80d28067) (ReplayFast.packedGroup 6 0x29c22245358bca179c222c955252223420c8c8cd25ae1fdc0e0865b100a17942f3819100b60b7c80c419187060e141c3914d11c1011e95c835102d20e0c1c38743032225e44bf879112fa215c7ea85090d764164023897a832305a41c18385070e064429a8445133626947ea914d134111160c885352522111435d929125720d440b488cd07060e14285844f0a661ffc3a08911100d1d0632c865b11a23fd441a4445932e23a443185151f55064695c874100b623b42f284450322265c43185151f5125167a7819a91db26944758867888609523a1c4310a6a219c3a188ed0bca17ac47548eda57223340c88997134a14542219002913b0e0c1c386590cb62542433d2b906a205a44668383070e25e44bf879112fa3f5428484490d7625ec023920a8e874ae41a8816907060e1c02d874312f225fc3c8897d1faa070c28486bb12f620cc023cc290fee011c48a474380b610c429a8741a57223343a08191134a070c88241918a16110c0c847418dea17944d281c30886051453a4535a5720d440b488cd130a26344c589771faa113c28486bb12aa14cc32d87ff100e179c4708b6f00b505a64668743130205a44d4844f133a145490587fd10161d046c9416982d20e1c29a8d21134d14d63a18981070614d469589910886267428a88cd0496066c85f87f70fa63f1465d41698a6a1d0c4c08383070a05a429289a710ce34ac8c3899090cf22740b489a7028623b40de899d0e86260428a855d0a9615642a989a92572113c93f8f5d100603c43d681951a4e066c6b3923682d322743a18981119a15742a585590aa60e141c386cb128a05a495c886682d32514476889d037a14d44ce87431302145446683831a56264422181690496429a476c89d0e8626042ae854b0ab2154c040923690cf441c91b453590ce367c3a1898108a2267428a88cd038214d43fe875700fe45a44769291230a26426c9d2b90c111d0e6cc85dd257226a43a08d930e85367e2ae854b0ab2154c91b4d938bba26a42298d929b33267425289a70a12177495c89a9119a4b5c2998d9390ce112421889909aeb114c3044d3587020e1c7a384971ef134561c18385070e392472584291c8d32ee12488ec976f2edc4f44c15919a305446c87df194317744b74c15919a342c40187ad0e3e016c1b39119202a24a419a82df0d8a220c60a833f12253246429844b08a6259419d896e91af157400f8559067a490c46b908e982b233400f80150036003447c82e5241e4a925dcc3352461283e2f38a0e96c31c7c632499f8e3e31943fc8765037a14340a18b61051605924b6ce11050a38524aec6fd1f61256640c819a92ab0e0c1c389171852261a41ac383070e20d2468c383070e234461488e692a70e0c1c386590cb634d24a8c99f185224724a6c1d7117925261c18385089249c44b249258c42035a488c5e308710f2e1c0838307951ea605187a8919b244426388cc922313143be89108797185c1e54911898a4a2c4b548f7a522239246bc2ef04e52336262838107060f344b448b1844634ea456cea7043e376a43fc9390d96267a428c56f1fd51df61c1838718850c06111821d1b9109860d5871883c300dc2b783fd03c23052105c05b11c9035e06b830104c21df410548498846027a3eac02f00be45b21f2c74d1f8e0f923e5c2930522397a2b0c265059a0b2c3828bb8885b4a2c2a585530f9615843ea842d0fdb08040fb8e988fab1fb46ac47cb8faa1f2c3f681ff1b511fb61c28d990706364c945854b0aa616c419d92ad1b3d1f2e3e582ed1ae91f563e582ed251607f41c183851e023bf473990d325223c144b247cba51623e40eb88b08f23179c2f288dd252225da3a0c5e70bca264494888ec8ddb1c1437d86b0881b006c2ac8217223d0956285918a8337095400f8015003600344a4843103361e4428d887f037a103228dc4a500360e0429180930f1d103600a800d003e006c4a482550862066c3c884a512b225444a98509081913966ce87b31e8d129628f90b488630e0c1c2927083370fd402d88d706aa0e141c3895121d217ac05484e512b21b2c69090b50a72249443f850712a604fc0cd81bd0dda14d43fd87f70ff21f8c3e987410eca10cc218851b11ee4c644aa84a5022224447e780ed02ca0ffc24d46ed8a7206944a98383070e1314263931c89cb0fd4874895100b6235c28583d91f8a462c3ea87d3124a1fb43fb84e510fe447c103917a89cb40943768d1484ab016c12a801f002a006c00684e50bba1e42272c4e5109114e61c283870a091236262848c89cb214446681c100b6235c1c28387115a01fc8b491210ea608243e989251f8a4aaa205c50f1f8a0f643ea87d30f961fb43fb840b0a7214d423986ed09c92336229844b12ba21264a8833b87060e148aa405b80b6091402d88cd0676256485a851f10910cee19d887f0a1a06f4948895100b6103442488cd84922572424c54b0ab2345a206c5dd1092257219dc05b0492152c2ac8381070a178404985230849016e206894d00b6091c466833a928332ec65048cd8a961564466433b848e0cec2839291111a226c22685e51f51248638e80a7089a17942cf90fe92130b1c0f848cd8a46178243bc87712422274177926690ef157400f875510ee31e490890a48eab0d2463c461f870a0e1c49486cb12d9016e206894d0676))) (q (q (ReplayFast.packedGroup 6 0x10c44b284490bca05a4023861f12d2144435a47499a4e235a3a1c40f0e8610c428d47438436258a207c21b119a0e0c1c3840f0e8610b426b8c2912c6011c291876b11511d0e10d816912c6214c6488c14881f086c20789628df3086c45a4539919a0e1c26b85331f01103e466840f09ae10b2207c77d2652141c2ee8169081e214c983896e8a67086c4bc8f9b069d13661c2838710c61b2c4264447870a0e1c43f434f8436011c1c28387125a1b2c4be420b869e0d54105440f87060e141c384d7229a25921ecc0c10e910cfe4b584590c3d086e26c833f06760fd40238385070e086c1ec86cb0a4a447c37c801b0ab2092410b43d9888624c210dd0b5067e0f6426c833b088e0fd492684431316103c1fb93190435103e85a84d9067e0cec221898b07ea49341ec8447070a0e1c7b784592632261a1ecc515088d0cfe19f844707020e141c38f411eca0f6423c8f6d0dc63da21ecc381070a0e1c7a0847f1ec90cfe223851507ea011c0b488cd070a0e1c19f86cb0e3e14cc3fe875707b2348429c8931081e0ffc3a1876c881f0e1c0238d2102d21c7c46685330ff21f341c383850d9621ec4548081081d1db68c2884c867f136419d833e87b30cec26c433f888e0fd40238169119a15742a5871f0a661fec3f3882307b224c44c5876d0a4a103436287cf0c6e195419f89170fbf196c16f86848f9f1b141a1911f038a052c1ac83f5119a006c2ac800d042e1f3c31f88ff02060cfc0c189170136196c22280af1f86261a3e7c38712ca4c6491189868edb011c49884d9088e05a42ae801f0a960e0400683870d8a1cac3b6865511fe1bac31f8343020e2ada3b6c8cd1a4e0d040cd88b9177222340a590808ed7052c2ae801f0686408c840827287b30f641c18169113a1c7c46685330ff6208c26c80470702187c3b68863079e1664125876b0d111db646683d902d21c7c29987fd0eae231403f91848ed7066c174816889ff011c0b483230ed613fa289c7050dd513fe45483411145111e22384d987ea4872223c8bd02d2111c3908387070a011c49a86cb132e2334275889102960d0c26c850705d203e2275c1430a260cd42754447808e24d41c383850d96265c1fa819b0496217c27f840d112201f419d898507b2111c6f6440d80b61032064c3510e3a03221b3c2df1a59011e1b380470a720e1c69084a50e87006c006809f0a790d9e02390b50a0e0e1c69084a502d223341b38889112220f438f81c10a6e200c3d6845112a614d443982e7244914d6693895886cf011c25290b50a0e05a446683670a6a1c7c0de90af0ff21d9483388fb1a4e251237cc4510886216a29ac1690e3e14d40cd8329008e42d42838169119a0ba4884453586ce006c02384a5001a0e1c69080990a7204fc0b4855d003e152c6938655020e14d4423832d0ed514d669388cd1b76441c4514367808e42d42838539034a04fc252816912f2217c38f89ff08a201f4194832d1eba066c48080ed1fc5086e1c08385070e3d0c7a883d908b2261a0a2c16907060e1c3a140c98bca1be2023c169008e03244cb81451189064638f88cd10c60cec4c5924910061eb440c4145828a17744be41458e3e233428a814510c611440e0860b0a7623a4401805b0f5a0d9a0a2c3831a56092c4c5819b08860c9c8ae40c9808e064429a819b049605a402381910e3e1d0429a805b033603247ea801b028a1aec006809b0f9e086c3b647cf82d223342ae801f0a960e04006838706460d241a385250caa041c55b863f0f9e211a3b6c71f116a210422881c114ea0cec45c421ba1a6006c17f855904360e0c1c387df11ba25ec1048c290eda24523efd0d300360bfc2ac821b0fbe239c98c88d88fbf2334104860b106a1db60ee8d8d1ccd182e22881c11a1601fc7dd40c980360bfc2ac821b001a25e447288bd0412092c42f809b21a6032403f81f71b7914d63a088cd217e1fdc3f5860b1f660cec29a460b8e8205a44668383070e25e47ea897b1852182c48a47418a12142c4bc453582d223344c28fd50e8106462ee804782d20e0c1c283872572011c0c8899b134a3f5428489a11852247c29a876d00b623ac2f5914d13191db646682df22120c9c464453587060e1c7ea89a11852247c32d86bb0a120d4446683852132201444d87f7106607048a6851b10c9064602392b9119a064429a898b252210c447487df10c514d629a90390ed91e464668f4e8edb11242f2876d119a070c951476d80b623a40549125118914d622485e52311111622c921483234ae40b488cd0322111421885350bca179c4c288e11faa142402d874192aa182e16f80f88a6b4ae40c8844502d20e0c1c385350892182c3a087438cb2196c63147418d760d44466880521321fdc44889e90a4641841a4819a8c174ae40c884450a6a11240b485090b3e2334305453588620d440b488cd130a3f544aa865b2132146c44644458d760d440b48383070a0e1c42f8fd50a12218441a865b088a20143fb90130892453442d44458bca179c42d9291108906460a286bb06a205a446681c108a64b5c3fb81910cb22f5c2224191832205a2222c8050bca179c47b89848323233496b87f70322111432d88050bca179c4c3929111cd111646692d70ffa202c22985350c11064646692d710061fdc0e08383070e064429a88050cae130c084876d014a) (ReplayFast.packedGroup 6 0x24a43c88882831f016c8694169805a233421684d512dd059632e8444828b185c3a2404790a606fc4668c910e4e14ec02387fd12ca1d5c94887af11b104260168099028a016c0cd90d3193e244c16c8108828b00b4466896905aa0b8c16e88f91226429408b826524fa24a47a78882821f13541e5410d8336042669388f8813300b446684d5085901e63948426808f029c22590f5249100d63ce900e80631c1c375402d82d21c7c01a803106ce00b4218851b094a23341c08383079e16640848047028a02643fd882305d21a22023c031006a04240e18367005a0e0c1c083cf0b324c640b4871f0862146c2528047119a005408690bf0ff61fe441187650dde01e422388931236495c08b89030682099478782ed19c60b2a03cc02d094a00c41b384310a36043401a810903860e0c1c083cf0b3205a432c80791f8104260e5805b0e92066a03cc1690cb200b4252803106ce10c428d810d07060e041e785990e3e233431f81090ff601e44118905069e1a22084c8cd217e42bc0cd8d2710e501e622c81690c76196401684a500620d9c218851b021a0e0c1c083cf0b3202fc10d88cd003e00341c387fb0fee1f9c3f188230fd6129c25586890212064c08782d52182139c07681070936349c3d98d9d08522fc201ac03106ce00b4218851b017e129410d804702d223341c08383070e24d443d893d00f224c438f90af26321fec3fb8939079e1f9c3f586590b32129c7308839074e10a431d84e4806300b42528367008e05a4466801b0ab20e041c18385070e00d42918165031e24f4426807904321c7c28481c126323dbc7b08f511d7a20cc49c85bf0ff61fdc32c87e70fd612ac0c984e90d6e00c431f849711e6040c72a418f805a00d4291818f0066006c2ac911f042e052c1a186c506b20594466855d0a9607143b590811846061c08b86551fe63d5c375823f025e25720c7c02d006a148c00d8559223e085c02d81c302960d0c0b284a506ce011c0b485092632420422389050c7e2ff20b2c15b008e24d41a1921e806b00b42528035021a265c2868890821b142428b8896806b00b42528169006a0264466871f106642bc0e0883c813305a4466899716c2224201ac02d094a05a440187ad006a01e408680990416265c42f88910f5228fc48c89590287073417781648133043401a807910061eb401684a502d2116444b81430c7e02620a1c169005a12943fd8823119a2f4c16a8143120a47b40cd81cd02cb1cb419e8374828705a440187ad0a6904361b380472632111c4c9816906ce200c3d6931910c2224c0a1816501e204320b2c1c10ff21d940b2807b118101e601684a506ce011c49a893d08b24c6449c403590061eb43fb87eb0ff61f9c01684a506ce011c0b488cd006a24d443d893d0e3e089498c86f30d6e1ae449c84a7006218fc29a88f28063208c3f1821b02d223341bb8030806b05a41b380790e3e200c3d687f70fd61fec02393191326111c44982250de61adc35c80350c7e043629a8902806b264c41187e30436011c0b488cd06ee0e0c1c386810d0a127424c856701de03c401a8903071e349c3d8819b0f161dc416f82630afe246c1328ed280631a0424e84990afe00c203cc8cd0ff61f9c0b48659095604443fe880b005a12940238383070a01e44cb84d9112e2474086863f120a349c3a3819b034e064421d89a52402262c2f292a6821b00b4252899702d2200c3d687fb0fc6233424e80f1013314d4482407980f202643fd88cd0fce05a432c84ab03261fdc3f584e70516125c31d871f021e063c08487f90eca208c1b3833b021a322219dc2d5043605a400f800d0676041c1a7cd2705d2066a19dc383070a0e1c7258d151a8604cc3d9819f018210ec0b2888c851718dc0b4871f119a1f9c32c84ab0212129c41187e306ce0e0c1c2849b01da34d4214810d0d120b54099819f039a10ec5f8410d87020e0c2cc83ce81331fdc3f588cd0ff61f9c0b486590956064c27486b709ce16f4253882307020e1c42f889101323d1c229844b13360cec4c2409982d21c7c32c821b119a0ddc2b5838b0f621edc7e38771101215fc1d286450d120f8c02f899e80f31fdc3f588cd0ff61f9c0b486590956064c27486b709ce16f438f84a71046086c1bb86810afe01e404c856721e20e2a04cc381070e3d543718f5080f323340b486590ff6208c38f87e7094e1a042bf87f70fd612ac0c984e90d6e139c2de87e304360ddc24e8499006300d42b390f2805b0d9c10d804702d2233400d8377070200341c28387125a25e41a786cb0e824c644bd85330cb2103442b81c110661fec3f387e3051612ac44485250132064c086810f1ea237ec018807b00f21cf439a84ff0e9e1ec479a838f005a15ac24e440d86ce086c98c853312f60d3c3a08047125a2334207828b0ff642fc206428b8436011c496814b068605a432c834f0e821c7c4bc88cd0aba152c1c387e70fc6208c22289150e8e195447d863f1e6e1a14145849c881f0d9c10d80bf02d24c644bd86590a660d3c3a0871f070e0e14023892d0d9623341c08383111214945b08f611ea236943fd80450f66208c2b585670d010d9e10d804702d223342a5855907060e141c3840f0e86187c496834f11121b2c3a08b610a4a200c29c87ad1852245437c85e10496066c19a83668c3f1d0c20788831942)) (q (ReplayFast.packedGroup 6 0x111c129449b893a2292223c44703aa074c84d854a88c70774452444783a6126a129c25303aa074c84d85331155094e0ea81d32136094c2238923081a02641138566888f07540e9909b013200640e8800b088e025c42584630a6a371449f85598c2e440a223c1d503a6426c125854b0ab1094e223832f0132089c1298567849e15760e981d11cce07e430b8eae84a7111c1978253049615660e981d11cce15342aa855383f23abc29ccc790b5d111e12981d503a6426c2238327088a349c43e4447813214e411381d103a6399c12781dd088e21d229cc1d503a6426c125887d0a67103424dc49b1ac1094e0ea81d32136026400c800b012e094c299887d107614d444c85390a97349c222453983a637142ee807f110914d62f3872320ba1e046ba45338132089c0e9832f1b8a01ec04088550bba0942129c00b0032025c0ea81d321360264113835f081a371412985dd1d5214cc03d808110a914ce44284511075146e64f923689ff1f2473b44e98132139e113824c89cb074473d81f90c2e3cc226cc11705a512ae04c81d103ba327c45244a78132089c12744478a9a07442aa81d31cce07e40fa8eaf088e3a8a252c19d06e912760ea81d1222d126e0e881d303ee399a24cc1d711e1118e43c807b1095111e17885ae888b111422388a7066e21e2223c32b065a21a2222c8a111e20cbc438438b85da07540e890b6867704643da42ff8e4617943ad91848213145c45d409985fe04240e8824903a6091c2f9824301460cec1c581d10c2e4b0416682d50132177445581d112964bcc03f842da45637021c5c33b03a2074c17f81090be6090c0d3824704920754427883f2202212c193915d0bba215428a885c86770bfc084824906760e2c42c84430bba2152213c34b21010f8e880834c87170bfc19d810908a2112c2ee89748213156c084838a859b0b340e88e7103a23a42166c1d10b3207fc738410982120f8c21382cd085a111463c8582888b07444b34431839a423a216c109084e0b341f1836b08590b3617f833b08a60b32216c1d1128d109e1f188c703ae349c48343e38212095a166c44910b10426084801f05fe02bc2b28245024210b41a682cd1156075c47a42cd85fe02bc2b2870d03aa074421883e305aa0b8c16e82cd11dd0f8e17f824507c602bc2b285e303a2109c2cc8d508863231c0eb8906885b0bfc057860c884f4a5c40b91fc82130bfc05782450c1a0bfc05785650bc60f8c213840f085a06ec08489a322321eac3b48121120e3fc44cc410983760bfc05785650bc64a4c2cf912d0f561da42f181bb252616643bf82ff067642ac22484c51312263c084864f1306495c47e442d85fe0cec445889908924572213c2ff0676253c4ad887d12ae112428681bd1f09103e20788950a12223a207c50d0a2e26521f1c32307c61034455887d065e248a206c40d10d20ca4453440d864e0cd443c43e383aa074c18c831b034e1c1c2b243cb83a20e9e6ae8d2e871715342f043878a9a156c2f043818a9a156c68b433b817617f42b243218fca430a17fc33b049e0e0446d83210676235417f915d0a2a238a17fc00d0702236c44f833b11aa157c2a6855b0aaa1c9c22884431086237c69484b725a621b400f808105fd0e062ee8380870707441c183859b7e07e46f1438383a2074c10f8e6703f23aba1c0c33b049d0dde0e18eb486cf11446ee434fa2523772190c89f06762354193833111a60c8446743459e7e0a14766433f8d861baa19dcd27119e075c44f401f82ae007a190c1d503a60d0484d42ff91b621b4469851919790bde00681cb020245248c98089019d006e2cf801a85171c1437e8339068a0c72131c00d0a7a023c8c8423f863a0c64116c5cf09b9006e0e184490bca006a10dc233049d066e347869b0e31043622989d682131c3437f86ac818f19842cb40998e4e031a02dd0ef233d011e00686c90d9a4bd2016cddd1e5e057c719401f83aa074c367832080371c94888401585ee351a006c015001a00b426a810d008e08fc10d4015919a10b2006c05b10061eb40068279002a011c084802d003e0e041c3801b02b6359c083819b18f20bec4a686e50f89016e04c801b008e23340de920c8037026400a80470212006c116886f2522016c4468331255108b60168099002a04244668755241e066a00dc099002a011c08485e70036066c198822c8037005400d8559044e085c084802d0ce6157400f8c7905f621dc1a4833d242221ec104825b1d39026604c8047047f2524648418f83e2259a0b4c1c108a62c4200ac8cd085a00b400f80150036003426a92a4821f354c6c5404782d2043c0b48047031e08fc1c1891310a634ac124896511b202a42f581dd046240e43d18800847f066c1258852808f0264023420b85f6095a023c18f12260054105818f0aa607c4084823f1a9e077446c804700b508fe4668015085a154c0f8802d0aba007c351804700b6066c46c82f703ba09cc47c8d5f050a3532023c0bf008d043e087802c843704244668190841700540c7855303e205a4105802d119a10b426a8381070e1a8c0978d5312d1082e00a855303e205120c9c72f23c906463938bb6831f23340b4842d005a199417990a5193e0e0c1c38c290212157400f84d521a617cc4b4818f04ea0bfc19f8cb51fd9063e01682f3193e045c0c7846324fa) (q (ReplayFast.packedGroup 6 0x6404b83230132089c12788ab021221a409081bb06c21e9c3d1879520721bdc65c88bf116e33c44574019801607540e888a50032007a0e7c38b039d00660058018839f02640ee800b03aa0744452801fa16e002c45080970646026411382d506d60bcc12788ab11960424390834d10d20d8c00f87ab11861da40e788ba8717002c04c81dd00330e2c452400b8132089c04b844706d6093c084801900160f2c2ee809e87970074222840d043e0f2a223c01d03a211143a2401d8132089c04b81d503a600741b5824f049a04241a691010bba4abc29e401d8132089c04b801d0a9a07442aa800b0e8a185c12785b10b5e0d2426a81070271111604c8227012e185c91a440d83a2074c205cd551ac50f9e2d58663099e463a1ebc6110c3209860d4826080370ba400d41e188f2078208fc731023d09760e190188217042c12e43878e4e27a21c1c59118810e061778ce086cf045484543558cbe4b52166c0dd08ad0956006822701324352129c971262108a63139004844b123c71541cf8376495a0b3c7210ddd042604b832301320d240848167096e073c10488ab116e070c88c87270bd602a43d580a30ffe077445282250a76110c1c1422583aa074467f88bf0abe15342ad85550996146a0e7c167096e0754811809706920c8c04c81d1124624bc0e185eb0152028c0ee890f19fe24dc0e7929f0996327c4a141cf83aa408c25b85dd06a9059e04b834909d1042604b83490132089c126809706920c8c04c84b7021222ac5e788b68213025c1a484b70696075c04b8323013223d45e788fc812f02640848167039e025c104855c812f073c04b8229096e20fc11288b308a204242724229812e156c112801907de44fc0b38099116622dc43388c2844b17740e7c4a702ce042404c81d103a6073c112820903ba399a112c1cf02ce042404c81d503a20774736825b1a4e22820e7c49d02ce042404c854d03a215540e988a50412154c7334167839e059c1b341cf83aa074c84d8097039e1cac45392830931073e2748167839e17740b341cf812e059c04981d503a6426c084854d0aaa129c29a88a682cf0e1c0ea81d3213624ac08480970032156c25b824b07de0d54491913f1276142c8ae4109812e07540e9909b039e094c12a81090126059c1938229096e0d520b3c167039e025c084809304a608944a584b70886253a0b3c1cf012e042404981668213073c2a6855b059a042412a81d303a215642534355925e110c49542cd812e0b340e74255839e025c12a88b30126073c04b825511660b36291853d2335095604b8253039e113c22188c7096e22da129c097039e0954291919b012607540e9909b059a229c129814d11861aec3918fa10132179c1aa855f0a9a156c0e885550c1216dc40a86570f420b4c452865d0cb622fc91b8381206a278445b438183aa074c84d88a70d76025c291800b258e22ec1eb850922950b360e7809704aa024c1f342558702094e0e7809703aa074c84d80190ab6094c04982cd070e12dc125840b07de44fc12a81c31245102e1668097039e094c049807703aa074c84d80990032156c25b824b07de44fc12a892f125624ec054840b12650b3604b81cf04a6024c0ea81d32136026400c855b114e231c45984b707de22dc89f82cc84ab0264193894b129e09544ab43e783a60c0e111821d1b8d0b3612a88c284a7094c0ea81d321360b341c181d103a61562166c09903a6231c49f82090446371a129c54d0ab60fd42f0809707ea073c00c855b03a2074c25b824b07de44fc30b82cd22060b5445591ef118508c60588fcc845324fc227892a844b256c227894a839f0264273809706ce1cac112809903a2074c63c822903ba073c04c81dd0abe07542a681d12506228412d82930caa39ba114c49b06564a0c24e88ee844b13a41b381d503a6426c04c81d1093a229c48781dd039f36342ee92f282d31c8c0b441678a9a156c084c24b0bc1028e88c903b0461025e114809703aa074c84d8445081a349c4554097845221a40de81d503a6426c4538253013200640e8809707ce39b418184470496073c46385e702123a040b387870462028c112888111860c242af801d03a222ec2368e7d08b23f0c45f42258a9a156c28f85e082cf1e843b487ff0e4606f40ea81d32136229c0a081d124fe3a040b385371166147c45d88c308ee0892223c8690132074400588ab22321eac3d187a1207232e445b80b1094e34a41eb8e7b088e230c7d692af116636fc28c84051d021efc73c44478a1a40921f3c09908c607540e88cff117e0f9c24e84a687cf092c45581f503f212ac46584cb2561025e1148367012e02642318099044e127412640978016006404b883f10d207446df807d070717744594367a6060262114c25303aa074c84d809900320744005820910f2111c10f8383012e212c6df80a504520d9c49f872308a62c7a1b3c1d503a6426c2ee836712550e0e1f385dd0c2e4abc1c143e783aa074c84d88790a9a156c2f081d503a6426c2a6855507ce14cc49185358a720e0a299c099044e0d7c12743e7813207540e9909b127e179c2af80cd019614cc49191190efe1eac2248769125e249c5f6893b0d86147c1f3890d15461bac21d84fd0e2a0eac80245338a9a07442aa85391aa1111e0ea81d3213602641048879066a1114693892284a7) (ReplayFast.packedGroup 6 0xd43a785dd0282481429588130a1a14ac5398a7f144611240cccc85043e30ea0a0c035028206640ec830708520a5428485170a4e2982183c3070a220d420eccd0508f607621a8c5270a56145c53b4295852a11ec238847919ee348c1e18ce683b333ec8fc81d8852b0a54243849103b247e46898ced0786337214acd1b052a33da183c5270a56142453b41998332341c8fc8d1103b3125428e419988f634420a0c0350e9e141c38487010a4e14ac37585dd064607640a08a7314fa29fc27084e3089217941bb91d3067a292c1a8852b14e6179422487230a5229ec0d8870f0c1216dc40686590cba1e6c5408a43060e0bc43b341418e121c0428380350dd60c8c3a785dd0a52149c295850d037a2f845ea877d17ca1c8c2f28eb523a60cf45bf835102820d942178b550ffe0664250853a86cb149c2958bd506ca20543ec8c4b229e28241228b0286cb149c2958bd50bca1c8c30441d98e9e17740ec850d0efa33e20ecc74f0bba00d42958a7f14e6112467c415b806a149c5a8850d147100d60ec83910e9e141c0d581a306ca061404980350a4e14240ad81d713b1056e2848391006a149c295815b03ae2d220adc5070356068c1b2818500ee056c19180a708960e942848391006a056c29381d706922c9a0ecc74f0a0e06ac0d18365030a024c03b815b07be07641c8874f0a0e06ac0d18365030a024c03b803502b614ac2a1834903ae2c8a2a1c3230e4e150c5a2908313ad150e191828d050634b43d587a30eb21e6c8078543230a0d0c4f1454386862df21efc3230a4e14ac5ea8a09014e112c1a48b95074b1c9c4f841d986ca076462e85430e9e141c0d581a3030a024c293852b074a316426d8bd51412112c62d43a586ca141c0d581a3072606120ecc5430722141c0d581a306ca061429485270a5647fc7c38467052a31a430d855718ae07641bd8c590ed22d3c5a88b450ada0e941ef904e8a871d3c28381ab03460d940c280950a52149c35d8c5d1f0e31a428ec5430a391aee33b847b08e211e46348c5f073e31522a1c67718d211ec2488c5d18aa0f242a1451d890e317a1c8c34b02b50346294852701a211a41c8436582b605f41b2815b02fa0d2430b81b50346033c12b43658a0e1dba0e1c49119b902a634f8000806b00d40ad85270a120d2c54f81c301520d2456141c38a52149c57640a9806a131c284815b06461d3c293852b15c20b8c87684490bba2bc201ac527006a2ba2051c0a90bd6028a01ac15b06460d2455f852915ce0d2c54d872706862acc35d81c306ca2aac0d8870f0a3a0b3c12c80348a3b14a45738a9b0e4e1aec0e1836515560b5469687a70f46208c3cd900f05e62bac1428bd2872714ac409415b8a0e068c0d5818723f21d3c0c480772336056c295841b0bba10841c9877713da1db428e877f19b2337c661812f078e32b466b82890852040c5a3477f8e9e141c0d181ab030e0624210815b233647e420d85dd072601dc3bb851d08f21df43b284db025e32c40fe8c168efb149c2958bc317a91dde293852b19f2336c68384db08f22f545f28b5b1411035e10e80d68a3b47e4689812f196a07f460e43938a5a1d3c1fa8cf919b6341c2b78037090a136c28e839286cb197416b825b17260d923b5cb8f14a51d9667e84db1a251d3e28381ab0eca109c293874f0ed61dc428481d715b11dc60eb8ad48edf068c0d5818523f603b4000476d8e121c040768001074247848fd476b967e142459e47698ed231a41428c4e8ed30a5c1418ca88ecb1d3c293875b8eb6145c558475b94da142453447558aae15242f0474fa3b61d3c1fc83fd19b6476c3a7840107f21fd461d474f8e9e33642018cf88e9f33e420387f5186d1d2600287768e8f0bcc3328c9f0d66162c81581391f3e402a3a1c2d105a60bb413a46fb861207e466744a59b1a399c10f8dbe85d7197490a428b85d60a2c93082cf0df612923a0c6190fb91cf629381210e521b0c38c85d70bbe139a1f2c5bf07ca306239ac56f006e11fc8f3471582ae1b3c8df831d00e6401c36546f99bb60a146e746f3852e385a377c10902691b3659984c716611b1e0288cb28d73055c367850108d60c7235bc53303091ad60e290a303051a0613a8ec68c9f076c84b858b2539191605c801e8c770d2c0a685212101187e04790648c1b07140d281830bcf022404781088b1b114c0e090f6882b105481485471f1915fe3b783a88acf15542c5858900aa007a2b1c5a7008e14e40ac455f8e42059c16f865b2289157603292628ab731cc97791768ab31c3437f86ae85ef03ec17b45538116033a22cc58d25950c8626486590a121164862883282cb0c840b2400d801a3f9a2a5c00d25a514e600686c68a6f00349854535801a40fa299c00d2321146e00692d8823b003408e44e9801a4b7a273c00d25c5139600692c28957003497a44a7801a4afa24ec00d1a8101d60068074893700349254499801a3132247c00d19d111de0068cc688c700348c94457801a4522223c00d177d11160069078881b003486d43cb801a42e21c5c00d10490d860069056831b00340c641cf801a40b20ddc00d1f6d04260068fb4804300347dc401f801a008200ec00d0ac5006620b91d4802b005400e80970132089c9864015803a0064005801f05c20b7446580151155007e00f8d270039007e00581cf003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10744fa842901e9097e06b81b119be009c51e80328387009c01981c3147a30fa0e1c0270066149c29583fb003233f20d8cc1f07120f341d180f583ee31da06bcc1f040203cc2958d090616342460f820101e603d46778027006606d40d180cf06a2337c0d884230a4e14ac82180d7173106c6293852b07ea0fdc50540838356020c12f8c2b038606c40d191970545097e0d881a304be04d2107c037041d097e013803323f2307430e80010e6a4764607408383560e44041825f0546009c01981b10346149c09a81030552149410081f70bba177c079906918fd0a8e0008195099a0e9212fc39f054600040d583910106065431b825f074b000429483a189962d3a151c1ab0722020c01380330a4e2834081852523b217742ef90e5079a16242d740a98a9216ba041c0830d420e7c12f80a903ee44d450340a98ce61a84054856d0052000432340a98002339c69d80a90546335212fc25f0742339c634847323f2346a1d0c25f091611d46468c54873f009c01991d91419020e380870f01e61ab40cc8082872306ac0008529175e0be43664351883e33aa14ac001004e00cc45886e9198906ae0d881a3035603b409941ab980e06d40d881a303560d4465b8391052a0e321c8cc5123f232d401480010ce60e3434f90d9198232b430e874a871b080407942878ad60a1a1bbcc2b183a11fc60743658362068c09d43518362068c262813a860f14ac29380270066006466c805f07ea0f6466d42d18b120f3215bc5510ca9083e0008c0f0c8630aa0ecc5290d560f2426b400185460d4415b8001185502a60138033043a088c6478c470ae2171c2118afe80030adc66a8001052231a40548ca903b209e438481ab03ee083c63f4001852202a46548c6901ba09e40138033000246ec62342b785260a5c62982b7181602a464b81d904f21c240d581f7041e31b215bc0a9192e0a5c62980dd04f2009c0198001237630ca107c2bf210e0adc5a641d9860e076466082a3052632aa0ecc3070152324c013803303621c3c107929d03b60b447e881d8841f427c2b983070152324c31481d504f2009c01987170e1206c438081ab0e1e1b9c7e88c71041e0b42054c25905460d44054420f9842193c00e831f0d3e083c3a3430786a20c1a0ecc6e703b10d4601386e300650c1e0138033051e0a2433a42a3804e1ba40194287850e347a14ac57103ee185c8348c6a83b30764628828918a507661468291195502a60548cd504fe32a20cbc34904ad056e2c585b08283185c84440f58a5214ac99240d188ba2ef2054c2850526325a021c0c1032d00d6294852b078e4c92013c141093e05042b980a90e9e141c38981b50356009c0ed85dd0bae00d435080f5053a469c8d18d2700861094618857c80871d3c2ee8713036a068c293852b240a4b3c121855304a100d60a081b103461f0c2938043006a1c040d181410dca0dd48e9802703b61c3c0d882d101a207dc60340d185d22daa013c1410e9e1c5c3848701004e2fec32780d1028215cc3a7815b0bba41a20adc1410362068c3e14027828206c40d180270f86009c0a0857302b641a42ee874e82b707f4635402782821a843a787090e0215cc07a86550bba0aa438b90890c9e009c62440f582821d3c2a880d18bba409a013c1410ae61a8414e802701a21b9456b40d1828215cc350829d01a202a4021874f07ea03d43af87b70bba0e348348c6e815306c40d180a9026a00f405481410af6010c8fa8035036214a40d185270a5604ec1548107002e056c0ec86550aae0fcc3b2829514f6132c54042958a1a056a0ecc14103871a8424f419983b6080a0adc035007a050405481b1034604ec15481070022005c16a857b01da010c2938a7d037a056c35083a082b7149c2958bd50a522f8431b865517ce15442ab84cb215241541f98cef01af10a467e40a9828202a41e4929d03b6035c097874481af035c0a080a907861c4c1e4870f253a076c2cb874f0af6010c2938035081e06c40d1867702660a740cc85d7003a192c56b815a833305040d180a9079206c42bd80d702660a740a081a3036204cc153929d03b61c3c16983da81af050426a80a98af606c429481a31f7e135c01e86a30265010e01a8307028247d43a781b5034614ac2ee80d7015233742108413187a33ec683842919da010c00080cf14ca0f0c4f640a982821b948fa80d7199615dc01a85070e121c040d181ab0926121462e8d13025e0dd40cc81c305460c747c78c21015230f20e1c5270a12145c52b8a27064e29320ccc1410dca47d406b849318ba1d3c66585d7006a1c240d58527002e037418e8219190e142428b821d144d035e3a785d702821b9401a83070e1206ac23e847108f206640e18009002e1aec06e831d043207646618cd919be3264641812f0ee6188406b41d9884207640008043073e33f4684842919dd070e23e8479033211c43a78035060e05040e1842103b20004021829518b631642148c56852b06c40d1803d21b2041c154813a83b330fc61690d90741070e23c874f0bba00d4183852719b61124541419982821b9401a8709035614ac902881307da0c7c6418cc318aa30d4638822102c6364464c41418a52149c2958141259e0fb400b84690332070c68d847919cd070e23d81c283331d3c0a0852b102648142ee852703b22ba43be819883b3) (ReplayFast.packedGroup 6 0x22c24e484f86a21952183c58b060d126e082849a909b171c37284e70dbe1ac22aec0390ab9212e38686ff0d611f3e1ac808301de1f3a3bbc77707491ab627386ac8ccf1cac3338082908f0fdc6f84845a1ba1abc33281f28a6b022429a43118b9e0c4204fc365013d210e2ef85d70cd1210600083c08ccf11641df866708190c461888214907f0d84846483d87d23f3241dc34b227520e636b87a8886f12e421b805882471cc4091483580020efa419c49f03d520be0d183068dc31b6437048258be6089c04c835d103f174c395881d8bb21b5c40cc6690105205e090834c901b1344990480789a204d2402c227013205c4047876c90071ca414a48018be6089c04c835d0e5e139c04147f985da444a3f2c1a303e11f8e04181a30cd207c23eec2c70105124e24984728faf11cc24b8ab68f9f1b2400e47cd8fde19ac00e43b18762165a3e4c44b17151f0e2f9822701320d742ec87228f6b0d7422c90468d3b153c34e47b3889227f23d8c0e321191b8637080828f5f1ebc24984951df51ebe77b84971e291eb62488e2c8f5311641de47a1869a1b7c32791008cd319b4334801c8f3b12cc86847918432155c13b4787a07a1e1a3c5c5cd01051e1e2288a028d3b155c33846918d221a74041478183862dca3bfc30f06991df6187877980de15023bbc30f00b11dce36b86df01051dbe34b86a901051db61ae810909e912e602884b88ed311642064767838a060a3b2c4e70d5d1d7e040807f135d1d3e093812d00b11d2e2cb81ce847f019c11f82128e8f164c484474183b60c240e182c9083e0072393cf190e4e3c6a353c1f10a6606ec02c417b834e067c0c3417382f605cc02c410d821a2d4a30ac5710d4e185483447398ae618a45ba4737838a3f0a39acef1052e388a393cf190e4d19d633a8f328e4f3cbc1fe8f248e47139c07a47198db60d4238bc03b0842026a389d24708ed1c3e1b2809a8e13068c0f947018a660162366c0dd003d1b1e06680cb00b103ae0d381ad01d51aee16f81948d431b5c101467b967216ea33bc53909f902160178084805300a40ca42e18cb60b8233ac2971c65197614b8f3c8c9f070c13945638022004c00785a10ac5191e30992508c8713e413046259ee63b5c75b8f2d124a3d9a310c6c302b1011e1ac80470105182630b85b48beb2cdc2248b2e8b772b442658acc8b6f053c00f458d952a2c8459a8af50f4a2c5225cc4b92035160603883f08afb083c92f42e183ba0b847f0456b864e4a822b4c463019d06060e381350c1a06049474543833e454a295c35b022e0162294c2f30cca1354394905f0d6216942d4800d01ea17dc3a34527a37e18ca28ec0fd020a095227ac1cb015e0162272c15720f5138e176927c8517099419c828a89430954121449f809e012c02c446f834e41047ce85f5087d010e01584050085046e8c6811b08dd1206143847982d6016223accd3050a3252239c47308ea39642488e3c88eb11e423d8e4488e7390473144718d8a0cf4375445d817641420a9c06f00b1048e332921281d319bc0918b4301d2007c231815300b1000600086c688b3000422c444780021d020cdc001033510be00092ea88570004741441f800242b21f9c00109e90fb60008ccc87c300048d243df8002448a1ecc0011fb90ea60008ca2874b000440f439f80021f5a1c9c001264d0dfe000837e87230004959438d80024b9a1bbc00109c90d96000926a86c30004974435180021892185c00125990c1e0008f9085470004920429580024bda143c0011a05097e0008c80841f00046524203800233d20ecc0011fd9070e0009178836f00045ef41b58002111a071c00101c506ae000882e8347000484b41998002414a07ac00106c103ce0008fe481df000480640ed80023f6a06cc00101b1020e000871880b300040db404185d2133407c4037887a284201ac0010d8e0ef2019c00103a21b4436d85d7212e0072014c4cb16650066053858c8003006401a80f3005200cc00081f503622fea01ac1ff000100ce339802900020b5484f91f9183a00cc34f90d91856303c1bb861d041d00ce00082d50e021c3c24f86ae805307f400040278c3a1cd200cc00105aa0d92000c083035603d400c8001071a04bc2b78035004e011402080c1080a1eca013c29518ae125c2408cf723ea33b2000c0370356020c00c812f185a30bc8fb856f0002296200cc0830356006450081d9025e315200cc037010603b407a8199186a14ac29380270066006466c805f06fa00a40da81a30856336c06780c10b7603cc01a8cd7008a10a44fe830700b203bc39c41afa2122a4a07ac037035e03b407a8c0f0333009c1f0803281eb06bc01b8bf30002009c01980f503321eec3bc8c2504461ba460541af810606ac0978bf68333009c019885117b6305a07ac497090230ac8fa8c1c806f020c01b81ab004e00cc51e8cdb0ade04bc020cc5b0002207468391f523fe34441438c9c806f0e4c01b8c1701ea0e3201bc027006628f407a80f30b0215a42dd83f7006e0e3c3d882010332080c39b8fc70cf610a41d48e77008206bc5ff41b18b16050207ac1ab0106009c019842301af15c435586170eba1782041c027006606d40d1808301ae06c466f80f5147a033a07ac0d70362337c6848c1f004e00cc12f8c3f01ea2f6c67e40f58182070c01380330a56)) (q (ReplayFast.packedGroup 6 0x11c0e5872b05aa17742e985d90dd21b5c2df81a101061dac3e68d2b0b760bda3b5c6d7002a226c33345bf8a060f541e981a120de346469485be808f0be41a68359008e1daa3d2c64d07951dae30885d30dca21b23b4c72b0ed234aa393c3550e561da41e94181802a092c1a581810d2b207417e41818302135425b824b0016177426282d505ef489c8768ab8830300540c0817d02da0bdc0929037041d03be2a785570ce203ba316c191157116ce0b886c68303072c09a81810bce33422c6c459106915f69138966808f1cbc3098695008d14be1e98881026913ae7a590751bd1115639185b28017177400543f99e463abc79884551e510ece6be8d811afe11546b04263843e35820f4c223043a372a066c2f720c9002e06687f50015013e04b8263030d002e06691410a7a03342bc804f06b6186430886170492002c12580970376174c43786691132076422383df22ca1b4436191d503d203fc5ee87b907660cc4195833714890ece45988b1064f0cbc51941e98a6222a20ddc1c713ba47640c140cd809e0d6c30c86110c2e0924005824b012e174c2ec886f0cd2076422383df22ca1b0c275853f019a1e943938a470112023c0dd86c704c607a44b383f91ab50336027835b0ba6002c04b85d90cd2111c36184eb0a7e032c066861107be09240ec91650c3221bc30b824b079e432c1d98d510a5e259c6ad83f90ed60c9c19a8a488a5f022404788a687f3100c1fc821d1d6113ae0058617049218442e9804f012e176433481d922ca0d6c1ef84470d86092c29e84eb01fe432c69591d50f4a418c8cc8a4689d7002c30b82490c22174c02780970bb219a40ec9165079e432c07fd1031aa1013e07f91410c2e013c2758744809f002c124862d226603fc30c824b03b607ac0f683090022013c2be925f034615740a6911f0da2435c15981d70b1913ae00582490c5a44cc2ec85d301fe1864308824b012e14bc1ac911f03b21b14921907f237e1f843e684e70386478c2ae8763021e2ed47348b8514be13ac5d8462d8396174c124800b206e14f40678833219e41fc297c0ff0c2e002c1258d5112ce291c25b8b79245103fe38180ff0a5e03fc30b82490c3f0f3c86587448abf22443a740ff8bb2002c125809701fe157c17e861f0da2215409782b30f7a002486b461f8016092c04b80ff0abe0bf42ec85d303961864308861701061f3445b812f0fea18b43de853d019e1544004861f1b4e48b42928502916f002c125809710ab1fd442a455f839613543fa8bdd251e04d207fc1cb0c32184430b82490016092c43b83cf21ca0bf4865862d0b2211641ef86d10d860acc86b80ff0abd22d618a80e504ed22ce58e8b17230e2c62458c327066a28c2457c5d90ba6186430b84e70eca1b4422348ab863e053c327831a91533ab410f8de081ff03fc3f0455f93ba157a316c5d90c32184404b81cf081a020c31691608d9f1b3c91648a786b606ec00f805901ca0b4a180c3011af1229600b8d0c91470fdc6f948a18566442c13b489f9aee08047894899875a34aa44bc3b51a5516fe2df844690ef13541ea48418a7a40dc09e88408ff3101c1fc84031bc91f7e6f3821f1d651d6e0ee8cb88017002c132c72f0c2e1b942e985d90c2200543b2870310d9002e2ee800a804709943fc400b8496002c37486d70ba61cac30b80230a5e0bf41a587f50a07072c81b853d019e097c6d385030abf356c298d0bb0eb514be25487f5251d12a65ee90c08047185c39582490dd21b5c37281cb0646225c417913311320f3c1ea84d10746131443b82d505fa4394094827906820d2c090870306ca1b1c3f0809f113a020c0ac80231a52195c27b89671ab6043c298852f113e28bc5348a8114f6290c52a91450abe12a420187df0b3a309c704489f8a2e14645e68b7b16d22e345809175041207741008d4a913b0f3c0e588951137001444980009133185c3958249112e1b5c0e5882f0dd221dc16a82fd0696048492f92af0e06199c69589671ab648a480a87a320722264221851914b9226643d8afd19722e6243bc6170e56092436b8876912f185c39582490dd21b5c2e981cb206e14f4067813d04be02b46d38503112a21dc17e834b12ce356c44b850d0a16296a44bcb9f08862ea244ac3cf08b249a2275c72109d5224e8a8853c9123157429e400b8016207243dc87b15f9223e1c692ed00392236752821f1bb119ae3358596876319ac1d8488ba4aa3c1c2028dd6903b0d6c30c86110ba62072051c1dd014522261ac8058910700e41434807910206d440383c09103014408c83c090ab4a3c17e81cb026a2154067487f839620ca42ac0fd007a118a253c855094d1f1e2b78be888ab10a422a87c71ced21f6048801e80c3024403045bf819a1b1c000838280c3022c08440498b7e01842148c01009121ee0ee8b628b9f173c041487983a6049406c803d00b20154037801e89f3069426184f908d921de3a28c9b034607b243ad27d013d21ce2c3867090e30d440e182b290df174c2ec81cf103121b639786d70bb21dbc356482f83b60c24384916f105d1e965cf8afd17021e945bb486590622e32431c19117010b3e33482ce90c319a4889485f807a4b1242ec06f22790c1e85192b5060d216e037821890b315c42f046a18d42422242bc203204d215601c813890a71c7434448518122) (ReplayFast.packedGroup 6 0xfb2125c4eb20ea211a124cad115720b7c55341bb8bb21cac20681cf0fdd04163e6808281d334040e5849f09ea40aa066c5bb0cc21c143e640b189ce1ab403cc6d10105011e1738461158900d624f902a801706ec074800b0496011c0588079158a041454982e7006a286c55c81bd0e3e092c00584d1082a2b0455f925d0cb246b201ac35b0492002c1258a87006a0c8c00a84b7019a2af40a6814b15862abc43383f88377002c124824b006a011c0588079158a1c7c0828a9305ce2a1c1918aa503ba06ec3c187fb19722af425b8a1b065a31945578715158506ee32d879510460ae4140868481d3185c07440cd822e083c36380cc820b185c005804704962ae4074800b008e092c3958079158a1c7c0588249150e00d4191801509a217745608abf0bb2174c2548503154a04140ee86370dee1e643ff87e9064242bc5618e87143503a60058047049602c40748ab8820b2b1432c8503154a1a140ee91b681d309242d340798016011c125807915262ae426a80e880f3005430b80788163092c005804701622b142668abe81631314125800b008e02c45498ab901d30924005824b150e00d400a85ab03761a2c50d8aa5065a077455783090b4102c617c8abf098e2b041f38ab8808f185c023404d86a2469a023c3250396002c00a82490e5603a4023810508c201340588d2b0be2432c2ec85d3076614ac334837e8767092469590cb04960bf43a24105864a011c1d984d70ac60484074872b006a002c00a824b020a0d6c176886f2436225c52782e9009904162ee8325008e0ecc26b856301d2092c0058503020a013407c81a91a56141c29884af1fbd0ece3818105022e0bb48454105824217642ee8563008e03a419280350016005412582490a060ecc0268d2b076e225c0e78666808f03a41928035064600540828461008e03e42ee83d68b4f0f4c865836287af141c39585310d861bac2ec85d3031a19541eb86271fbd011e192810508c203a40e580350646002c1258249096e011c1ad8117064603e428389dd01961b1c0db814d16e22ad42848a9e820b03a419280350016005412582490bba17642e985630952041426883b28953045c17686691f6212a486583ce87670c8c281901501f21e9c28385310f2a1ae41d985171b1d041638183d507a61fd4082456381d20c940e580350646002c1258249096e040c7e78503008d03a6192800b0a720c942b184c50396002c00a824b04920f541e990cb0e8a169c17e8117026a00f408381af002203a22d3c01504960bb442a4563898a002c0dd853995961334568446185c60ba40ca41bb83760f52192c617001600d429c801500f20c9454a8333143901e617c8078864b14e400a824909aa028c1e982f921960d8c2b184d5006a002c00a824906660c945098a1908c2168636287268ac7002c00a84d5006a2a6c60884c70e4e047454e4539806a0c8c00a85390b42158c2d382f30145169e25b800b009a0b8c16e8a8e8b43002c00a8035064614e425b8249098a1a2c2b185a105c62a522d0ca89154e2b2480a81dd0ed5158e0dd88768a730be4081860d24f906ee01a8323037514163618082809b01340c844158a320fe62ee8aba876728945099253142d011e80a80f90f46141c81c89dd008e024c28a8a8b15a61d6c55443638fda35620ddc7f50a7a06ea023ca8d15be48e465c40358c2e011c01a80648147326c457406580ca07fc0fe8d8680cb3bbc1008d6c806b185c032803505aa092c124800b06c6076c8658d2b01450d8e0238d5080cb185c03242f79a7e07dc70341af835e16fc2638aee835f0bdc575410583964a3c29e80cf026a0004055810501fa007a032c03505aa011c12486010d2a13141b18d2b079e354437d81cb025e13440328fcf057e1fd4695804704960924005853d019e060c24f80ab205615142a785510caa17743de83ef001242344a08505035d019637d8d51017e21fc0f581ed0a7a019400285450a9e10543de821707ea0ecc10083f886c70924023867a81d30d6c07440a395a22ae45448ac90e4232e481d8362809b17749134035808e092c124800b05e600d435584d50fc100d61798047001600541258249103a184c2d585cd014606642d085ab039614e41dc83bd009a00d48cf80cf02d6158a29cc5cd209a4c0469485ab016216842d382f90396066429c8afb01220a1c377481d808e092c124800b0d2a1f866a890cb014734ac55c8a89154e028c56445cd861207dc60445398a7217342a583f1204218bc007928f1c320efa3b5d03b19711a561e9867ba1963542330c4c50cf515f600a88ae8a072eac56282dd1559011e30b857d008d13a67fc8f10834319a42cb40478bba011c12481cb0e8a326c0f58833000a224a0c0c1330bce4a3a03cc4e90cc201e2023c617008e060426881a1002a092c28186948afb005440e4181802a068412586950342060426b80468a070bb4090872b0492002c2ee86d70a0615f43b4c1db03da068e18481a28a07072c69587030ed5060630b804705da0a9c09781cb03021cac0058015049217742e986e90dae140c41787f50e06227422387690c56356c0878ad50a32288a0d0c0470302092c17c8697069a18440ec404783020054125804703421a520d7ca9f142a14340d745bf899a0bde2658ae68343185c17682a50242092c00580150302))) (q (q (ReplayFast.packedGroup 6 0x27da01ac1a300690b460708272850f1a64761413b807a0a1a03cc17d012e179a03ac13b0e060b4403a901720e61d142be825706ce1ca43ea4075827601d438185710c2e01e42d886ed10cd0b4609d870320da0734808873105a241cc12f874485a31c0c03a813b18f2185c8b988b6827704ec12684930476005438182d1022e0794845825709d3186443742d185a213a403a853920da1c0c03a82d102760934249823909d2146c11d82330b4a16a400580e90a8a153c2a885930bc21dcc019907f00ca16dc33e8a4e8b53169403a82d10276093424984e91f5e08cc88e8b5d0b6e223445e86e5115a19e44f945a5a0da04e4381807505a204ec1268493047213a428d80150072169400580e90eda022c63d45a58276124c7d782d109d2093411d801500ea095c04e86190baa176c1eb8bae8a371cdc5d7413b8e0641b40e690110276124c41991b10476164c253c773211d124e3a282d180ea18220d8d0eb07a901d616881b10e0641b403a80e9082b16541e9407580ea0934168823b03621c0c12b86190829118646a8d3285a306c43a2404788c2011c54941b185a2162c836870301d201d444c81b105a301d4168836704610b4603a8139049a005438182d10b56095c84581cb015e044c249803d251e007c0da808b119243ac425449380ea005416885ab04ae093405785a90b4a22e484581190396210428d84a685a301d409c824d0e060b442ba861704ae48fc84581cb015e4a3c0da88c885a30b440a042318c2e095a03ac68d0272073409d8231007a124c2d485ab002a31e497c884d0fea01d2118c4930b52073409d811520224b942d580150e6231e40d687030dca213442586b1048621b432f82510b8a08c402883cc8423084412148d584023762249c4930d1b40443464493839a1c0c30b849287430e840ca44938926423a469c43f0172450a468c2030039210642083cc918305f404e48b9a0b648ec121473f8bfa085233fd1150e7d13a627481ff1171105600a83d30b2a21bc7d742158176090a109c233119e09341458215082a084a33ec67d0cfe2302467c23313dd233604184590ce1232e0078159093d0ce619c8245237123261268257015e090a463d11d04a1231616890888b6f223410085b69187038413b48c183fa36ba45fd2dd205e312a45ecf09040235ca45dc2931dd922e60fe8da8833b067484782568f13499c12b470b8eba21622e5c2370b951a661428f0a893310bc0ee825b1cd508c624c82308d1b1e243a244bd8016274225dcfe91f5e12ec25e8593236101e638585730d321a349288078916f15c42d888b58b0e1dca459c0e5063d22c63998c129117038413a43b38766222c77945b79ada088c699424f893210e2106c31b063a08342db424d849e0932457c96d05060a5c75040c78cca031a451d07b0879031e22280c6913b2e242cf8b86913703e45c248939d920a0c719487f9c1a224c44d47f985264a02254c4510886279a125c24b095221fc3fc489ba17a383244cc5ab04ad225e7be81f91d1d224e8718e3e90db15c42d28722804f009c79545c99c1607e472740f59eea3ae47b489251db1031e06380f48a9717242a583ad10d9093e005824e91231014451488f9102090a444ccf3087922065b3927490ff10248ce4685834a1a12350c43d21a1124e36f86a082f305e40b88058881b110c57140e181c210321d8c3b1039d11ce2f7859686430c8423984950925031e0f280c690db17241f5464383222c82140c6430501219e394820290ab49cc314884781ca03844448270906b06542cf8b36905f17241f8481d8e521aba282c72d0a091e2e92383508b9317243c54819a04e1cb43688202900b03e459147f99bce10047a047efa07a27e42258bc48fdb2cec2248b408fcb470c229844913a90ffe7a683ff1ed51f862218b4a8faf2d142248b528fab0a543f2435586aa111405847cd81ea1dcc04b47c99682114c4e9475ba256223a039c75b00e51d9639487648ec71d8c42c47c386b620620aecf2f1bea057472643ff87fe37da3d1cdff02ba396a290c52103151dae15188588ec7153c2a385b08eb744747ec44979eb2397424b8f8a8c6b1c343838635093102a62a880a881631ca4058474394f2112c4dc4727893210fa389cba30b3e2e8237dca6f0b3e29c235cc5770db6107c2f046ad82421dca34ac695052209fc70f46959d9e0a0c71c468b8526475a342c19d030514a61ad85288067177c01943e5822e1d0a110c22107c90bfe22482fe86ef07141bb467ba48a0cc4458460d8ba61f0a301c0891009173630787128aa7025c306451b8156154a08ec51b023916fe314876289c7045c27144718e5a11c22d3c44d21f90e0e31888b480a301441c144ed89da10442a383f1002e152423645a18bb2174c00a801c8347076c0d1437d86fa1f522b1c71d0c0513c638e90fa81cf039c2784503838a4b22151c5c1054513d63e489e480933afc7b18e971ef601247b844eb85220a4c71844b79782112c4fb42cf812e115c3b342cb859e074416544a984963da46fa83ff1e95092e3fc824a892711f42498f54882b153c007902a8767222c1d984071ba51036072805887f3025c23143e78e5e1aba1ebc11916721c4444743b391163bda1bfccaf1c6a0a0c76543259e7608046c14021804212fa190cab70fae4324239428181c6) (ReplayFast.packedGroup 6 0x4dc12b81cd05de09443858c7b05be15e42f0905b0b8a1d7c29742df8e160f448cf8faf04d70e841b142358eaa2504275825706ae0734177825101ca08d416840278e16009c63d8755098a134416f81950dda095c1ab872d039a10c412882d505de19c420f85e10af206f413584670f6208f4282426b84d608046c541bd94722d4c0de871f0a750b7e63d8755128213ac483812904ae1cb4177867105bd06768468320826f067409b81cd04ad0c0e77a8aa085bf0d5c12883710bfa02ec18a42c18b8e459491782d124850396139827101ca41fa13ac303069d05fe33d8b13064e2a4a0bac07b152d05ae03f89ac80c716042ea9314804f31ec3aa802704ea05fc01c81750062144c982906b227e447c8429071058205ac0ba80390136018c29582df0dda05961a283a102ca143a1a2c62f0a150b7e22f80390136018c0ba817f0afa0d140928ab508ea1202160c81106ae499c387884d04a109d6013874918f61fd438582752046095c970926705de09440f8873f24d109d60e287f50e061d24408875504e609d408b911f0d8a052c1f09133030e02ec36e8894848307144a084eb04e609d416082c3223e052c1f09133030e09041ef4165874212340b28191032a0b7c2b58b04891b1b2c40240c98c16275a013c02717ba1c2c12b90e524cd009e46f868507c21d9c0a48541038a457c3aa82750a42062c23685810a0e095c128894124ce065437682ef0ebe032401385790f7a178445c80052579009e24683030fbe009c799448d95362a8454c848d11b107a60f488a88a1f2a4454e8a9715362a7c2878a8e8c172cf43058af8842b475498a85fd0e6a08522bec1c5002a3b1c275845f01ba443c080814b0a5602d43c3857c8813102444f4735801e07c2275c90f09d61cd23d7c6fd0f5d15f645d828f22fd10262be840908c122ee45d917e922311143a084a0921f0a34144828f1c752436283824a8f970384137465d8f961972484c009007a4a1a0d9c19f036522ae2e183591fae22ac1ad82c3083d197632e8e348fa31f4459b49019202125423d8e4a920f1e1c33a49059f5e259a016c1610059240e4808f75090639320b2cb13164e2c1c0b28b24920339447bc847d1efd23fe72d8f8909063e023f7c7ef05f923f605a843e91f70d64137483d803e02d441e48f98b22465247bcbb30b3e2ed247ac2f91f1d14de29b8b388c6309bc318831e82c305840b18db291e71b4436d88568b9b17341ef48f186b21b7429281c3263523be32c92249127224c148827f1c3503264e589d5139a276c4e980c913b123b61d683ce91b7236c2278f9487630ec408248eb83c60bf2350c6a1079d046e2a891e3023514ee2b1853a91d311ac3ea82b2871b076c184855124120e32473c12f056523965e684cb178d10d6755844f0869238e0e284570ddd238636d878b0ca91fbe33484d88f0f1e1c3f748df834e067c0c1489985820b0c18ac31504c20162064c65b0191191644c8082816b02d432248dd809610fa46dcf97174123660e0895e91af19d422f817691ab10fc05a931480631bfc01848c581c20e7a289c6fd0a2522de22489b289b3136417e466b9ad247521dac3b50cd52296233908d114a0542149c2931aa112fe3d784be90cf2d3c57c8b5310ce2c323e8c45313a105de3e8927682df05dc0b78058915b25042fa86429133068c2ff488d8b0e0f7a437ce8503ee3622433c71d05c121368ac84a0909723141ea41ef9f5e07bc3e144919e8a0fec6f5420384064222245c4910915211e3188bd8862b016418a888a908312bc27a43b18e0e0ec2287c50f02c90a4e13f82930ff335ac1008ee68fab0d84849475b84023602285cb510a162cf2317c5150a122cfa248c491090a121c79044919e7a124478e45278dfa149a260c1db1f5e0c2426086fd0eb50c668df86330631122e79c8f3f09163c7a18cc31b063218bc8ef44c385da130c15946078b3e181a3e7c53d1065158e2cf85628a4f1c14386810489870a6c29383208503432c0f688331fee164c0d281a70502130a343cb7304e6044c09a43458f9e0d12302c6870c0908861389247085d07e6110869503f21fe2110c69505221f52017c27f1ba23a7c76a8ee11dbe00bc11041f9850607e473647f983f2381a3eac27f03f2380a3e8c2931db91f3e149827f1dc91f263e4829304fe3b8a3e4cf3d050a3b2a3d7c7050e1a1c4408245818b8a16023d6c84704e51db688e8faf0e7d1d7e39f8faf1fa5149e29391c68e6f116400e46ed8dda1f2233ac7f90ce91bb62278ed08da7115c84a46cf82ea1c3a23fc1ed03461b1423f46218a8a153c2a8845f10c111fe0ed830903da07ac41981a3001e0044310426b9ebe3d4c72b847f1c8506ce0d381b30b1909a68df826b1fb2055c98d82690d9d1b2e0ca8b2305be2c32358c1190719054e1ac883f0d9501ae03581528d33002486f408d812a0234084468d86ca1f422e8c5d120ed19f625988cc8ba31d7c2e843f389620fca33cc6d30335197e4d5844b144118263d78e250f5a38c22e7d1c10b9e30c22edc06d07e1175603680588b6f1c6436884590b4116a638f8ce48b2f165c3e745a595a6112c4e0457d9df208046b7432994d22e341948b7a8a371ef400483ec89eb0d8423344a9895213d21d0c195099a0e82249c01111950d9e1b3808100fe26d21b3ca6900f6)) (q (ReplayFast.packedGroup 6 0x15dc381869b0d1e1b94368841f012e31e4317824c8a5f14bc44f464589f60fc2316c6df0dae1dcc11d864485c70b8c16c8aa48243002c6938121119117363d89247107d0ade2a282b687c74ad485187ad07c5054636181508493092431642218396088417a863081c301bc07083130f2108863e786e30f9e1ed41b5824505de1c0c09481cb04420e9438a85250daa175c6c2929884431f3c3da837306d6091417d82ef0e0604bc0e5800b0a7a04f4419907f044225042838097089209d42fa80ff09a202a443985cc889311240ca8a1515422a142cf8a0e8f9f1ed412282fb0e061f3c0058577209a23823e7c7b5048a0bbc38181cb0f9e1ed412281cb0fb6033c05591308fb71ed41b9836b05f60bbc381812f0396002c067813d015600c43ed87df128217d436687dd09a24744054887304221e3a3efc03108e210ba3eec7d701fe356c28b8a148fb709d4016867514291ed60e586308f6708ec3ee478b80de0c4c87c888a88932a642248aa08ef318a407242d181c20b423afc78b23011d6e92c88a68e271d6c79845198e26193c44e90ab0a32298c2278a5a866f10d44b3427184e2259a199c195106a2c245998af500520cda172c2e5143a0ccc55c4743a122291a19bc71f05c10b96198833714a10b5e16b82e516d91aee35d8b0e8e83428c1ab81cb048a20cc3a2418f98f6497c21a818e85a30b4492383e48e6f1b5c27e4735952e2bdc58581dd09491b760b18a148d9f2abc1968a1a877f155c466401380260efa248d12704861cfc5d3432b8eaa124214cc32b02fd09c68c183370ec107d60fa8e74830f0dac126417187c205c40c381a9028e222c176827682e30a640b8852b04e103ae02983b9174e153c10c80ea8d9b1fb422787e0813f1c0c04f46cb9916190a327c191113918c606780af049918ae31886868b4715e482d440da466113c206415d85a248bc0ae41f583ea3a6a2a5c1491f3a1a7441742c3a0120b0c98d41a18bb2174c0d084e889eb2294335449198f619c435c43e591f6193a194ca99152e2a1454f918b152104de04e80390d9d032606481370b56095c17d80c88583107c39b413790ee032208dc0f9139d032608d80c9026e124412b4137823615dc06486e50e06095c12882f505de195438c85fd046e0f3c7d78d51062a102c10e852082370324425825706d603c2064c6110c2e186438180c90b6e0f3a064c61101921b5c31585d90ba61cac00a87c307b5032600a80c90c22174c2ec87af0e561c0c30b8447079e31d41d840c98c2217742ec85d30e560b5400a87030c2e0f541e784c5026204bc06482ef0cd21f0c27481d90d7e1b0c63a811b07ca152c408915f06510326315861707aa04bc09884c5079e1c0c2ee872b05fa3ebc12381370b42070c1b089410d4e065408780c8826f0f3c7d783d5098a177439585510b46164409b82c10422039427a89410d960c8406481948d970a4c3ed89668c57185c31583d48d43184431dc703020918ae30b86110e0617742e9872b079e134409782f505da09347d7863b0682043436b82990ee600fc35088cd0c5603aa31dc3cf05da3ebc17a812f025204c4268863b046a018c365874910220acc86b88948d97210426282d50652062c4388136865314c429286eb0642092c3628b8d0652442231dc2ed0d8618ec46686eb0f6a23c4121877907511a9e43f8a9a8d431df47d283a88d330d84466466d8cda0e4a248c35710310ffe24883fe8cfb107c32245a38b4623b2317c00d09ce0e4a305c3c3087514162828dde8bf3110c22889fc8aff080471c402f805e3cb2248c8910921158e45e81fd03fe368a297c1fd03fe36aa075c24301d61282036c06d0e4d14166e88dc91bf224946f744f99c6e0a0c76644e986b613a2240c0b9218d0ed62fc83b484230d5c28240b38166084222ac1d50d990ef640383bc886f45cc22a437b83a21a9a183c37b0afd071e38284f8809f071c0274303a39a0c1a0dec1d50e8106e601c8480833b1c4421b410d801620ea078c4d1098a009c08684230842106c1288257087a07342ea82d5025e04a417a82ef0a7606e434c80f10cea065418a81bd015206720dcc41b087a10842118015012a061c29781a70a661f9402a83c7062904362628027021a10741e18413006210e412b843105aa04bc17a818b01e219d40168195147626b42b18d0a81e314842b5850f140a1f9431f833701e238ea086c4d1098a095c1ab85d505aa04bc17a82ef06e606e4018818b0a2611c428284f5085e0c844a0810d037a06520dcc2570baa0bd41b982ef025e09440e6835709a213140138507082e148c36a851f087a14ec1018895079e003c008800102b206e407f831312821f9418a41b98a4206e433a83028bab10c412b452f86ba005433a8941200e0c842b585fd01760384297457da2e206240a485408ad7206c22987b28a5f14bc41e453ba0921a82297c3af11f9148681989c68a1f1d0c22988b70e85142e54185170a1226da246cdb91c02120c6fd44758a660622195c3370cf60cac52241b994562b944e48af30372257a0aec273116609c2016c02d02b9009e01384679a4e095a22fca1b145209744d5421599e608521a7c07d13890c9e2e3924322c90c5648283ce85bf457c450423591121cfa09bc6dd0daa19f41ef4027804e1c2c12b8bdd21ca10c2013c027046a) (q (ReplayFast.packedGroup 6 0x19c2e580cb23820ea409f81290142072c14083c7041a00dc7e780e103963f3c15991c122c20a7636886db119900de0e580cb261247040e9878b05fa0b4c8c6824d1086019c92f9269006e139411a420da382019c187877f10ba41ec7e7854f0aae3f3493487b10ce20044106428181d2022c03385cb019647041d4813f09ad02861e180a081bf4704347869b01be066a136c119022a019c89383bb097207e401b823520f6402439484d68453037c130422180ce172c1228373045a0982106c30f0dc241ec8ad815883f3470403384dd1422153c1de418fa2c2194c36886db058104fe8e086970d521dbc06fc3170b9d0286074808b00ce172c8e081d30196346401d80df094e3f3408485450a8e15ec1d48c3109ba1fc442e831706260834122876f056649bc17e84d90cde0ee2048cb8516ca297c93d8bb4811703a406581cb001602842b8808b0072049c38180d906ca159c84484d50b61022e05080e9001604fc04586ab01224124090413f8e1613543b1408b8016214404580d789aa160a048c0e90142055c38185710b32032c26281cb001604a48e580d70d560ea41b284d1078e024421185af209202a4071923f027e161c27c87b10f5a0c841218941031d022e0e5800b011602444288bef0aaa16c20c7c8670329055e1e492d081c7002c0548573234e41a409040a18142063c21880e309a2135438180a101d21fd406581cb0016093422a8039110642840ab418f81c6028407487f5031e091430f418f81c6134426a80a101d21fd4065800b049a11541f192fb02af14ec09040e381c603a40ab8039214202840058431049a10f42b18065029f1d845c183352305038e38180e90196055c0e5812706ca00e406c855f029e028415580e30ab2349c381800b049a23242b2849b003d038e0a781570e0603a4065855f09ae038c0904157814203a40e592b50719053e38180a101d2032c26281cb11064ad409990a3256e044c31785590e821c0c3d084eb0631038e0ed830903a21ab42eb85df0a4d028607487f5014213541e780e305da0bd42ad40e3898a03a4097812901421354268814f0fea0f3c38186c70196072c00580e3070209340c7853b208a0b1c29f841b09e613dc27d81570d721ecc19089410e362cf454d8a39220e2c6a0c7c24d012e1c0c1b288c922ce1cfc37f87070bf62204901846b1026001492f884909fa056413685df1221038e074812f0252028426a84d1029e1fd41e787030196072c0058faf05fa0914071857706561b443718229053a106c18d84fd1aa2102c6ad818f043a07e454f85111429063e26f8221031e2a6c1978b1a844329fc5178a7d0b3e3a4c26d8e8a831f14341968b7e81c70bf41b98245029e032c0e5800b0fea0f3c7d7870301c608843aa87b10f5a250484d810f0d4e2c6c51c832f1aa1038e1e78faf05a2250418a87d7021e038c2e6414f8fea0f3c38186c701960dac09f82ed0ab504fe0c3836b069a0bf436f86d7061a103a050c0e90fea04bc381800b029e028417c82ed05ea09343b6818f08460344261864b00660482068cb85176a2ecc00d8ba48143053c074812f098a028417782f3057d02860a780e9025e1c0c09486c7019613140e5800b01421a8c17d813f063102860a780e90e06072c065800b09ae0bf412283730502025c097870305aa13141c186370aee1b8c15b86550c46189c38c8e8d0bc6028433b8d5b01a249e438f92890c090e0e6a8840b04e208843aa87ad1282426c57a8a9504122c520a7c0e90e0604a436381cb06ca061c0a782f905da135c3b688130d5a0d0409086d70dd212c43a384fd2509053e0c3836b01d204a436380cb0dd20d3436f86d702ae0c340a7838305fa103e3d99166870714fc21e86df0dca0dac0e5812906ca04bc16a87f50196131400584d30d2e12441c8871524de0c84207889a8443106c92d8fcc827f04fc03b870305aa19d44a087ad0f960e0c3aa91bf0846106c92d86eb1f9a1c6c110458583a2014c00f4455879e072c95a8133022a09347d7888e87c703a406581cb069a0d6422a81cb256a04cc1f181150aa249a43b6824c8ab70bf47d7812089f349bc3ad438d8e820e32253c39b01be1534428438d80160934113876d0132214421a8562838f432c7fb8769071a071a24dc1d106821cf44654455824e06e220cc57b261d0b2e84d8a4684e309c42fa8966857f0b54005824d06320afc21e873f0b72426c52386950a3244e420c84f92512034215fc2fd06320b5400582cb057e09c46a842cb8632002c16586951706460c5d687610b3e4a6a207c40f10fa14c218cca35152a2c848668b308597224c3214221a3062e0c7a491a081d303a40e580cf015e04f481b8221001615c4165824d211248fc45a908e859715c434986a5083e0b2c2c2824d0ee631e2165c5ff0f9903a60e580cf015e02ac89881cb019e02bc05680ab04424a3c860813d206e14f412680e909a20c642bc803d0e8a11541654319879e49a493a8591094d03a611081cb019e02bc12680ad01d2135c3178731108a1d12074c221251e43040e580cf015e093405680ab027a40dc29e87dd002a1d1424d883301d23fbc614855b0aa2037490883188fbb32fc25984a68597072c41980e90a9e0b2a3edc00b0b691f3e03781d3061e1dfc39e81588f2301c41f7471583b60c2420f862c8c5f) (ReplayFast.packedGroup 6 0x484389864f043a3aea030c04905ea007c07487b48093013c00f81cb01fa0184024810101f6039c0754049803e425409c80490aaa12d2030c0fd009e007c0e58061020203ec09280af01d704f4927856880c304ec04b81cb009e007c030808f01fa0224009812901961b1c1f08147029a14cc0a784d305f60bcc234824d0f96019c075414f803e023c04481470b0a025c29981cb0026024c00584d7076e0cda09dc1cb009e007c030808f01fa02240b2801281fb007c0e5813b011e03f4048811581f6039a07ec01f02760224049808f01fa03ec03c855d1ffe04bc107809711c503f607e804f0276007c0e58129036a1a8c26b814f012e032c29a811524dd06d609484c505aa013c09d801f0396002c0bc81b505f60bcc12680cb223a0f843e588ac836b05e404b801f027604a4027808f0d8e051c299926f03020bbc1228373038e135a0c0c8eb049905e600f813b02cb04a42d9414f8b66007a09dc01f0396033c94780ab015a04ec00a86d28277007c0e580cf015614f40568229059d04863b0824880271bbc8cf85550025045615b80d9048a23aa06cc24d05de07b2027c01f0396013c26a80fd0206040407d80e7003e135407e80fb0202036207ec01f039604e409a8553251e03a63018186809f007c0e5804f0206040407d80d901cf01e405740d9839600542b4404f809e024600a8048809f007c0e5804f020604bc092810101f60f4c04880af83723ffc1fc4091803e072c09e80cf0a7a15a405580ad059e07440ea836b029e0bf2027c0610fea0184065801f0112023c1e783d502520ea41f081470b0a013c9708120809f0f3c00f806101960f54094817902e6013c1d78089011e0ea40a38585029a2034049800b01220bbc195875504821b341a288968123259c20686cd17220cc46a84061803e072c067822911bd012600f81cb030100de4a083210fae322c0b2401f8e0600dc02481cb00ea007c05780cf00c2036401c812511ea0d942b3814080c3002c00f8049039600dc03a8227013202bc067813500c21daa024c03700ea007c024809100164b6c0e5917d044218c2048c037001604e48be824c809300dc03a801f006e072c005809101ce15d41e2824d06e6061c17782fb012e421c054875d247e0f5c8d3868701d204d409d90e10faa069c065820d07ea476497e8049035e075c1d0404986021f240248505142a058c73f40e9a51e01848e240e7806e0f3400f8589049a0bec0a040d190b6090a048c2f50499007e01b8075039606d417a86310fea024404b81cb036a0bd431882ed05f203a40fc812500720aa407e829b06ca118c00f8059049a00dc005811504363ebc3b680d105960c942458baf01ce12ea08ac00b24de04541b183b7175d07e601b8091012e072c0da82f50c620bb417c80e90016467c09a906f00c22ebc12f8363148e086c91e4091839606d417a863105da0be407482d5006e002c19182a5054e467c09a824d044e0264030839b175e146404841b5847e03a401b81cb001607e411682ef05f6091411081b4845b07e40e5822103f208fc04b80e9006e072c005813520de044c08b806104be1d0c86b822c84bf09346a8871304361db421a41f9847e03a40e5800b0c6204f406782ef048a02b40f581f8847f0dac0e58229069a1b14110822d806e072c074800b233e04d4837811705fa093400a872900c2097c2c6911d066d08a61b586308443032c44140e9806e0f543fa803707aa072c0058631027a033c947853d05ea0bbc17d824506d60dcc41980e9041a1d7c07f83a70526354436e8448841b48bc71083a4836b467c09a8333175e044c32e85bf06fd024624b8090829f33fc8c683c081d3451c34380dd0aae48bc31540df977a167c5dd40a1888201c6038864504c1022e2aa854d0b61019e451876c806f072c07480cb0116470401b812f1106019c26984d10fb6084c3a24067839603a4065808b238200dc441874f01b2157c09780670b96084c05080df193e038415791c106721f3a050c037024e03a404591c10196072c0da8883042649bc3a7812f0426019c2e591c125c21df41898561055e192c14e403781d2022c03385cb2382032c0e5800b006e4c44050811909a23f0c86091cb029e0bd4177836b119e07e61388d50829f019c2e593110016086c3be811592ce053c6a840a1806e03a404580670b9647040e981cb0016028495a849d0076045412284dd045a07e41ec874083f31d740c7c3cf09ad0456074808b00ce074c05088510b9600dc988800b022a135421a821b128d04fe26e823f0aae1eb208ac0a1011603a403381d3093a00ec01b84d7079e2144005870a814303a404580670b96470406583a9027e0284177824504421a7426e40a1811603a403385cb006e072c06591c1075204fc050877d022a3f3c070800b09ae0f3c05488e710e61b6c1144115839603a404591c101960ea43c580670b9604fc050803703a6002c26b83cf0eba086c2b887ee81431fd4074403781d2022c01b84d30966046486080cb2382072c7e1877d261202847e780e10229028606591c103963f0c3c58cff014104568e081d3031e0aca050c22105f900de074808b00ce172c0e980cb039600dc0998851022a09b40fc83c704661d1201bc0e90116019c2e591c101960ea409f803705de09141b984dd045a0efa01bc0e90116))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4c05681a7036641fc3618b77173e0824197879e82f70d5c39985f10b6e174c56382110c2e091c85990cb15fa02b40bd86c30d8a1b545cf8b770a1a3e8a0bdc6eb188a1632038c5d90ba617c43998357039201a4123861700c6432c0568071088e1f0c2c681b309ce152c7e640718e0a1b547cc818900e23f3204dc5f106ae02743a493010136072403480390a7e018c98986670daa05ea108c347165a075c563416980ee2e8404e89eb039201a45ad81690a7e2e6421e8afc820b236c13a406f8e06433c1198d25119e093403782c5020903ae29880ea841f089447f420d868e1b7c36b834b0682095c40b83d9040504f66a4813d03fa38c20f6c3c900e904f60f68d4903ee04f470741ed9a920804732413d8c2e07b4824858b027907b611d858b044e026463380e2827b04f40f641f98026236a0fac27b023d07ce2b891cf111a16b2056c015015902be0d180ae82c30c8c0b0818b001904ee37e87050e1a04ea0f1c7f5019104260ea8c1311621bfc08441d584ae09342f9824283a7190430d8476839731e412b41c78b4a114422189c2836b0bec04341a9834a06a43bb419b9af60a146b241938af20f520bfc61d060d05f642a837e81a7070c0694179844609fc8eb41438b8a050a0b9c1f10aa2230a055c7050dfa068c05541719b2a07f477f4165835a04dc8a3415791aa47520a1c5790826178208fc11f1cde07dc6b5411f82863b9c2c5811f04760744653815701c7185c2b880e30281055e0a18ee70b16047c11d8ca700ea05041c583d8829f199440e411f823e1fe20a1c2011ad504fe0098250827b0bc4126411f8b1607b40a0838b023e093209dc083033630e40c64121838a0e4208ec0fb2095045600a80090022204435b410989420942082c37100b103f61a78ad481d739d40ff81f481d3087c75240d1834e052c06840d391321eb2044c18b01120032062c72b0ae61b442e9860f0e322342053c3d30731021e0098256801b288c00989ab01d2021c26284cd098e28ac5128a1d1a3a198c00688690e5204740698295010628548038a1706ae0d6450d8a190cf60d3412d8c94810f029c5148869018a021c50d8d2702860bbc1238381201618848158946810f03141c381910fee0ba43f580871455031650b80c51a4e286c16e8190818b285c0538a29142a0b640c88a1b018a28ac07580fc818b07341ab8a17142a0b64395800d05f631e4123833d142611fc24c8a18814f029c51580131356070490687fd1016181a053c0131356070490687f70fd618040438a17014e286c16e845e814f004c4d581c1241a1fdc3cd87eb010e285c3fd8795001a31e41918d27067a285450c8b57144e08443318a2505b22caa043d0a5001a200c36286c31446286451386330a12430c68e8a24801b28743868869014e28a42f685ef010e28ac26a800d0325021e08280130cbe288404389aa814f180408a81051442004c4d5844d010f029c0e08109010e031208aca2b1452048408a8a22824328a451586ff0bc61c3400984d513561acc16a82fb143606fc2298e88822b004c4d584d50b32178c38688690382114c5f19207098e12140698a250a5249947d783c510dd04162f885fd1ffa0412043c1150382042480e80a70e3e178c6858b590fee1f4c21983a3008a342c3fd87e700be0094386886b24ca289451186590242021c22d874c824314540758041143504562668a228213029c2f1870d0ea61d5c3e987fd0866342c1d184cb24ca2892082c013135503a62298a2901d203f62ee8a1e81d7349c50a82e701d203ac21882ef142e196c9128a2281d703a41a38a1506d60b9c03a8a1d09a228944778a2281d3113c2288a29001626aa073c5c522d5038e151872281af44c407f40cf849a061c9334063887210fc0d680628197074c0848219042e09541f040afa3d223740f940ad876a06ea055c2c703d9024e698822304c5024624f8746811f1f2454a408b81060b1c3844089811236dc3d140899c6a377c0af8f3880f31f2c3d6814b0d9204fc18f40618dbe1b5c2eb81048093240448140378cf60a64367817e80271c0c00f81cb0122023c00981030229004e00f80910092004c01b8089011e002c045849c809300dc0488013003e072c00592db0092024c07d80791ffe06e404b80608127012400f80910112023c0e580ab012e1bba024c013006e002c8e540378122004c00f800b006e012404b817d01ae04e2024c037003e02440448093011e072c2f386d3093a21d405681b8806f007c0488089011e072c01b80ab012e0124377806108f102ae00f80e9012100de00f80910112024c04780130396002c0ab83c709aa134409781290b0602a43ae817901961b1c1f087b102e605c40a3814d0a66216c2b3825324de038c06c82b3048a078c01b40918016004c048808b003e072c94780cf0a7a083c055806123961b4a048c013003e072c94780cf0a7a083c048801500c1024600f853d0396033c05582cf251e002c26a858304521b4a030c01f015602b422b9146809f02a48d34049803e04942a94013803e01240818091003e01242718103009e072c00582f50f6a023c049808900c2004c09486c7049a05347d78235066d01860e5804905ea007c08184e305f21ed402780930112023c16a800b00c2025c2a986ef098a1b1c1268533223a49bc10d800b086a) (ReplayFast.packedGroup 6 0x34e069894082370f0c8b14115839a467a079c6d101e5042e36d86d1036504162bb86db0bae0bdc00e40e1852a20aa02fc31f103901268a0804923b201240e2805f020a135426883c30216237c0c190e70d6a0524237860b0dc6038408a8675032a045c54f8a911faa2a7208bc54104e9045600980150f0e09fc08a85d90ba61b5433482f2822b0bf412386d505e602ac06b40e1838a439c0c188df0026349c15984e305be03842a487bd000a05cc0ea410b8dd20122082c04920de1ba43b3405f838a47242ba880d00be41bc98f91470ece045c373834906960d0c1aa813900260054082848f04ad041636c819907b501268a0810b038a004c8ee803d072e06140c58503101a428c0d38349069613141e1812105aa11bc21d86e5002a012408281690f0e09fc10f80c10e56174c36b877d0c220d8445783450235042e0e2801301f6045202fd1eb228e0a82027c3c705820512012cc39002e085c07240038cb60d4c2cf845303821c742f282ff09e224846018fcb004a203c40a80570f2a208c3ec810b0d06169c31e863900be13842de81df000646a435e404d809e184c027872b009902263308088841f0cfc1078dc302790d863e183e485070d8409e8283023d0d8614286f2820b36b409e81051a890cfe10788ff027a11ec72940e78496039c19f9314803f1c0c00f41b38e0606ca05cc70301710a66381829882e71c0c0b9413b8e0604ea0f9c70303e501ae381806a82cb1c0c0b241218e060482062c70301890186381806086bb1c0c28d40d38e06034a1adc7030cf901e6381807886b31c0c31640e18e0603821abc7030f650d5638187ca82bb1c0c0ae43518e061a621a7c703103d080e3818202869b1c0c479433d8e061f5219cc70311d105be381816e866f1c0c46242498e060922199c70307610cc638186b0845b1c0c116432f8e061c3a02dc70300b50cb6381883e86571c0c24943258e061ec2190c70310d90c7e38186b883771c0c0dd431b8e061dca131c70304c502c638180b086331c0c43840cd8e06033218bc7030b190c56381883886271c0c3d443118e061a42187c7030edd0c36381883286171c0c38c43098e061c8a183c703093d0c0e381837a80671c0c01940018e06000217bc70308b10bce381844685e31c0c21742e58e06107a16cc70307d90b4e38183de85a31c0c1ec42cf8e060ea2166c70307490a8e381839e85431c0c1c842678e060d82130c70306a10836381830a84171c0c15141ef8e063f0a0e1c70303850666381819881e71c0c07940ed8e0603b2041c703010501663818058839726c453885a914cd06f638187e2835731d40f7414f80f605a2063c013018e082c40e40c78026082c381801320be031c091c0150c9a1924222813e818f19e40e5402385e619940a7881d0c9a42943148015004614a464f905f09a6449c063812318f209320a7c703002a008c2948c9f0cca162c0a781ab04c1053e0918c79010d048e38180230cca005437287730a5245cc179814e80471c0c64f90a505e6199401181cd18f23fec150829f02460c0c123820c8047327c01181e50499008e16690a5010e327c01187b90e5e00541338651079606f2011c7030cca0bcc043872f214a008c133801518e21abc20f84aa859b4294150866505e6004c12b861707cd0b2e38181c50e010b1e54d85170a1200346908a9e858b113456d42c18be24474469404d8e060132071cd3f0afe038c1628e2303fa34fa071c7031a7e0b040fe8e230c2e025c3b5841d0062038c2c582f685831c0c16083c90c2e1b4417b80750c2a215a160c57905810b1615385710583185c0ad82f6857f004c2e8413785ca2a545908335146900d63818233062209341b6836f026e00d2110c703044103f61b380fd00190a062088280844b050c8288d0c816b02d421d41c98392060a107c20f044a125423e8f82857b004c88a42ab8e0602ec1d442a78026032214eccf3263641ea14cc2c510650a5615e8782850313b4687427f881a002c0e3401f82320d9400f427b802602720dcc703037106a61668780832715c40c94137834e06a2048c7110121047638181368227044c08e427180963182059c5f70165031e1ad80c684db0d741aa4263825621e2130c571086d097e0e4857c84b7170445541ef83a207ba129c1d1098109261f9883e848309e446b405b8af6213a00fc01f00b508fe381868c845b1cac2db4229965e17d422584bc844301ac10b421b812e071423a4211807a3ef2036c3f100da0faa0d9c617040505ee00991ae82d312340b4813d08fa37f20b4c47b092a36d2082c47b1a8502e61ec9048815b4b843f9409b846e0c9a045c5710116185c42c870b2476170c38183d900e9022e30b80718e061daa031c01300c601c43b188db12cd01c60318ac7002608440b4825104660412031c01313d6018c0388b990c2e091c57e85eb011601dc8c2896712161d4a045c21100262b1c031824715fa185c0388b990e66022c60982ef04ea233c4b3408b93d62b1c2e89121040e09d2038c063048e42cc56380130422258404d827480c7004c88a85f10e662b1c108835712c2174c2ec809b00e2296c2e881cd211e091c85980ad00c610fc36191bf0172022c3e18b7710f60cbc6df40ad8422091c57e90b30c2e004c4b0809b00e2174452d85f10e662b1c1ab817b2196)) (q (ReplayFast.packedGroup 6 0x144c00780112136056628f852302b1039e119837122b209c402c903106d617843c885770af2039c3a385130e92141c03183ff0033080404989bf159e006456440e784761cb41b582d305de07c4007874901ce018a04bc415012e064c0e785e10026094406491af0476107439685130105064630c86110c2e34942cb821882ff004c5ee80c880fb01f403f800c82f31844274416b8dd210c40bd40278026009a0a0c00302d6003209cd267010d048e0a18d5708710466137884704e5034e13c80d309d5044e1e19140820b1b4436d82610209030614781f4810b09e4340405d8dc61ba40134043865607c2015ce291a7a0804717802b1c4a07b430b857502b60172015cd3d008636c40158e13094601760fb8e0480570e2402e821d1c4634f401582011c5d01760218db1071234f402e91d7040207dc03a8e2f1c0a162c0a0802b0d3e13aa02ec38907ee100c7138e2d0b8a1ba460286e30f8a13ac69d40439a7a0214709805d0ade087c02140859a7a03040898e2f080a0e243e38e1d005638143dd8e230b161d4411181790d16021470b813d0e72389a089c2011a7903e636886db010500ae30b8e2500560fd480f86e91c4e0ff4716402b8c2e1b9409e8e250ade00ac1c787b7101200540fb80751c0a1ba436b90490c1202e433981d281ef186407540d986f210a427f87c0818704bc4a0406d8b2a014c181405780da144a027c5f30e5619b4274401f878601d2001c0d90362044c0018a6b001626c40278a53003e06442258a67202a1e9c3f380f9181a093422e83a31e4e11ec534404f81b2002c4d881c10226007c0d8800314d619cc44281cd0e66091c0068a2d009e072c2f8805714820bbc1a7837480af02940ee86f70f321e5c3ac87850186087c115404f8362013c2ce859b0b3203641238a2d0016027408989b1003e000c535865900ae07ec07b8a4102221bdc07087990f2617ac2f487e910420bac256817f17a503de17784610182158a027c0d9048e28b4005809d136207040d8871f0226007c0018a6b01ee0b8452d844b1482299c1778119018240440278dd88233073406c873303621c7c1238a2d000629ac08982e114820bbc1ba8323003e196434488290ef620843cd9039104e1d6400589b1014a00340e080c3040a087c0eb81db045e28dc85b86f5051609641828a488227000c0d78a6a81b3000c53581b101b206c433986fb14de007c0018a6b0cb2214c41387ff002604e44d840d9899229a200fc01f14a6048c0d8401f85d206c2001ca5b0226000c08c8e9509a2073400f824720222f240068a2d01b2061c52081dd094a06d62e382208007004c4d881b10ce6221c537811909a207348088bc9026a1bec52082d505ea3f2451b8a2d0006299c1d580bb1fa6310c0f7842b042213dc1e8875d07e106c610a81b1036a29c210aca5b14e2078626a8074836329c444281b103c2296a0d8c1b105f629c20f0c5ab014506c60d88a6714e2296c0d9c24d08ba0eb430641b1801626c42258a5314e2296c26a811314d606c40d7819083630b5416e82bb0cca29020d7c4c714d1062627382d28273132c96b412385ce349c51b411389a2294c0918a71022648642d581b10271048e52982e90ce6048c2688b390cae4aec00989b1037e1c841b487a7104619cc26886890b32048c1e9413989a204644428139026a451c83782d5039a294c0c481911062141c5348531090e122426686c31fbe119409e8a710f4a0c420c4c4d1002626c408c844b225e299a091ca710e42004c4d881bf06d21eac3ff83ab14ce4aec924411394de0cec1d18013136204640898a67206a296a089c725117d031647284cd098e2f4205fc1c10b3e0bfc4908077018a180405f80c104ae0dac1118712818b158c06081fd1bb1026637f870d05ca216204ac33109ad0236257915480ab0b242c981f100220a8a017c6d10db601b404182f30aee48ec37280970dc6048c00981c5031e01a409f823b0bfa00bc04c8393046e08f429f8421012a023431386290372044c02a8141019227b444988351e9a3b6c7be8f7703c23daa02ac013021100be36886db00da020c179813f0bfa08ec3728013038a01a4371857724760b9404b812303163e847cc907d22ae06248da81b318e2052466480c5083241c402a83c3005e14842b58a05099a0c02017c275035e00bc31240c5838a06240a4878e80db0314036818f8026119a062c6230aee048c32a406d8c461c3437280970aee174c11687af0dca025c06285d30bba002c2bb86d10dc6048c0ef818f07a608545d7806c842b025c89f806909ea067c393406d801601b47c391550429063e0ef818e842b0f4c33f41238c9a1b4437280970246174c27382f28247004c09141df8fea2f740c541238da2048c188878883ab1e340048bf48133089c04c8444824f04940938074819704941bb406b838a01ac06541b382020b2a023c0470366008c17141b39526011c16e8023151d0616991911482673c541428ec481d7184400a85c50bb21b5c37480eb0c76061488e843f030e069c0cf81ad0bb63f7c1339093026506162ec80150b8a1b5c31d86e907de19ac00b832c82d3185c1e940eb802a1b5c1a786e91f5e0bdc30b8169042a033c0c380ea82d31ba436b85d9002a171418d84e70c760d3c1a8866b0a02019c7d7818702890486092812b0371) (ReplayFast.packedGroup 6 0x477415340df848e1ccc17781cd0326032423f40dd80ba07ca06bc5d90ba6139c18d40b5816a0bc2067c2e91799032e2a385570b8a093a05ac26f016a0d52064c00f263d022e212808a816f134423540b383fe07f469c40a181ba003c083408f8282035c086406d85060a3c08f406b828610f409f4069801e44da02cc47705a1015e342931e808f02cc1214021836e0d52007c12701f604040e28021001e05b402c8255019d008609380fb0202171c035400f824e040c07d8101038a004c00a8021001e04bc0238c7905de04641b9802f00d201b409f8255019603b40b7805700621bac17284a1016e014c00881cf0bbe0282036c0150c2217742e985d905b22f7425f80c9175e023a023c181001f008409380fb0202040c0e28013002a037c08492c50862011c126825704aa0ddc0cf805902de003c036814d076644743c78ac681bf049c07d8101020607140dc825502a5008606f80210213049c07d8101038a004c00a8431049a095c12a83770c2e067c007806d079e46bc5ee40df804203ec0808013030203240f191d925fa077c10d84810bba00bc0188011094204fa010c127038a004c084843105de037c09f86170042069c18680ff0bba0472010c1090862040406f813f0c220dcc0978c79024e040c07d801501da04840b78149029a0c0416c8baf00ae008206fcc79024e040c07d8101048e09542da80ed024205bc0a681e900c623dc28480de821309340c08101258a049c08180fb038a004c00a825506ee01640dc816f001e0534084827500da44743c782bc830303ec08081030026005412682570196067c0c081e70c190696212824b07aa0af45ce886282f7499c0bd419f8be6128206cceed1ada3bac7518eef01b23ba2019c6db0065015637e80548327069414c406f8b8e01ba0b2c01302c902663078098816b002c05a41618a0e0582050c1a7014101862ef80608323171c12d4177802608c20afc6190c22099c236815f065904f601582971e2d047e09e811f04fa0a0a0bac0130ba9057e27784b105e5054e218824c829f06ac11a40c181821be2086c17513a5035e06b814080fb01f44e480811375035e03e8081137902ce11b82190d82020a058c0850191029e395824d08ba06ac0a24085816600548a080850c22185c2bc85d309aa02c2042c0850166029c0a24085814e1fd45ee85790f7a00240af80b30016005430c8611021a1b5436286c30d7e1b440ef808506ba0ad400189d3167a053c54b40ab822601d2053c0b3002a18642bc80a7015616548658faf039e0d5a055d141014e044c05980150c32184430b85790ba60ccc0628362814f02cc30b85790156029a061c6110c2e1d2c17940ab82be02ac059800b0c2215e43fa87bd000a001c06187471a4a0bcc16981df0d86055c8aa853103d2071a061c5790f7a00240038bdd0fea057c05980150c32184430b80d700e617141f882491eb608940d091bf049a069c0d682a31fbe3f8c37180c30e69035e2bc80ab0f7a002400387f502be02cc00580150c32184430b9155017a071c6a880ff01ae171c0c88541048e1ebc0a984a9066a0124001415f815602cc00580150c22185c2bc80e30266057c0bb811322aa05141b58187017a1ba41a58d5b0a2e000a0bbc0b3002a02ac099861702ed061e0d082fc82ef0d8c374852d1ab5057e13280b282671b5c086c6190c2215e42e991f1037902ae05980150c22185c2bc81330ba602ac36b836b030e1ba418d834f10020bf4152834b021a000c0af91f10e8d057e2e4842d02be225a055c0b30c2e259c05580b30ba6450430c86170af206ac1e940ab8166174c00a86170af21fd40898bdd01561c140e786c50daa11cc4168173805a062c13a800c815702cc099861705e605cc12380ab12cd05ce09980b30c220c3c2bc8619002a174c3e18bdd0c2e0bf418c85a10346259a0acc7490e8e259a099c0b30c2e158a059c01304ae050c128843d002202cc1b58787128d02ce2bc825104ae050c21e80111172067c2f080b30e2e168c847820b01fe259c4e082c515a503de22980f716be2ca416d8b9681ef0b5c35d40f581820a1a073c0c10265038e2e280f70bc102fe00987e4817b17e425b40b991b6455488a40b58be617c405e4097a1963fdc21f4063a3e608741118dcc803b10e405a80dd0c690066071828d1d810046009872d00c600442a385d705ca00743a391f10031007603180110bae170c128823b00ea02e400e406380c60942008c01110b217842bc8019003b1e1c2b1401981920062008c251047608cc0e8872d0bbe00cc0d58309003a073c2d781c3037a003c008809706d60dc4375909b02b20c1a04bc72d04a208ec133803300ea499c0b584710dd60db4195915b02860f3c04a403384c200ca031c58f0b26153c1ac80f9048a162c2ca806313da0f4c26a80f080c7349c0f282330aa2164c2a7835901ca163c07c872d03461b141208c7b048a08e4169858b0b2a158c389837100c6025c1e780f1099e1084209832504ea0b1c07a406383ce08e40f2858f0b2627b439681a30d8a03e42a783590b160dd40b98177018e0bd459b8195152a2cbc05f89d080330944818872d06d608cc07385470b8a175c1728747000a1d241ce806307fe243400c40e7847608cc1b8915904e20164396836b002a039c2ef81cf003a020c0de830b0386))) (q (q (ReplayFast.packedGroup 6 0x24a020c0b1054e005436b8133061e0e9c03e84070081015e024803f00520a9c02883c3008e17cc00a80570dae04cc187834b030d015e01482a700a20f0c88e80490af21ef40038d0d000a1fd402385f3009e077c3a382d280a30124023802900260f4c033805103c6015a028c6190be60a9c2bc80e30dae10f404180510191019e0148013009202c402382a70af2005404e805701c604cc21e827f074e020403f922080af00a41e98049008e18642f982a70af200542e9826d03560ccc0278f5b20f633cc14e81d9058623e2027c43d04fe354411183a680931774023c087007f004c01482a706d6091c0a1843d0f0e1484210803f002203fa01fc2a7048e050c21e8787083a10841b5806f04be143c01f83a702c63542014c0290bba011a014c01313da446c0098047082600a2023c0130002236a01fc06f1ab500a6153801513da094412b843d017644742fe837306d6105c2e283e90bbe04140d5851308e2011a011c5d90ba6062200dcb9b00362e3469387711679006e014801b16d2008c5e6801313ee06fc0678bf90f4e208c3ca84c509a2059c5e385990dee076c05887448037008c5e6801313ee06fc0678bf90f561ffc1af801b179600a42628d0b017a02c42ec85d3014d00a600980b100e9006e5e6801b04ba2f0426288370189008e1af80130052008c80a87ab0eb2135400989f706be2f0405e918510ca01dc28380fd0073003c28140298366095a011c2dd00462da2000c001004a0b5400980150e5617742ec85d3013a185c02482f9005203ac36b86e900720614308863b041a259c0d181bd0b4200141ce8095034900a6395861700920bb40148025049a184418c85a1007e447403386c505ed00fe39585dd0c2e01240148013004a000417686110632168412682f9013a174c2ec803f00de06ac11c81a30b261b4436a86c505660cdc0c2813104ea022201fc013013a00fa024c5d30bb217743958025002a0934308804b0092013c361814f2239013e2e985d9000200940098015049a012c3628037030a1c4a025c04f10020bf2024c0d7069e0bf201fc5d1074d00e621e824c800300042ee8039005207140128013005e09343088617223a0af401f842706960b4c0ac8182807f185c3088025049a174c2ec8015007e068406184e705f900fe11c80910a560b3c60d82fc807317740008029004a0b54009906f028e052c0a68581098a02e4395802f0c2200e463e86ca80730d2c17682b3063209da000c029004a093430c86110bb2174c0d580d100020aac01c4001838a000418a83130daa01a201cc1c5228e03249909313087e067418b82d30dae4272014c12f0c2e04ac009800f024a08fc01280150e5617742ec85d30ba20934308826d0052147413c82ed05520a6c15280ed074e084c129876d06722ebc3c883010a0900a6126813705fa05e441281e50709009617782f5048e009400780290c2e009401c82ef0e6618440d4800f039a004c092823f05ea0084123836b007e0c9c07f403f85262a5201cc025025e0bbc39986110352185c09280390042091c1b582fb039a005401f857700ae0d8c11685d3019900fe012812f01bd00a680581ea804b091c1b582f505de0734014802500960c9c012803f005200841b58013002a451c3088577061600bc2ee822d0e4e0af404e8274804b012401f80290072091c1b5873305de073409480250b32015e01783270bba11fc04f80fe804b00a4123836b05ea0bbc17d85bf0c520092025d14710a9012617d802905ea091c1b582ef039a01248de862918721b140ae404980920dac30b869480930bec17a8195007e00a431b8021048e0dac17782d5002627445848af50cb602940ee80490d06208481c879304560ae4103820904b2426c58a404985de0bd40108b09048e2bd40ee82fb032a196c00989d100520b5437880e102220404599403f85f60bbc17a8021152a00a41b581cd007e16ec02481ad025205f2024c2fb004200fc2dd82ef05ea2a54014824706d61ccc0e680490ef2135c1bf403f820200a617a802106d61ccc17781cd002a00fc54a8941016a00a42ec86c50ba61a82014c03f039a0dac17a873305de0bec0108a95048e00a40948049128218440e180e4807f00a40948021007e0bd41b582ef039a012c3998941016a091c308819103860884072404b848e07340da861704ea08a407f81eb0096025a014c2f50042091c1b5873305f607343088617026a451c8cf819301a600a41b1403f85ea0084123836b05de0bec0e68013007e177404e874902ca467c0f58079128200a402b403f8072073409480130bba0cba01cc039048e0bbc00281eb000e00841b582fb007e04bc1238617226203fc29c8362807f00e4010803f007717748a04039848e0bbc00281eb001200841b5873305ea00e401d80ef022a184430b83e5020225045988967021e08a4124808c8203184417a82fb002a0adc0dd40ef848e0bbc00281eb00420bec26b8baf00af185c1b140218026078c2ee817f00420a9a024c2cd01de0882010c5dd048e0dac17a82ef039a004c08080570392062c34288df21ce0f0c0a681490a0e00848288049017a045c44983288203185c2ee824706d61ccc17a82ef05f6073400980150af2184407d8005001207ac1f281010786030c09d8941011e0e9a080d19f07a608b44a0826a81f7) (ReplayFast.packedGroup 5 0x5c2bc85d70fa2003c04d8172802f000400b806d00561b9400c4017805200fc13c8579000200f401890eb07ea104c00980150da21b9401785d71f26041c0c680c70862218400b80db004a0c7401b854101b2010608d8074806309e400691d9007e0e240008ec701ce008400284130026001c03587370ad6065c285402980620004014806c80570a24148802a807f005400086170082028c01f40418002002c07a85dd000201b48ec80e71d8e02144608407018100fe30c861104f2016a00dc63f003500e600980010ba900c600090d900e9001e00380098002251c2b185750c2e00841e4815a800f000477981fd1b1100163fa8bdd001200143df91c9000e0214000802d0ac600c41fd8d7103fe366a002c005010a1fd400091c9006b14bc203802c800b00245ee808502261fd42bc8da11a6e10046cb91410792038c03980048063004c2bc800105024c54071926d1a4213ac0474009a3922f7400081fd0056080408987f50af21d140168171027a3c5c022856d00123c3424180d50eea019401a80e301d20df478140098fea000401680850af21ef401880090ac6057c2038f12806345042bc87bd00121d54268908c805b02cc2304029805215cc32380f3021500a60bb80291a4e0132014c00103c1009607b89de8047004c0cb4021800201d2007c18d01f1003600782108003003403780010026094412b82ef0eda0042006c0290042259a002c71304ea0582000c5dd0c2200941268001054e1864002800d001e071401182d3054e15e400980150ba600bc36a866903c6012c18c82de8047003c3fa818a801b001400080130042009412682a70c320274011803117ba14c401691ab001900c62e986110af2005436182f30c761bac116862303aa054488e815507dd008e00080050ba61844012824d054e15e430c801505a61b5401186e321c219a43d7804b05660c6447c911d0f7a14941348908800b00a400080210dae0bcc4b38747000a03ea014c617006200a41058013002a0c8494a4031804200a4018834d00e2082c2b88013002a16d483480a9054e0f241e28537083a095c23882f504820e844b940318dbe1b5c0cc820280530d34038801322e60a9c20e825706d600c2010c01300520a9c010861700e210741a680390e7600c201cc0130052008430b82a7078a0d3403585790792082c0388421083a00e4287856b0a42050c00a83210b5e41a40548587063614dc0a89001041e00fc8678262807f07a4180851117d500860098029007e0944010824c807f004c01482a70af200fc02385f3009201441e187f5223a1ef405e827f0952001c68680570082013c03780630402)) (q (ReplayFast.packedGroup 4 0x185c0058009079e002c30b800907a60034003800b8bba003400482bd0be2002c05c815700021cac0a28009223a005406585f10bb21b0c3e180ae801b185c00085628013005400085d90e56174c00485f1028a014c63a81bc801300040a280210bb21e7463a82f2800f1fd400980070c2e00042ee8085000a1b8c01a4007800207b400388c707860082003c0070e0e1bfc38680010e8a08ec1ad4007801a000400380330e89001e00685d7000200542bc8007083a050c0078009055e1b5c36f831b00c20d2c1a087c3067a456c00f83d3025a1d142c98042801f00040038075001a175c00080150af21d941ca80a1053e03c2003c00d083a050c00380191f9a15ac010800f000202dc8ad850b0a5d003e000817a801b00043c380ab02450026004800d001e004c00a803d002e15e401080050786104c00e85dd0fc9003e42f80098026001c01d8001001e0ac400b87d10011001e01280130002003c1588017071201ac3f28006804b000400785dd000a02ac0b440198002150a007c00f003200940a18013002e000421e928d0dc61b94017832725fe05cc37683950082231a007c0250026005400b857900024a3437186e5005e4bfc3f281730b8e026c0074025802a15e43088001251a174c007401980761b9400082ad2282004c00a91b307ba) (q (ReplayFast.packedGroup 3 0xc2b883c9203e006400a80130115000e0048021001613540058007004e008c003800b003e009c0108005002e00a40068001010e11c41a3802d000600941738745081201540cd801b001d00b60068001005900a6003800100be0c7c18d8026802f001c0008099027e08ec3a2400b800e0004017800703f2001c005800102720afa001c02900062b7403d8016805f04e413d400d800209ec933800c8057001c01c40138026037200ac01500b100a6009807c804b004c047401f8026017200ec0130a41006600a81ce802f004c4fd400f84023c5a006c013000e095a005cd3703fa00046ea4009800e00043728174800f) (ReplayFast.packedGroup 2 0xe021c01580050dca002400186df0bbe175c000816b000e11c4056813f223a06ac39f4009800e01aa002c005000e063a002c005000e02fc003800503ae0072002c005000e004404340058002251a001c021000e002c3aa8c7b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30673 : (runProg 6 (evenMask 217) (s30673,get4 s30673 0) p30673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h18 h20 h36 h48 h68 h76 h82 h84 h86 h88 h104 h106 h118 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30673 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4878,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1933,(R Z5978 u68 68),Z1933,Z1933⟩,⟨Z2859,Z7033,Z2859,Z2859⟩⟩,⟨⟨Z267,(R Z4150 u36 36),Z267,Z267⟩,⟨Z1295,(R Z5176 u106 106),Z1295,Z1295⟩,⟨Z2145,Z6308,Z2145,Z2145⟩,⟨Z3092,Z7349,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z496 76),(R Z4396 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1452,(R Z5474 u106 106),Z1452,Z1452⟩,⟨Z2344,Z6618,Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7662,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z717,Z4616,Z717,Z717⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5708 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6832 u68 68) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7833,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1084,(R Z5080 u86 86),Z1084,Z1084⟩,⟨(R u118 Z1969 118),(R Z6014 u68 68),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2932 49),Z7106,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4258 u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1321,(R Z5337 u86 86),Z1321,Z1321⟩,⟨Z2198,Z6436,Z2198,Z2198⟩,⟨Z3112,Z7422,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z556 79),Z4464,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R Z5532 u36 36),Z1499,Z1499⟩,⟨(R u126 Z2384 126),Z6680,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u63 Z3271 63),Z7696,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4684,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1763 u106 106),(R Z5758 u36 36),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,(R (R Z6865 u68 68) u104 104),Z2678,Z2678⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R Z3988 u86 86),Z88,Z88⟩,⟨Z1171,Z5118,Z1171,Z1171⟩,⟨Z2029,Z6088,Z2029,Z2029⟩,⟨(R Z2986 u62 62),Z7133,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z366,(R Z4292 u86 86),Z366,Z366⟩,⟨Z1370,(R Z5367 u86 86),Z1370,Z1370⟩,⟨Z2240,Z6492,Z2240,Z2240⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7567,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4504,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1533 126),Z5556,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u49 Z2518 49),(R Z6738 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z7741 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4790 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1817,(R Z5789 u106 106),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6925 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4028,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1260 u17 17),(R Z5152 u36 36),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2107,Z6156,Z2107,Z2107⟩,⟨(R u127 Z3049 127),Z7167,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4340,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1403 20),(R Z5392 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2303,Z6556,Z2303,Z2303⟩,⟨(R u126 Z3219 126),Z7623,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z690,(R Z4554 u36 36),Z690,Z690⟩,⟨(R Z1627 u24 24),Z5606,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2539 113),(R Z6782 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,Z7783,Z3418,Z3418⟩⟩,⟨⟨(R u20 Z926 20),Z4836,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1893,(R Z5838 u106 106),Z1893,Z1893⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6988,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z4884 u106 106),Z1025,Z1025⟩,⟨Z1942,(R Z5986 u68 68),Z1942,Z1942⟩,⟨(R (R Z2883 u24 24) u54 54),Z7058,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z275,Z4156,Z275,Z275⟩,⟨(R u18 Z1299 18),(R (R Z5317 u36 36) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2149,Z6336,Z2149,Z2149⟩,⟨Z3096,Z7361,Z3096,Z3096⟩⟩,⟨⟨Z512,Z4412,Z512,Z512⟩,⟨Z1471,(R Z5511 u36 36),Z1471,Z1471⟩,⟨(R u48 Z2349 48),(R Z6636 u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3255 127),(R Z7670 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z721,Z4630,Z721,Z721⟩,⟨Z1712,(R Z5715 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2623 113),(R (R Z6841 u68 68) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,Z7845,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3864,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1142,(R Z5085 u86 86),Z1142,Z1142⟩,⟨Z1978,(R Z6026 u68 68),Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R Z7111 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4268 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1330,(R Z5343 u86 86),Z1330,Z1330⟩,⟨(R Z2211 u47 47),Z6448,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3116,(R Z7437 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z601 76),(R Z4476 u36 36),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1503,Z5539,Z1503,Z1503⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6700,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7709,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4724,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1788 u36 36),(R Z5763 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2687,(R Z6875 u68 68),Z2687,Z2687⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),Z5129,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 Z2038 48),Z6108,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u126 Z2992 126),Z7146,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4304 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1382,(R (R Z5374 u36 36) u86 86),Z1382,Z1382⟩,⟨Z2245,(R Z6508 u104 104),Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R Z7581 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4516 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u126 Z1542 126),Z5561,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u113 Z2527 113),(R Z6747 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3353,(R Z7749 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z787 79),(R Z4797 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1858,(R Z5797 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2738 113),Z6941,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4126 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1267,(R Z5158 u106 106),Z1267,Z1267⟩,⟨(R Z2131 u106 106),Z6168,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),Z7304,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4352,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1412 20),(R (R Z5398 u86 86) u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2318 u47 47),Z6572,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 (R u118 Z3223 118) 126),Z7634,(R u126 (R u118 Z3223 118) 126),(R u126 (R u118 Z3223 118) 126)⟩⟩,⟨⟨Z695,(R (R Z4564 u36 36) u106 106),Z695,Z695⟩,⟨(R Z1631 u24 24),(R Z5618 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6815 u68 68),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3456,(R Z7799 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z963,Z4857,Z963,Z963⟩,⟨Z1901,Z5854,Z1901,Z1901⟩,⟨(R u63 Z2821 63),Z6997,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,Z4901,Z1065,Z1065⟩,⟨Z1955,(R Z5994 u68 68),Z1955,Z1955⟩,⟨(R u118 (R u88 Z2889 88) 118),Z7069,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z286,(R Z4164 u106 106),Z286,Z286⟩,⟨(R u18 Z1305 18),(R Z5328 u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2153,Z6402,Z2153,Z2153⟩,⟨Z3101,(R Z7380 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),Z4428,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,Z5519,Z1482,Z1482⟩,⟨Z2355,(R Z6652 u104 104),Z2355,Z2355⟩,⟨(R u127 Z3259 127),Z7679,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4644,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u36 36),Z5722,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2634 113),(R Z6847 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),Z5103,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2001 u47 47),Z6056,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2956 113),Z7117,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4276 u36 36) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1338 u82 82),(R (R Z5353 u36 36) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2218,Z6464,Z2218,Z2218⟩,⟨Z3120,Z7445,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z610 76),Z4484,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1511,(R (R Z5544 u36 36) u106 106),Z1511,Z1511⟩,⟨(R u48 Z2469 48),(R Z6716 u68 68),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u127 Z3297 127),(R Z7715 u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4759,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R Z5769 u36 36) u106 106),Z1799,Z1799⟩,⟨(R Z2696 u84 84),Z6889,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5138 u36 36),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u48 Z2045 48),Z6124,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3006,(R Z7157 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z406,Z4320,Z406,Z406⟩,⟨Z1392,(R (R Z5380 u36 36) u86 86),Z1392,Z1392⟩,⟨(R u76 Z2277 76),Z6524,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 (R u118 Z3208 118) 126),Z7587,(R u126 (R u118 Z3208 118) 126),(R u126 (R u118 Z3208 118) 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4524,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5567 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6768 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,Z7755,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4816 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1868 u68 68),Z5805,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2745 113),Z6966,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4134,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1283,Z5163,Z1283,Z1283⟩,⟨Z2137,Z6264,Z2137,Z2137⟩,⟨Z3068,(R Z7336 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z478,Z4374,Z478,Z478⟩,⟨Z1427,(R Z5409 u86 86),Z1427,Z1427⟩,⟨Z2328,Z6588,Z2328,Z2328⟩,⟨(R u63 Z3234 63),Z7642,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z705,(R Z4582 u36 36),Z705,Z705⟩,⟨(R u88 Z1649 88),(R Z5656 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6821 u68 68),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3467,Z7808,Z3467,Z3467⟩⟩,⟨⟨(R Z967 u84 84),(R Z4865 u36 36),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,(R Z5954 u68 68),Z1922,Z1922⟩,⟨(R u127 Z2840 127),Z7012,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),(R Z5076 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1959,(R (R Z6002 u68 68) u104 104),Z1959,Z1959⟩,⟨(R u118 (R u88 Z2900 88) 118),Z7096,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z295,Z4178,Z295,Z295⟩,⟨Z1315,(R Z5332 u86 86),Z1315,Z1315⟩,⟨Z2157,Z6412,Z2157,Z2157⟩,⟨Z3108,Z7389,Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4444 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1494,Z5524,Z1494,Z1494⟩,⟨(R u48 Z2363 48),Z6664,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3263 127),Z7689,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4662 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1759 u106 106),(R Z5753 u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2647,(R Z6858 u68 68),Z2647,Z2647⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1161 88),(R Z5108 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2024 u104 104),(R Z6074 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2969,Z7125,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z344 79),(R Z4284 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1363,(R (R Z5363 u36 36) u86 86),Z1363,Z1363⟩,⟨Z2235,Z6476,Z2235,Z2235⟩,⟨(R u63 Z3138 63),(R Z7470 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4492,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1527,(R Z5549 u36 36),Z1527,Z1527⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6728 u68 68),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3319,Z7723,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z760 15),Z4765,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1812,(R Z5777 u36 36),Z1812,Z1812⟩,⟨Z2700,Z6897,Z2700,Z2700⟩,Z3639⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4018,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨Z2084,Z6140,Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z7162,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4332 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1396 20),(R Z5385 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨(R u126 Z3213 126),(R Z7614 u104 104),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z669,Z4536,Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5579,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z6774 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z7760,Z3397,Z3397⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),Z4821,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1873,(R Z5821 u106 106),Z1873,Z1873⟩,⟨(R u126 (R u118 Z2790 118) 126),Z6979,(R u126 (R u118 Z2790 118) 126),(R u126 (R u118 Z2790 118) 126)⟩,Z3686⟩⟩,⟨⟨⟨Z249,Z4142,Z249,Z249⟩,⟨Z1288,Z5169,Z1288,Z1288⟩,⟨Z2141,Z6280,Z2141,Z2141⟩,⟨Z3085,Z7343,Z3085,Z3085⟩⟩,⟨⟨(R Z485 u12 12),(R Z4384 u36 36),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1436 76),(R Z5424 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2340,(R Z6604 u104 104),Z2340,Z2340⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7649,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z711,(R Z4596 u106 106),Z711,Z711⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5664 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6826 u68 68),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3496,(R Z7822 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u20 (R u18 Z974 18) 20),Z4873,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1926,(R Z5966 u68 68),Z1926,Z1926⟩,⟨(R u127 Z2849 127),Z7022,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3764,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R u20 Z990 20),Z4880,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1935,(R Z5980 u68 68),Z1935,Z1935⟩,⟨(R Z2880 u54 54),Z7055,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z269,(R Z4152 u36 36),Z269,Z269⟩,⟨(R u18 Z1296 18),Z5184,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2146,Z6312,Z2146,Z2146⟩,⟨Z3093,Z7350,Z3093,Z3093⟩⟩,⟨⟨(R u76 Z497 76),Z4400,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1465,(R Z5489 u106 106),Z1465,Z1465⟩,⟨Z2345,Z6620,Z2345,Z2345⟩,⟨(R u127 Z3252 127),Z7664,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z718,(R Z4622 u106 106),Z718,Z718⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5709 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6834 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,Z7836,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R u18 Z1093 18),(R (R Z5081 u86 86) u106 106),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u118 Z1970 118),(R Z6016 u68 68),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2940 113),Z7107,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,(R Z4260 u86 86),Z300,Z300⟩,⟨Z1324,(R Z5338 u86 86),Z1324,Z1324⟩,⟨Z2203,Z6438,Z2203,Z2203⟩,⟨Z3113,Z7423,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z557 79),Z4470,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R Z5535 u106 106),Z1500,Z1500⟩,⟨(R u126 Z2394 126),Z6688,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7702,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4698,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z5759 u36 36),Z1765,Z1765⟩,⟨Z2679,(R (R Z6866 u68 68) u104 104),Z2679,Z2679⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3990,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R Z5120 u106 106),Z1181,Z1181⟩,⟨(R u48 Z2032 48),Z6090,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2989,Z7134,Z2989,Z2989⟩⟩,⟨⟨(R Z374 u24 24),(R Z4294 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1371,(R Z5368 u86 86),Z1371,Z1371⟩,⟨Z2241,Z6496,Z2241,Z2241⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7571 u104 104),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u126 Z1536 126),Z5557,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6742 u68 68),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3335,Z7744,Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4791 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1846,Z5790,Z1846,Z1846⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6929,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4032,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1261 u17 17),(R Z5154 u36 36),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2108,Z6158,Z2108,Z2108⟩,⟨(R u127 Z3050 127),Z7169,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4342 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1405 20),(R Z5394 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2304,Z6558,Z2304,Z2304⟩,⟨(R u126 (R u118 Z3220 118) 126),Z7626,(R u126 (R u118 Z3220 118) 126),(R u126 (R u118 Z3220 118) 126)⟩⟩,⟨⟨Z691,(R Z4556 u36 36),Z691,Z691⟩,⟨(R Z1628 u24 24),(R Z5608 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2540 113),(R Z6790 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z7787,Z3420,Z3420⟩⟩,⟨⟨Z960,(R Z4842 u106 106),Z960,Z960⟩,⟨Z1894,(R Z5840 u106 106),Z1894,Z1894⟩,⟨Z2806,Z6989,Z2806,Z2806⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u17 17),(R Z4886 u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1946,(R Z5988 u68 68),Z1946,Z1946⟩,⟨(R Z2884 u24 24),(R Z7061 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z277,Z4158,Z277,Z277⟩,⟨Z1300,(R Z5318 u86 86),Z1300,Z1300⟩,⟨Z2150,Z6338,Z2150,Z2150⟩,⟨Z3097,Z7374,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z524 15),Z4414,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1478,Z5512,Z1478,Z1478⟩,⟨(R u48 Z2350 48),(R Z6640 u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3256 127),(R Z7672 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z722,Z4632,Z722,Z722⟩,⟨(R Z1733 u36 36),Z5717,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6842 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,Z7847,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1150 u24 24),(R Z5086 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1983,(R Z6028 u68 68),Z1983,Z1983⟩,⟨(R u113 Z2952 113),Z7112,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4270 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1333,(R (R Z5345 u86 86) u106 106),Z1333,Z1333⟩,⟨(R Z2212 u47 47),Z6452,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3117,Z7439,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z603 76),Z4478,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1505,Z5540,Z1505,Z1505⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6706,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7712 u104 104),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4752 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R Z5765 u36 36),Z1796,Z1796⟩,⟨Z2690,(R Z6878 u68 68),Z2690,Z2690⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4002,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1228 88),(R Z5131 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 Z2039 48),Z6112,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u126 Z2998 126),(R Z7152 u104 104),(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4306 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1388,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1388,Z1388⟩,⟨(R u48 Z2248 48),Z6512,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3164 127),Z7583,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4518,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1545 126),Z5563,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u113 Z2528 113),(R Z6764 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7750 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4813,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1865 u104 104),(R Z5799 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2739 113),Z6942,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4127 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1268,Z5159,Z1268,Z1268⟩,⟨(R Z2133 u106 106),Z6248,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),Z7320,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4360,Z455,Z455⟩,⟨Z1421,(R (R Z5401 u86 86) u106 106),Z1421,Z1421⟩,⟨(R Z2319 u47 47),(R Z6576 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 Z3226 126),Z7635,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z702,(R Z4568 u36 36),Z702,Z702⟩,⟨(R u88 Z1643 88),(R Z5636 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2549 49),(R Z6817 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7800 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z964 u84 84),(R Z4859 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1918,Z5855,Z1918,Z1918⟩,⟨(R u63 Z2826 63),Z6998,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),(R Z5073 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u118 Z1956 118),(R Z5996 u68 68),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u88 Z2892 88),Z7070,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z288,Z4168,Z288,Z288⟩,⟨(R u18 Z1306 18),(R Z5329 u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2154,Z6404,Z2154,Z2154⟩,⟨Z3105,Z7385,Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4432 u36 36),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1490,Z5521,Z1490,Z1490⟩,⟨Z2357,Z6656,Z2357,Z2357⟩,⟨(R u127 Z3260 127),Z7682,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4652 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,Z5729,Z1737,Z1737⟩,⟨(R u113 Z2635 113),(R Z6851 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3880,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 Z1156 88),Z5104,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2002 u47 47),Z6060,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2958 113),(R Z7121 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4278 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1339 u82 82),(R (R Z5356 u86 86) u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2223,(R Z6468 u104 104),Z2223,Z2223⟩,⟨Z3122,(R Z7446 u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4486 u106 106),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1512,(R Z5545 u36 36),Z1512,Z1512⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6719 u68 68),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3299 127),(R Z7717 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4760,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1801,(R (R Z5771 u36 36) u106 106),Z1801,Z1801⟩,⟨(R Z2697 u84 84),(R Z6894 u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5139,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 Z2050 48),Z6128,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u126 Z3009 126),Z7158,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4322,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R Z5382 u86 86),Z1393,Z1393⟩,⟨(R u76 Z2278 76),Z6530,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 Z3210 126),Z7599,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4528 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5569 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6769 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z7756,Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4817,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5817 u106 106),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u126 (R u118 Z2781 118) 126),Z6972,(R u126 (R u118 Z2781 118) 126),(R u126 (R u118 Z2781 118) 126)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4136,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1285,(R Z5165 u106 106),Z1285,Z1285⟩,⟨Z2138,(R Z6268 u104 104),Z2138,Z2138⟩,⟨Z3071,Z7338,Z3071,Z3071⟩⟩,⟨⟨(R Z481 u12 12),Z4376,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5415 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2330,Z6590,Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R Z7645 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,(R Z4584 u36 36),Z706,Z706⟩,⟨(R u88 Z1650 88),Z5658,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2569 113),(R (R Z6822 u68 68) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,(R Z7818 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z969,(R Z4866 u36 36),Z969,Z969⟩,⟨Z1923,(R Z5956 u68 68),Z1923,Z1923⟩,⟨(R u127 Z2841 127),Z7013,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1075,(R Z5077 u86 86),Z1075,Z1075⟩,⟨(R u118 Z1960 118),(R (R Z6004 u68 68) u104 104),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2912,(R Z7100 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z296 u86 86),Z4180,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1317,(R (R Z5333 u86 86) u106 106),Z1317,Z1317⟩,⟨Z2158,Z6420,Z2158,Z2158⟩,⟨Z3109,Z7392,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z550 79),Z4448,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,(R Z5525 u106 106),Z1495,Z1495⟩,⟨Z2366,Z6672,Z2366,Z2366⟩,⟨Z3264,(R Z7690 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z742 79),(R Z4664 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1760 u106 106),(R (R Z5754 u36 36) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u20 Z2656 20),(R Z6860 u68 68),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3978,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1162 88),Z5112,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2025 u104 104),(R Z6076 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2979,Z7127,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4286 u86 86) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R Z5364 u86 86),Z1364,Z1364⟩,⟨Z2236,Z6480,Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R Z7471 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4494,(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1529,Z5551,Z1529,Z1529⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6732 u68 68),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3320,Z7724,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z761 15),Z4766,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1813,(R Z5780 u36 36),Z1813,Z1813⟩,⟨(R u49 Z2712 49),Z6900,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3641⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,⟨Z1236,(R Z5148 u36 36),Z1236,Z1236⟩,⟨Z2087,(R Z6144 u104 104),Z2087,Z2087⟩,⟨(R u63 Z3025 63),Z7163,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4334,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,(R Z5387 u86 86),Z1398,Z1398⟩,⟨Z2300,(R Z6544 u104 104),Z2300,Z2300⟩,⟨(R u126 (R u118 Z3214 118) 126),(R Z7615 u104 104),(R u126 (R u118 Z3214 118) 126),(R u126 (R u118 Z3214 118) 126)⟩⟩,⟨⟨Z671,Z4542,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5584,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6775 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,Z7762,Z3399,Z3399⟩⟩,⟨⟨Z917,Z4823,Z917,Z917⟩,⟨Z1874,Z5823,Z1874,Z1874⟩,⟨(R u118 Z2791 118),Z6981,(R u118 Z2791 118),(R u118 Z2791 118)⟩,Z3688⟩⟩,⟨⟨⟨Z261,Z4144,Z261,Z261⟩,⟨(R u18 Z1290 18),(R Z5172 u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2142,Z6282,Z2142,Z2142⟩,⟨Z3086,(R Z7346 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z486 76),Z4388,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1439 76),Z5429,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2341,Z6608,Z2341,Z2341⟩,⟨(R u127 Z3248 127),Z7651,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,Z4600,Z712,Z712⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5673 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6828 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3515,(R Z7823 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u20 Z980 20),Z4874,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1928,(R Z5968 u68 68),Z1928,Z1928⟩,⟨(R u127 Z2850 127),Z7023,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4881,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1937,(R Z5982 u68 68),Z1937,Z1937⟩,⟨(R (R Z2881 u24 24) u54 54),Z7056,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z270,Z4154,Z270,Z270⟩,⟨(R u18 Z1297 18),(R Z5313 u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2147,(R Z6324 u104 104),Z2147,Z2147⟩,⟨Z3094,(R Z7355 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u76 Z499 76),Z4404,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1469,Z5509,Z1469,Z1469⟩,⟨Z2347,Z6628,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7668 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z719,(R Z4624 u106 106),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5710 u36 36) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6835 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,Z7839,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z5082 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z1972 u104 104),(R Z6018 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2943 113),Z7108,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4262 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1326,(R Z5341 u86 86),Z1326,Z1326⟩,⟨Z2204,Z6440,Z2204,Z2204⟩,⟨Z3114,Z7431,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z594 76),Z4472,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1501,Z5536,Z1501,Z1501⟩,⟨(R (R Z2396 u106 106) u112 112),Z6690,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R Z7705 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4700,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1782,(R (R Z5761 u36 36) u106 106),Z1782,Z1782⟩,⟨Z2681,(R Z6870 u68 68),Z2681,Z2681⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),Z5127,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2033,Z6092,Z2033,Z2033⟩,⟨(R Z2990 u62 62),Z7136,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4296 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1375,(R Z5371 u86 86),Z1375,Z1375⟩,⟨Z2242,Z6500,Z2242,Z2242⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7574,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4508,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1538,(R Z5559 u106 106),Z1538,Z1538⟩,⟨(R u113 Z2525 113),(R Z6744 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3351,Z7745,Z3351,Z3351⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4792 u86 86) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1847,Z5793,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6935,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4040,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1262,(R Z5155 u36 36),Z1262,Z1262⟩,⟨Z2121,Z6160,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z7171,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4344 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R Z5395 u86 86),Z1407,Z1407⟩,⟨(R Z2316 u47 47),Z6560,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u126 (R u118 Z3221 118) 126),Z7629,(R u126 (R u118 Z3221 118) 126),(R u126 (R u118 Z3221 118) 126)⟩⟩,⟨⟨Z693,(R Z4560 u36 36),Z693,Z693⟩,⟨Z1629,(R (R Z5610 u36 36) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2543 49),(R Z6806 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,(R Z7797 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z961,Z4850,Z961,Z961⟩,⟨Z1896,(R Z5844 u106 106),Z1896,Z1896⟩,⟨(R u63 Z2814 63),Z6993,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3826,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1063,(R Z4887 u106 106),Z1063,Z1063⟩,⟨(R Z1948 u54 54),(R Z5990 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2885 u24 24) u54 54),Z7062,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z282,Z4160,Z282,Z282⟩,⟨(R u18 Z1302 18),(R (R Z5320 u86 86) u106 106),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2151,Z6340,Z2151,Z2151⟩,⟨Z3099,(R Z7378 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z525 15),Z4416,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1479,(R Z5514 u106 106),Z1479,Z1479⟩,⟨(R u48 Z2352 48),(R Z6642 u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3257 127),Z7675,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z723,Z4640,Z723,Z723⟩,⟨(R Z1734 u36 36),(R Z5718 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2632 113),(R Z6844 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1151 u24 24),Z5093,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1984,Z6032,Z1984,Z1984⟩,⟨(R u113 Z2953 113),Z7114,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4272 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1335 u82 82),(R Z5350 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2214 u47 47),Z6456,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3118,Z7440,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z604 76),Z4480,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1506,(R Z5542 u36 36),Z1506,Z1506⟩,⟨(R u48 Z2465 48),Z6708,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7713 u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4754,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R Z5766 u36 36),Z1797,Z1797⟩,⟨Z2694,(R Z6880 u68 68),Z2694,Z2694⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5133,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2040,Z6118,Z2040,Z2040⟩,⟨(R u126 Z3002 126),(R Z7154 u104 104),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4308 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1389,(R (R Z5376 u36 36) u86 86),Z1389,Z1389⟩,⟨(R u48 Z2254 48),Z6520,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3165 127),Z7584,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4520,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1547 u86 86),Z5564,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2529 113),(R Z6766 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R Z7751 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4814,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5800 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2743 113),Z6943,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,Z5160,Z1274,Z1274⟩,⟨(R Z2134 u106 106),Z6252,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),Z7321,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4364,Z459,Z459⟩,⟨(R u76 Z1423 76),(R Z5403 u86 86),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨(R u63 Z3232 63),(R Z7636 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z703,(R Z4572 u36 36),Z703,Z703⟩,⟨(R u88 Z1646 88),Z5650,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6818 u68 68),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3460,(R Z7802 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z965 u84 84),(R Z4860 u36 36),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1919,Z5882,Z1919,Z1919⟩,⟨(R u127 Z2834 127),(R Z7009 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),(R Z5074 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1957,(R Z5998 u68 68),Z1957,Z1957⟩,⟨(R u118 Z2896 118),Z7081,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨Z291,Z4170,Z291,Z291⟩,⟨Z1307,(R (R Z5330 u36 36) u86 86),Z1307,Z1307⟩,⟨Z2155,Z6406,Z2155,Z2155⟩,⟨Z3106,Z7387,Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4436,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1492,(R Z5522 u36 36),Z1492,Z1492⟩,⟨(R u48 Z2359 48),Z6660,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3261 127),Z7684,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4654 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1751,(R Z5733 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2636 113),(R Z6853 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1158 88),(R Z5105 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2015,Z6064,Z2015,Z2015⟩,⟨Z2961,Z7123,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z341 79),(R Z4280 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1340 u82 82),(R Z5358 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2224,Z6472,Z2224,Z2224⟩,⟨Z3124,Z7450,Z3124,Z3124⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4488 u106 106),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1514,(R Z5546 u36 36),Z1514,Z1514⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6720 u68 68),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3317,Z7719,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),(R Z4761 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R (R Z5772 u36 36) u106 106),Z1808,Z1808⟩,⟨(R Z2698 u84 84),Z6895,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3635⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4014,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5141 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2053 u36 36),Z6132,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3015 u106 106),Z7159,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4326,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5383 u86 86) u106 106),Z1394,Z1394⟩,⟨(R u76 Z2288 76),Z6532,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 (R u118 Z3211 118) 126),Z7607,(R u126 (R u118 Z3211 118) 126),(R u126 (R u118 Z3211 118) 126)⟩⟩,⟨⟨(R u79 Z659 79),Z4532,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5570 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6771 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,Z7758,Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4818,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5818 u106 106),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u118 Z2782 118),(R Z6975 u104 104),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3682⟩⟩,⟨⟨⟨Z244,Z4138,Z244,Z244⟩,⟨Z1286,Z5166,Z1286,Z1286⟩,⟨Z2139,Z6272,Z2139,Z2139⟩,⟨Z3073,Z7339,Z3073,Z3073⟩⟩,⟨⟨(R Z483 u12 12),Z4378,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1432 76),(R Z5421 u36 36),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2338,Z6592,Z2338,Z2338⟩,⟨(R u63 Z3238 63),Z7646,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,Z4590,Z708,Z708⟩,⟨Z1655,Z5661,Z1655,Z1655⟩,⟨(R u113 Z2570 113),(R Z6824 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,(R Z7819 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u20 (R u18 Z972 18) 20),Z4868,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1924,(R Z5958 u68 68),Z1924,Z1924⟩,⟨(R u127 Z2846 127),(R Z7018 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u18 Z1081 18),(R (R Z5078 u36 36) u86 86),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u118 Z1967 118),(R Z6008 u68 68),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u49 Z2920 49),Z7102,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z297 u86 86),Z4184,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1318,(R Z5334 u86 86),Z1318,Z1318⟩,⟨Z2159,(R Z6424 u104 104),Z2159,Z2159⟩,⟨Z3110,Z7411,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),Z4452,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,Z5527,Z1496,Z1496⟩,⟨(R Z2373 u62 62),Z6676,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3269 63),Z7692,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4668 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1761,(R Z5755 u36 36),Z1761,Z1761⟩,⟨(R u20 Z2662 20),(R (R Z6863 u68 68) u104 104),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3980,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1165 88),Z5113,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2027 u104 104),Z6080,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2980,Z7131,Z2980,Z2980⟩⟩,⟨⟨Z349,(R (R Z4288 u86 86) u106 106),Z349,Z349⟩,⟨Z1366,(R Z5365 u86 86),Z1366,Z1366⟩,⟨Z2237,Z6482,Z2237,Z2237⟩,⟨(R Z3149 u62 62),Z7475,(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4496,(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨(R u126 Z1530 126),(R Z5552 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u49 Z2509 49),(R Z6736 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,Z7726,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4785 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1814,(R Z5781 u36 36),Z1814,Z1814⟩,⟨(R u49 Z2717 49),Z6917,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4022 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1238,(R Z5149 u36 36),Z1238,Z1238⟩,⟨Z2095,Z6148,Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z7164,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4336,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1399 20),(R Z5388 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2301,Z6548,Z2301,Z2301⟩,⟨(R u126 (R u118 Z3217 118) 126),(R Z7617 u104 104),(R u126 (R u118 Z3217 118) 126),(R u126 (R u118 Z3217 118) 126)⟩⟩,⟨⟨Z688,Z4544,Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5598 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6776 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,Z7765,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z922 20),Z4824,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1879,Z5825,Z1879,Z1879⟩,⟨(R u126 (R u118 Z2793 118) 126),(R Z6985 u104 104),(R u126 (R u118 Z2793 118) 126),(R u126 (R u118 Z2793 118) 126)⟩,Z3690⟩⟩,⟨⟨⟨Z262,Z4146,Z262,Z262⟩,⟨Z1291,(R Z5173 u106 106),Z1291,Z1291⟩,⟨Z2143,Z6284,Z2143,Z2143⟩,⟨Z3087,Z7347,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z488 76),Z4390,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1442 u84 84),(R Z5464 u36 36),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2342,Z6612,Z2342,Z2342⟩,⟨(R u127 Z3249 127),Z7655,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,Z4604,Z714,Z714⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5680 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6830 u68 68),Z2594,Z2594⟩,⟨Z3521,(R Z7827 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u20 (R u18 Z984 18) 20),(R Z4876 u106 106),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1929,(R Z5970 u68 68),Z1929,Z1929⟩,⟨(R u127 Z2852 127),Z7026,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3771,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z4883 u106 106),Z1023,Z1023⟩,⟨Z1939,(R Z5984 u68 68),Z1939,Z1939⟩,⟨(R (R Z2882 u24 24) u54 54),Z7057,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z272,Z4155,Z272,Z272⟩,⟨Z1298,(R Z5316 u86 86),Z1298,Z1298⟩,⟨Z2148,Z6328,Z2148,Z2148⟩,⟨Z3095,Z7356,Z3095,Z3095⟩⟩,⟨⟨(R Z510 u106 106),Z4410,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1470,Z5510,Z1470,Z1470⟩,⟨Z2348,(R Z6632 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z7669 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,Z4628,Z720,Z720⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5714 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6836 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,Z7841,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z5083 u86 86),Z1129,Z1129⟩,⟨Z1977,(R Z6020 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z7110,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4266 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1327,(R (R Z5342 u36 36) u86 86),Z1327,Z1327⟩,⟨(R Z2210 u47 47),Z6446,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3115,Z7433,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z595 76),(R Z4474 u36 36),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1502,Z5537,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6692,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7708,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4704,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,(R Z5762 u36 36),Z1783,Z1783⟩,⟨Z2684,(R Z6873 u68 68),Z2684,Z2684⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1217 88),(R Z5128 u36 36),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2034,Z6100,Z2034,Z2034⟩,⟨(R Z2991 u62 62),Z7139,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4302 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1376,(R (R Z5373 u36 36) u86 86),Z1376,Z1376⟩,⟨(R u48 Z2243 48),Z6504,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3162 127),Z7577,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4514 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1539 126),Z5560,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u113 Z2526 113),(R Z6745 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3352,(R Z7748 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z786 79),(R Z4796 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1852,(R Z5796 u106 106),Z1852,Z1852⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6939 u104 104),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1265,Z5157,Z1265,Z1265⟩,⟨(R Z2130 u106 106),Z6166,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),Z7296,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4348,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1409 20),(R (R Z5397 u86 86) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2317 u47 47),Z6568,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u126 Z3222 126),Z7631,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z694,(R (R Z4562 u36 36) u106 106),Z694,Z694⟩,⟨(R Z1630 u24 24),(R Z5615 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6813 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3455,(R Z7798 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z962,Z4851,Z962,Z962⟩,⟨Z1899,(R Z5845 u106 106),Z1899,Z1899⟩,⟨(R u63 Z2815 63),(R Z6994 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1064,Z4891,Z1064,Z1064⟩,⟨(R Z1950 u54 54),(R Z5992 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2886 118),Z7067,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z284,(R Z4162 u106 106),Z284,Z284⟩,⟨(R u18 Z1303 18),(R Z5327 u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2152,Z6348,Z2152,Z2152⟩,⟨Z3100,(R Z7379 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z530 15),Z4422,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1481,Z5518,Z1481,Z1481⟩,⟨Z2353,(R Z6644 u104 104),Z2353,Z2353⟩,⟨(R u127 Z3258 127),Z7677,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4642,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1735 u36 36),Z5720,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6845 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3871,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1153 u24 24),(R Z5095 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1990,Z6052,Z1990,Z1990⟩,⟨(R u113 Z2955 113),Z7115,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4274 u36 36) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1336 u82 82),(R Z5352 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2217,Z6460,Z2217,Z2217⟩,⟨Z3119,Z7441,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z607 76),Z4482,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1508,(R Z5543 u36 36),Z1508,Z1508⟩,⟨(R u48 Z2468 48),(R Z6715 u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨(R u127 Z3295 127),(R Z7714 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4758 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,(R (R Z5768 u36 36) u106 106),Z1798,Z1798⟩,⟨(R Z2695 u84 84),(R Z6882 u68 68),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5136,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u48 Z2044 48),Z6120,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u126 Z3004 126),(R Z7155 u104 104),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4314,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1390,(R (R Z5379 u36 36) u86 86),Z1390,Z1390⟩,⟨Z2276,Z6522,Z2276,Z2276⟩,⟨(R u127 Z3166 127),Z7585,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4522,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5566 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6767 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z7754,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z792 79),Z4815,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1867 u68 68) u104 104),Z5804,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2744 113),Z6959,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4132,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1282,Z5162,Z1282,Z1282⟩,⟨Z2135,Z6256,Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z7331,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z466,Z4370,Z466,Z466⟩,⟨(R u76 Z1426 76),(R Z5406 u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2327,Z6584,Z2327,Z2327⟩,⟨(R u63 Z3233 63),Z7640,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,(R Z4580 u36 36),Z704,Z704⟩,⟨(R u88 Z1647 88),(R Z5653 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6819 u68 68),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3465,Z7804,Z3465,Z3465⟩⟩,⟨⟨(R Z966 u84 84),(R Z4863 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,Z5922,Z1920,Z1920⟩,⟨(R u127 Z2837 127),Z7011,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R Z5075 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u118 Z1958 118),(R Z6000 u68 68),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z7095,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R Z294 u86 86),Z4172,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1308 18),(R Z5331 u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2156,Z6408,Z2156,Z2156⟩,⟨Z3107,Z7388,Z3107,Z3107⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4440,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1493,Z5523,Z1493,Z1493⟩,⟨(R u48 Z2361 48),Z6662,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3262 127),Z7686,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4656 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1754,Z5750,Z1754,Z1754⟩,⟨Z2645,(R (R Z6856 u68 68) u104 104),Z2645,Z2645⟩,Z3577⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3882,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1159 88),Z5106,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2016,Z6072,Z2016,Z2016⟩,⟨Z2965,Z7124,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R Z4282 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5361 u86 86),Z1341,Z1341⟩,⟨Z2230,Z6474,Z2230,Z2230⟩,⟨(R u63 Z3136 63),(R Z7469 u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z614 76),Z4490,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1517,(R Z5548 u36 36),Z1517,Z1517⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6724 u68 68) u104 104),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3318,Z7722,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z757 79),Z4763,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,(R Z5774 u36 36),Z1809,Z1809⟩,⟨(R Z2699 u84 84),Z6896,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3637⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4016,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5143,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨Z3018,Z7160,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4328,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,(R Z5384 u86 86),Z1395,Z1395⟩,⟨(R (R Z2289 u106 106) u112 112),Z6536,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u126 (R u118 Z3212 118) 126),(R Z7613 u104 104),(R u126 (R u118 Z3212 118) 126),(R u126 (R u118 Z3212 118) 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4534,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5575,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6772 u68 68) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7759,Z3395,Z3395⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z4819 u106 106),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨Z1871,(R Z5820 u106 106),Z1871,Z1871⟩,⟨(R u126 (R u118 Z2787 118) 126),Z6978,(R u126 (R u118 Z2787 118) 126),(R u126 (R u118 Z2787 118) 126)⟩,Z3684⟩⟩,⟨⟨⟨Z247,Z4140,Z247,Z247⟩,⟨Z1287,Z5167,Z1287,Z1287⟩,⟨Z2140,Z6276,Z2140,Z2140⟩,⟨Z3082,Z7340,Z3082,Z3082⟩⟩,⟨⟨Z484,Z4380,Z484,Z484⟩,⟨Z1433,Z5422,Z1433,Z1433⟩,⟨Z2339,Z6600,Z2339,Z2339⟩,⟨(R u63 Z3241 63),Z7648,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,Z4592,Z710,Z710⟩,⟨Z1659,(R Z5663 u36 36),Z1659,Z1659⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6825 u68 68),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3495,(R Z7820 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R Z4869 u106 106),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1925,(R Z5960 u68 68),Z1925,Z1925⟩,⟨(R u127 Z2847 127),(R Z7019 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 Z1082 18),(R Z5079 u86 86),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1968,(R Z6012 u68 68),Z1968,Z1968⟩,⟨(R u49 Z2921 49),Z7104,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4254 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1320,(R Z5335 u86 86),Z1320,Z1320⟩,⟨Z2191,Z6428,Z2191,Z2191⟩,⟨Z3111,Z7418,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z555 79),Z4460,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,Z5530,Z1497,Z1497⟩,⟨(R u126 Z2382 126),Z6678,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7693,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),(R Z5756 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2665 20),(R (R Z6864 u68 68) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z3986 u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1167,Z5115,Z1167,Z1167⟩,⟨(R Z2028 u104 104),Z6084,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2981,Z7132,Z2981,Z2981⟩⟩,⟨⟨Z353,(R Z4290 u86 86),Z353,Z353⟩,⟨Z1369,(R (R Z5366 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2238,Z6484,Z2238,Z2238⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7479,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z618,Z4502,Z618,Z618⟩,⟨Z1532,Z5554,Z1532,Z1532⟩,⟨(R u49 Z2510 49),(R Z6737 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,Z7729,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4789 u36 36) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,(R Z5786 u36 36),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z6921,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4024 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1259 u17 17),(R (R Z5150 u36 36) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2096,Z6152,Z2096,Z2096⟩,⟨(R u127 Z3045 127),Z7166,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4338,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R (R Z5390 u86 86) u106 106),Z1401,Z1401⟩,⟨Z2302,Z6552,Z2302,Z2302⟩,⟨(R u126 (R u118 Z3218 118) 126),Z7618,(R u126 (R u118 Z3218 118) 126),(R u126 (R u118 Z3218 118) 126)⟩⟩,⟨⟨Z689,Z4548,Z689,Z689⟩,⟨Z1606,Z5605,Z1606,Z1606⟩,⟨(R u113 Z2538 113),(R Z6778 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3417,Z7767,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z925 20),Z4827,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1885,Z5835,Z1885,Z1885⟩,⟨(R u126 (R u118 Z2796 118) 126),Z6987,(R u126 (R u118 Z2796 118) 126),(R u126 (R u118 Z2796 118) 126)⟩,Z3697⟩⟩,⟨⟨⟨Z263,Z4148,Z263,Z263⟩,⟨(R u18 Z1293 18),(R Z5175 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2144,Z6292,Z2144,Z2144⟩,⟨Z3091,Z7348,Z3091,Z3091⟩⟩,⟨⟨Z491,Z4392,Z491,Z491⟩,⟨Z1447,(R Z5465 u36 36),Z1447,Z1447⟩,⟨Z2343,Z6616,Z2343,Z2343⟩,⟨(R u127 Z3250 127),Z7657,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,Z4612,Z715,Z715⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5688 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6831 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3528,(R Z7829 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u20 (R u18 Z985 18) 20),Z4877,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1931,(R Z5972 u68 68),Z1931,Z1931⟩,⟨Z2855,Z7027,Z2855,Z2855⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30673 ok30673)
