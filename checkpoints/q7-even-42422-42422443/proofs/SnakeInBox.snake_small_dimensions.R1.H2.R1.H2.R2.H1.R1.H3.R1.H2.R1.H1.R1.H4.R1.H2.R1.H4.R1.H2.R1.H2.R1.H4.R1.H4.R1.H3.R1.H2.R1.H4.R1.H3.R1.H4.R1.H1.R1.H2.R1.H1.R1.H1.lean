import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s37681 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 990896932522786854) (lf 90117)) (node (lf 121506572230805) (lf 963859940924637212) (lf 7453232280287582666764) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 9298167898639304491024) (lf 8707908158857985982556) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 1117004869988712502) (lf 6778560549) (lf 6778560549))) (node (node (lf 2751602697) (lf 3326259) (lf 945863686705791044) (lf 2751602697)) (node (lf 1315106069458231330) (lf 113262785364046) (lf 909808493555843092) (lf 1315106069458231330)) (node (lf 121509793849541) (lf 8043744270026546003992) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 123158993436768) (lf 15906726093) (lf 15906726093))) (node (node (lf 13892968591) (lf 3490145) (lf 1099005865245966440) (lf 13892968591)) (node (lf 16040452263) (lf 123158994116704) (lf 1099008059235991588) (lf 16040452263)) (node (lf 1810629) (lf 981870488190664732) (lf 1810629) (lf 1810629)) (node (lf 8121147495) (lf 1004410478170505224) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268893319) (lf 878287698908119056) (lf 8560090965708674318344) (lf 10268893319)) (node (lf 35737953558553) (lf 9150287701274697891856) (lf 7453367409167124955186) (lf 35737953558553)) (node (lf 139103053766861) (lf 7084387489496965791790) (lf 139103053766861) (lf 139103053766861)) (node (lf 68727329366077) (lf 1004411578487455764) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1204363) (lf 3457297) (lf 1044940128319766570) (lf 1204363)) (node (lf 188431) (lf 107214597963816) (lf 7305793435686459179020) (lf 188431)) (node (lf 1728707) (lf 98966247374872) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 963882482926272570) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 3506497) (lf 945864779774967878) (lf 5033287691)) (node (lf 127005875364007) (lf 112163273752630) (lf 8560280123490093989908) (lf 127005875364007)) (node (lf 1695823) (lf 927827290380107804) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 1117005965339525198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570224147) (lf 3408241) (lf 666607514057605128) (lf 5570224147)) (node (lf 102816619602099) (lf 981902379597906006) (lf 828753594928267302) (lf 102816619602099)) (node (lf 12618104422856248573974) (lf 119858847760424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 1062924286098661384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598984) (lf 963877532305375248) (lf 1098953083654209544) (lf 10330428900450345598984)) (node (lf 106115288703129) (lf 9150368766067990708240) (lf 8117477220718175928376) (lf 106115288703129)) (node (lf 778331) (lf 1008906384169500726) (lf 778331) (lf 778331)) (node (lf 1153060609606910172) (lf 105014500835364) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 1004410481391730744) (lf 4630814725)) (node (lf 8191210140627507527822) (lf 136352529055784) (lf 828743699055018004) (lf 8191210140627507527822)) (node (lf 963883583311200390) (lf 1008905282778824728) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161833) (lf 1008918479602712640) (lf 7584161833) (lf 7584161833))) (node (node (lf 1206980094371930122) (lf 3490127) (lf 1004423676739420234) (lf 1206980094371930122)) (node (lf 57728185999369) (lf 927848738104918074) (lf 93462515236900) (lf 57728185999369)) (node (lf 925775) (lf 1116991674104348700) (lf 925775) (lf 925775)) (node (lf 16577880275) (lf 1135030259722092640) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496389) (lf 3506553) (lf 801715503818375176) (lf 15944596496389)) (node (lf 101167217918100) (lf 1117015865977405536) (lf 8707745999584586399782) (lf 101167217918100)) (node (lf 1794139) (lf 1135009369000722472) (lf 1794139) (lf 1794139)) (node (lf 16712130745) (lf 105012756185100) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 107214464548888) (lf 9002920909869565952008) (lf 3959660571)) (node (lf 67623924949035) (lf 918836588229115920) (lf 1062964968028782652) (lf 67623924949035)) (node (lf 942181) (lf 117661435854934) (lf 942181) (lf 942181)) (node (lf 2056431) (lf 111063492804644) (lf 2056431) (lf 2056431)))) (node (node (node (lf 79187223900077411688054791) (lf 3424553) (lf 122608700391484) (lf 79187223900077411688054791)) (node (lf 10805780625) (lf 981891932828155950) (lf 765693304540315668) (lf 10805780625)) (node (lf 12175328519692063694914) (lf 8265006119719660945432) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1135012667536048192) (lf 16846266603) (lf 16846266603))) (node (node (lf 7526974222789667537028) (lf 3391835) (lf 1062964968028889170) (lf 7526974222789667537028)) (node (lf 1941675) (lf 981890282822516800) (lf 134148203708452) (lf 1941675)) (node (lf 102158438020456222074355730) (lf 927853683893977116) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712114419) (lf 1004384089891045384) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147957909) (lf 3539327) (lf 7453232278088559411208) (lf 12147957909)) (node (lf 93696104730989123407855654) (lf 7895891089861657165840) (lf 8117396148228301717546) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 1135020364117164072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599027) (lf 1044957718492545036) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 89620666974236) (lf 8117234002149041668108) (lf 15944730714125)) (node (lf 68723839311901) (lf 1135019265948090384) (lf 9003056050843736145988) (lf 68723839311901)) (node (lf 1925315) (lf 1135030263480287328) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 134155384815652) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 1062954526560845862) (lf 155655)) (node (lf 121506840682637) (lf 981891931620196380) (lf 765688906493804556) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 702645107438092312) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443613413) (lf 8265105215404137693238) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432581) (lf 3506487) (lf 990899676537126980) (lf 84122371432581)) (node (lf 1368103) (lf 119859855130714) (lf 1062930883168141332) (lf 1368103)) (node (lf 121509793849485) (lf 9150566928849641881624) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980484301) (lf 138552156323952) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956877) (lf 3228003) (lf 1099008066416705644) (lf 9731956877)) (node (lf 1581231) (lf 136353133650040) (lf 7748398214159633039398) (lf 1581231)) (node (lf 1613973) (lf 9298167905236374257692) (lf 1613973) (lf 1613973)) (node (lf 7986798679) (lf 1004413776705437704) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159239) (lf 878297594512916496) (lf 7453313342881852227592) (lf 12282159239)) (node (lf 66524279136281) (lf 819734300642836496) (lf 891813885987225656) (lf 66524279136281)) (node (lf 16980386013) (lf 8265006131814288850990) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 945837291984273428) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597587) (lf 3277077) (lf 860288695843356722) (lf 1597587)) (node (lf 1319063) (lf 13691543592) (lf 8707745985290935238668) (lf 1319063)) (node (lf 13758931077) (lf 112160386908184) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 1135019268766662714) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 3227973) (lf 1044943978019749958) (lf 11476770955)) (node (lf 1035923583015338118) (lf 1008913531129298998) (lf 9003074038853966594068) (lf 1035923583015338118)) (node (lf 61028197556295) (lf 1116978477548240924) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 981902374027870294) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3539313) (lf 6789068426640514777096) (lf 10134659219)) (node (lf 133603213615283) (lf 1135024764781297750) (lf 8560118003799113007142) (lf 133603213615283)) (node (lf 9076798001593970114710) (lf 837769590141796392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 1099000913752653832) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893321) (lf 1008913528579162128) (lf 8117450172732132589576) (lf 10268893321)) (node (lf 864792845495992472) (lf 927840488949137424) (lf 8707908139066776682552) (lf 864792845495992472)) (node (lf 1827035) (lf 864793395116638266) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 105015306240036) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 945860937456959544) (lf 10000375941)) (node (lf 4362346525) (lf 107214464729134) (lf 990873288056274964) (lf 4362346525)) (node (lf 581701) (lf 7084369463003828371480) (lf 581701) (lf 581701)) (node (lf 15638249700) (lf 7896134310629814681664) (lf 15638249700) (lf 15638249700))) (node (node (lf 9731940491) (lf 3162451) (lf 1062960575552520266) (lf 9731940491)) (node (lf 32438747488267) (lf 1008908582051905594) (lf 882806686598234148) (lf 32438747488267)) (node (lf 7583948817) (lf 8264961085922410414108) (lf 7583948817) (lf 7583948817)) (node (lf 16309182643) (lf 105012756471820) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243006692703223812) (lf 3375485) (lf 891787497707962376) (lf 1243006692703223812)) (node (lf 134152566751380) (lf 136352529055856) (lf 8560199068592405823526) (lf 134152566751380)) (node (lf 104576584825608357357895706) (lf 105560632983592) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114361) (lf 1004410478438940684) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107389979) (lf 864780748853870616) (lf 9002956938666584981512) (lf 6107389979)) (node (lf 102816351084699) (lf 918839886764048400) (lf 1098999263142838332) (lf 102816351084699)) (node (lf 942187) (lf 136353133527160) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 115455096930340) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355786375) (lf 3260715) (lf 120959097602108) (lf 13355786375)) (node (lf 15100813457) (lf 1116988376039227438) (lf 8117369114535909539860) (lf 15100813457)) (node (lf 99740291233317385788735498) (lf 927853683625541656) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 1008919579919646798) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239499) (lf 3539291) (lf 1099000918718709842) (lf 3154239499)) (node (lf 1433647) (lf 105564055928896) (lf 1062957271447273508) (lf 1433647)) (node (lf 16309182611) (lf 112160655933468) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 122604673597448) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925125) (lf 10939293736) (lf 8707610875103090622472) (lf 12147925125)) (node (lf 101717107957911) (lf 9150269686876188377104) (lf 990885382684377130) (lf 101717107957911)) (node (lf 68725718605853) (lf 1117012562409111592) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 1099000914021089292) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143888187405) (lf 98966986522652) (lf 747674506507878412) (lf 18143888187405)) (node (lf 1423205656265465884) (lf 927820695592353808) (lf 9003056051943247773766) (lf 1423205656265465884)) (node (lf 1597603) (lf 7084387493895012302902) (lf 1597603) (lf 1597603)) (node (lf 8657838145) (lf 1004400584578973734) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1004403883382341674) (lf 1138821)) (node (lf 990879889489084564) (lf 107212853608476) (lf 7231952416195958210572) (lf 990879889489084564)) (node (lf 1597507) (lf 7084252369413516525592) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1116992771199991862) (lf 1892455) (lf 1892455))) (node (node (lf 83572078723204) (lf 3391803) (lf 1044957722250641476) (lf 83572078723204)) (node (lf 56628540153895) (lf 13087703152) (lf 9002893894868871446548) (lf 56628540153895)) (node (lf 130305886822541) (lf 9298167903037351002136) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 963883577471844430) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 3539303) (lf 6789032397843495747592) (lf 10805715085)) (node (lf 12886327440) (lf 1008919577168183374) (lf 9002776811174164250662) (lf 12886327440)) (node (lf 16443482261) (lf 98967723819048) (lf 16443482261) (lf 16443482261)) (node (lf 16712130791) (lf 990866690986729480) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 878301992559493136) (lf 8707691939896383438856) (lf 1253401)) (node (lf 66524279021593) (lf 927820693310341136) (lf 1098979471933276216) (lf 66524279021593)) (node (lf 139103322218653) (lf 8265105211006091182126) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245805) (lf 1004423673115541524) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 1004411580500721714) (lf 1409359877)) (node (lf 1269911) (lf 117660831105064) (lf 8707809035685718540300) (lf 1269911)) (node (lf 5839118407) (lf 1116976278524985368) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 8265123232001670463546) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3162439) (lf 1062972120894373958) (lf 11476885643)) (node (lf 22542605918217) (lf 1116999922186387510) (lf 882796790993436708) (lf 22542605918217)) (node (lf 131405532717255) (lf 819754098697355292) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986896979) (lf 1117010363386036310) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 3309941) (lf 7453151213295266594824) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 119857707090010) (lf 909818389160493094) (lf 8929061901273753084066)) (node (lf 16711950551) (lf 1008906378532012072) (lf 16711950551) (lf 16711950551)) (node (lf 113643749955258445950943288) (lf 105012755988492) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715094446217) (lf 1116999919636250640) (lf 7453376393276635529224) (lf 101715094446217)) (node (lf 1116998273120780440) (lf 1116991673299042320) (lf 1044942872669356092) (lf 1116998273120780440)) (node (lf 8657838173) (lf 1135009372759359546) (lf 8657838173) (lf 8657838173)) (node (lf 909407) (lf 12818284580) (lf 909407) (lf 909407)))) (node (node (node (lf 1105927) (lf 3260709) (lf 990893079467360312) (lf 1105927)) (node (lf 6509830169) (lf 878304193596047406) (lf 6789149498030877360148) (lf 6509830169)) (node (lf 581641) (lf 9150404799263056248856) (lf 581641) (lf 581641)) (node (lf 1925227) (lf 9298086860234290741312) (lf 1925227) (lf 1925227))) (node (node (lf 9731940485) (lf 3293523) (lf 1099000918181838922) (lf 9731940485)) (node (lf 10994736874783047434250) (lf 1116999922454822970) (lf 1062950674377408548) (lf 10994736874783047434250)) (node (lf 7584096273) (lf 837755300114546716) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867109) (lf 127558314950719) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876947) (lf 3506557) (lf 1044909887320260616) (lf 10268876947)) (node (lf 31339772796951) (lf 1135043458626453624) (lf 8560280133385698639910) (lf 31339772796951)) (node (lf 121510733373595) (lf 117661435084840) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712016057) (lf 945832893937762316) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698127515) (lf 981891931351760920) (lf 8707908112678497615880) (lf 14698127515)) (node (lf 855786745484361882) (lf 864770300809052176) (lf 7748524331441874059332) (lf 855786745484361882)) (node (lf 1990885) (lf 1117005969366122574) (lf 1990885) (lf 1990885)) (node (lf 1827007) (lf 122610311200804) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 129757338239036) (lf 13355901063)) (node (lf 303139) (lf 100067639058486) (lf 7453313349478921994260) (lf 303139)) (node (lf 129207314784459) (lf 112160387498008) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941613) (lf 981902380201885782) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3277149) (lf 1062970471157170268) (lf 5301985295)) (node (lf 61026049777679) (lf 1135014321366990912) (lf 1044946171204288548) (lf 61026049777679)) (node (lf 1728709) (lf 8265069172313467502620) (lf 1728709) (lf 1728709)) (node (lf 16712114405) (lf 860280996443275272) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910023) (lf 13691805731) (lf 7231889363602151653384) (lf 1677910023)) (node (lf 135801968418983) (lf 6862891436130552741904) (lf 7748515309948968140842) (lf 135801968418983)) (node (lf 1567320846489067548) (lf 136347495825448) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846119099) (lf 860278798225293332) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 837759151358033948) (lf 990868890009763852) (lf 51129237020685)) (node (lf 516151) (lf 8265105194513416765456) (lf 8707854105766852788298) (lf 516151)) (node (lf 7852597349) (lf 9297996782744185028662) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 882810541465698342) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 1004410480452206634) (lf 1138823)) (node (lf 270359) (lf 95668450738216) (lf 882782497342455820) (lf 270359)) (node (lf 680003) (lf 8264843990133075312664) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 8265006138411358617658) (lf 7047274535) (lf 7047274535))) (node (node (lf 1812045835) (lf 3375425) (lf 1098986074036666436) (lf 1812045835)) (node (lf 88859811084653856798556166) (lf 878304194132918326) (lf 8117477200926966628372) (lf 88859811084653856798556166)) (node (lf 1062962225558880396) (lf 819740897712603164) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943823) (lf 9298140911126400680014) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3309933) (lf 8117197971152999383048) (lf 1543675923)) (node (lf 11289668611578869858322) (lf 1117005970372755534) (lf 8117369124431514189862) (lf 11289668611578869858322)) (node (lf 65426781003847) (lf 102266661453864) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577880247) (lf 1044940126038065160) (lf 16577880247) (lf 16577880247))) (node (node (lf 84626873552489231146975240) (lf 112161125957648) (lf 909801896486076424) (lf 84626873552489231146975240)) (node (lf 136901614297269) (lf 1116971880478474256) (lf 8707746009480191049784) (lf 136901614297269)) (node (lf 139103053652125) (lf 837769598329110582) (lf 139103053652125) (lf 139103053652125)) (node (lf 139104664527069) (lf 1062930883168428052) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 1099000916571226162) (lf 2483134469)) (node (lf 1237135) (lf 123158389325864) (lf 8707908114877520871436) (lf 1237135)) (node (lf 127008023109831) (lf 783709905562746904) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274537) (lf 1135009369001164858) (lf 7047274537) (lf 7047274537))) (node (node (lf 1155085) (lf 3244363) (lf 945866978798223434) (lf 1155085)) (node (lf 57727112241161) (lf 878307492936286266) (lf 990883183660941348) (lf 57727112241161)) (node (lf 1071978770998050958) (lf 927840489754443804) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 9298167939321234718810) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 3408249) (lf 8707529810309797806088) (lf 14161436819)) (node (lf 101716973740181) (lf 1135026965952036954) (lf 1062940778772791334) (lf 101716973740181)) (node (lf 1843353) (lf 864793387331960872) (lf 1843353) (lf 1843353)) (node (lf 13872528070710125199416) (lf 1004393985764278284) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416458905) (lf 878287699444989976) (lf 9002902895471056437256) (lf 12416458905)) (node (lf 67624059232307) (lf 819734304535265296) (lf 990902974870536252) (lf 67624059232307)) (node (lf 15101304993) (lf 1008911881727639616) (lf 15101304993) (lf 15101304993)) (node (lf 2105583) (lf 122608700391460) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 1098983324787834936) (lf 2617368583)) (node (lf 10805813401) (lf 112163273687086) (lf 8560036929110215540756) (lf 10805813401)) (node (lf 7046995977) (lf 8264979098121896673304) (lf 7046995977) (lf 7046995977)) (node (lf 7449960491) (lf 1008911877164236864) (lf 7449960491) (lf 7449960491))) (node (node (lf 10537246853) (lf 3424599) (lf 1044950575089516626) (lf 10537246853)) (node (lf 12550758539) (lf 112163273834560) (lf 115454224334884) (lf 12550758539)) (node (lf 12470512453668972421186) (lf 7896071240443822080028) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675405039932162148) (lf 1004379691844468744) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 99516339658901) (lf 3408255) (lf 6567788562548890320904) (lf 99516339658901)) (node (lf 30239992635415) (lf 6715299469142098378768) (lf 9003056034351061729318) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 138552156323880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 990868890211549196) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 107212585173016) (lf 6124985642184786214924) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 963882480107700240) (lf 8560199085085080240196) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1008926175378800730) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 129749620613156) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1677795335) (lf 3195187) (lf 1004411581708681284) (lf 1677795335)) (node (lf 1368227) (lf 105565197197376) (lf 8707691946493453205524) (lf 1368227)) (node (lf 8043708269824413548682) (lf 8265069170114444247064) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441600868458) (lf 1135024767532761174) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13892722831) (lf 3375457) (lf 1099000919389798492) (lf 13892722831)) (node (lf 11745452199) (lf 117661435977814) (lf 1044956066809085988) (lf 11745452199)) (node (lf 16443482323) (lf 8265105201110486532124) (lf 16443482323) (lf 16443482323)) (node (lf 16980549813) (lf 105012487749640) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838659603) (lf 123156241842243) (lf 8707628889501600137224) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 7895909104260166680592) (lf 828760191998033970) (lf 9076653869361651826838)) (node (lf 123709890977949) (lf 1008905284255219758) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019261) (lf 122605479100436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 85837127537679366701088780) (lf 112161126055964) (lf 6567788564747913576460) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 981863891120898064) (lf 9003002015344788996178) (lf 1564855)) (node (lf 7315693637) (lf 9150449851752004452406) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 909832139229970470) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 1004423674323501094) (lf 155653)) (node (lf 121506572230797) (lf 963877533110681628) (lf 8117315066942334484492) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 1116971880479064080) (lf 9003056064037875679324) (lf 11806492703664705601592)) (node (lf 15906709733) (lf 8265069186607118663734) (lf 15906709733) (lf 15906709733))) (node (node (lf 2751668233) (lf 3359031) (lf 945863680263340100) (lf 2751668233)) (node (lf 10773348921001831055364) (lf 117659825102934) (lf 945837291111677972) (lf 10773348921001831055364)) (node (lf 130305886871749) (lf 8265105198911463276568) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 1117015866581385312) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 3514795) (lf 1099005860212703327) (lf 1187857)) (node (lf 96218744414351) (lf 13691543664) (lf 765703200144965670) (lf 96218744414351)) (node (lf 2007261) (lf 9150566931048665137180) (lf 2007261) (lf 2007261)) (node (lf 8121147479) (lf 891817738707189768) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 89619861667856) (lf 828737102253850632) (lf 12282175639)) (node (lf 66524816023607) (lf 9297861653864642740240) (lf 8707746006181656166450) (lf 66524816023607)) (node (lf 121510733389981) (lf 918836590242381870) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727329235005) (lf 909832138022010900) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1335435) (lf 3490065) (lf 1044957720505810986) (lf 1335435)) (node (lf 778263) (lf 102265520603176) (lf 7453367388276404027404) (lf 778263)) (node (lf 1613893) (lf 819738698689347608) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1008918479200059450) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 3522881) (lf 1004418178912763974) (lf 5033517067)) (node (lf 127005338427527) (lf 981884785264377910) (lf 8707854076080038838292) (lf 127005338427527)) (node (lf 5302214727) (lf 963856087935942684) (lf 5302214727) (lf 5302214727)) (node (lf 70926084186217) (lf 1135020364117442638) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3422773267) (lf 3441009) (lf 6124985639985762959368) (lf 3422773267)) (node (lf 100617462112403) (lf 1008923975214694486) (lf 7231952430489609371686) (lf 100617462112403)) (node (lf 14430134471) (lf 123157382692904) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 1062972116733624328) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345582600) (lf 981874338628845584) (lf 7305793433487435923464) (lf 10330428900450345582600)) (node (lf 136902151184565) (lf 9297942718657935556624) (lf 8560280143281303289912) (lf 136902151184565)) (node (lf 778327) (lf 100067638640694) (lf 778327) (lf 778327)) (node (lf 1139548161054703836) (lf 122606686879780) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 891817741928415288) (lf 9463472261)) (node (lf 1318945) (lf 138549404860456) (lf 81367887282196) (lf 1318945)) (node (lf 1035941177349128326) (lf 98966247964696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032745) (lf 112163071852608) (lf 8121032745) (lf 8121032745))) (node (node (lf 1206980094170578948) (lf 3211601) (lf 1044946177043005514) (lf 1206980094170578948)) (node (lf 10920940896786378440712) (lf 963877535123947578) (lf 1044928579017981988) (lf 10920940896786378440712)) (node (lf 647185) (lf 1135006072613863452) (lf 647185) (lf 647185)) (node (lf 16577880243) (lf 9298276029010826690656) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182728842672787832836) (lf 3539321) (lf 828737101985251336) (lf 10182728842672787832836)) (node (lf 134152768102578) (lf 1135030262339436640) (lf 8560181054193896308774) (lf 134152768102578)) (node (lf 51133398278219) (lf 112163071459368) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018101) (lf 76972189777932) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 819744752580083736) (lf 8117513223126915891208) (lf 6107144219)) (node (lf 67623924883483) (lf 7896044212248988041232) (lf 1098993765584617532) (lf 67623924883483)) (node (lf 827459) (lf 119860459110490) (lf 827459) (lf 827459)) (node (lf 2056415) (lf 111057050353700) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9597689991) (lf 3506473) (lf 122608834625596) (lf 9597689991)) (node (lf 12953329817) (lf 1008901984982138926) (lf 8117333085738890510356) (lf 12953329817)) (node (lf 12175256455500754599946) (lf 864774698855563288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 9298276011418640646208) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3440987) (lf 1062972121699680338) (lf 1171471)) (node (lf 15906201741) (lf 981891934036115520) (lf 891820483057057828) (lf 15906201741)) (node (lf 14698602707) (lf 963882480913006620) (lf 14698602707) (lf 14698602707)) (node (lf 136905641320629) (lf 74771018842120) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516339626117) (lf 89619861889040) (lf 7748380183268449107976) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 8043465042451602014224) (lf 8560118005998136262698) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 117655261069352) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 1062926485121916940) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537051025429) (lf 107212853018652) (lf 8559955859918876213260) (lf 33537051025429)) (node (lf 1423172670715281436) (lf 7896134284241535614992) (lf 9003074065242245660740) (lf 1423172670715281436)) (node (lf 1925283) (lf 136351522422896) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 860280998456541222) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155659) (lf 3408135) (lf 1062972118746890278) (lf 155659)) (node (lf 121506572181645) (lf 1008895937198424092) (lf 801717703512834060) (lf 121506572181645)) (node (lf 12953526433) (lf 810733705034432536) (lf 12953526433) (lf 12953526433)) (node (lf 15906676933) (lf 8265123229802647207990) (lf 15906676933) (lf 15906676933))) (node (node (lf 684626317392527492) (lf 3522871) (lf 1004423676336767044) (lf 684626317392527492)) (node (lf 30239724216359) (lf 123157383241824) (lf 7748515297854340235284) (lf 30239724216359)) (node (lf 130305886871693) (lf 9298140881439586730008) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598604) (lf 1135043459230433400) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731956873) (lf 3260771) (lf 5460866824533992112136) (lf 9731956873)) (node (lf 1433745) (lf 138552156643452) (lf 8117333095634495160358) (lf 1433745)) (node (lf 2007189) (lf 1116978477548830748) (lf 2007189) (lf 2007189)) (node (lf 7986798647) (lf 945860934235734024) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 98966986424336) (lf 7748461248061741924360) (lf 14429642887)) (node (lf 35737953443865) (lf 837748699420753936) (lf 990893079265771576) (lf 35737953443865)) (node (lf 15101304989) (lf 864786793483468846) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 1004418175557320724) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 1004403883919212594) (lf 7158066364012550996100)) (node (lf 1319055) (lf 113260637044776) (lf 8117477196528920117260) (lf 1319055)) (node (lf 15369543813) (lf 927825091356852248) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 7896134307331279798330) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3260741) (lf 1044943972181205062) (lf 13624254603)) (node (lf 1035927981061849222) (lf 100066497790006) (lf 765703198936973348) (lf 1035927981061849222)) (node (lf 43435743043599) (lf 1134992876326158364) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 9150566962934502342742) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403094675) (lf 3178869) (lf 666607515668217864) (lf 10403094675)) (node (lf 102816619585683) (lf 1135024766928781398) (lf 8707691956389057855526) (lf 102816619585683)) (node (lf 1843415) (lf 864791188308672552) (lf 1843415) (lf 1843415)) (node (lf 66528306077753) (lf 860268902083624972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393367) (lf 89619862257680) (lf 8560172030501967134728) (lf 12416393367)) (node (lf 1116998273120780468) (lf 963869285968166928) (lf 9003056044246666379320) (lf 1116998273120780468)) (node (lf 1827031) (lf 112162669756474) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 122607492284452) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3178789) (lf 945857083193573432) (lf 13221601413)) (node (lf 6509830173) (lf 819750800632234030) (lf 1044916484390027284) (lf 6509830173)) (node (lf 7047012421) (lf 918834389742698520) (lf 7047012421) (lf 7047012421)) (node (lf 136355080093924) (lf 8265069192104676802624) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10537246859) (lf 3195219) (lf 1062960569982378058) (lf 10537246859)) (node (lf 58827831894059) (lf 1008913531397734458) (lf 891813885987192868) (lf 58827831894059)) (node (lf 925793) (lf 918836589034422300) (lf 925793) (lf 925793)) (node (lf 9224480056519836713138) (lf 105014501302310) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1243008891726479364) (lf 3391869) (lf 909801896485879816) (lf 1243008891726479364)) (node (lf 134152768102548) (lf 138549404860528) (lf 8707773021182350671910) (lf 134152768102548)) (node (lf 104576584825607806998102042) (lf 1116998268757737512) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018089) (lf 1004411577950584844) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361555) (lf 878307490654584856) (lf 8560280116893024223240) (lf 10537361555)) (node (lf 138001260109995) (lf 7600923328666862616592) (lf 1062977062656868412) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 138552156782716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 122609640030244) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 122610311200828) (lf 11208351879)) (node (lf 15101075617) (lf 1116999921649516590) (lf 828743699323617300) (lf 15101075617)) (node (lf 120410416455883) (lf 963882480644571160) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 113263388786766) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723147) (lf 3178845) (lf 1044956072647655516) (lf 5301723147)) (node (lf 25841409253391) (lf 107215269527616) (lf 945864778902454308) (lf 25841409253391)) (node (lf 120410953375891) (lf 1117004868243882012) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 860278797419986952) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 6641530511650192507012) (lf 95668450910254) (lf 9002758780282980319240) (lf 6641530511650192507012)) (node (lf 135802102669491) (lf 9297843639466133225488) (lf 1044928579018129450) (lf 135802102669491)) (node (lf 68725987057693) (lf 123152819290152) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315707) (lf 105013292859412) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537319477269) (lf 107214464581660) (lf 828739301008506892) (lf 33537319477269)) (node (lf 1564735) (lf 9150512881256066826256) (lf 8560235117180634153034) (lf 1564735)) (node (lf 8929278100447367282850) (lf 918836590779252790) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050873) (lf 860288695038050342) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 93464864194602) (lf 1204357)) (node (lf 990879889489084556) (lf 1116999920441557020) (lf 7305739392490930634764) (lf 990879889489084556)) (node (lf 565315) (lf 918820096091324440) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1135007169977909302) (lf 7449944167) (lf 7449944167))) (node (node (lf 83572548509830) (lf 3522875) (lf 1062957277017636932) (lf 83572548509830)) (node (lf 30239724199943) (lf 138550546030716) (lf 7453376399873705295892) (lf 30239724199943)) (node (lf 130306960629901) (lf 1116976278525575192) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960495) (lf 9150548944137946316878) (lf 7449960495) (lf 7449960495))) (node (node (lf 10805715081) (lf 3178861) (lf 630578718649188360) (lf 10805715081)) (node (lf 1466419) (lf 1008919579315667022) (lf 801731997163995174) (lf 1466419)) (node (lf 16443285653) (lf 864786790262095912) (lf 16443285653) (lf 16443285653)) (node (lf 16712130775) (lf 990896930509520904) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 837759150552727568) (lf 9002839845076273135624) (lf 13745439023113)) (node (lf 11511308769138242404392) (lf 963849490866176016) (lf 7305793459875714990136) (lf 11511308769138242404392)) (node (lf 16980353229) (lf 9298167915131978907694) (lf 16980353229) (lf 16980353229)) (node (lf 139105067180253) (lf 1044916484390510612) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 1004423675128807474) (lf 2483101701)) (node (lf 1269903) (lf 119857706909736) (lf 8560280119092047478796) (lf 1269903)) (node (lf 6912925767) (lf 1134990677302902808) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266164902) (lf 1008908578629353530) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624369291) (lf 3375433) (lf 1098987168514957382) (lf 13624369291)) (node (lf 57727112241189) (lf 1135007172595253302) (lf 891803990382395428) (lf 57727112241189)) (node (lf 113813078204559) (lf 837768497206870044) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 1135024762163953750) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161207443) (lf 3342709) (lf 7748299118475156291592) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 119859854573658) (lf 945847186716327974) (lf 8929043885775664726162)) (node (lf 15101255833) (lf 100063074762792) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 76972189581324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876937) (lf 1134996725959720976) (lf 8117459179931387346952) (lf 10268876937)) (node (lf 1116998273120764056) (lf 1135006071808557072) (lf 990900775847247932) (lf 1116998273120764056)) (node (lf 6510321697) (lf 112163072409664) (lf 6510321697) (lf 6510321697)) (node (lf 115457138689183988937637950) (lf 14965768228) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 1044940129259290680) (lf 1006706695)) (node (lf 4362346513) (lf 864786796906020910) (lf 747678906030800916) (lf 4362346513)) (node (lf 7047012361) (lf 9297978751853001097240) (lf 7047012361) (lf 7047012361)) (node (lf 7315742795) (lf 8043744292016778559552) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537279629) (lf 3342675) (lf 990907379560972370) (lf 10537279629)) (node (lf 10994736881380117200906) (lf 1135009371618508858) (lf 1098979471933243428) (lf 10994736881380117200906)) (node (lf 1513271053890732048) (lf 9150422815860589019164) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 13724936103172250681444) (lf 127556167467103) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516339626131) (lf 3539325) (lf 1062924286098178056) (lf 99516339626131)) (node (lf 65424767508531) (lf 5756068777307456864272) (lf 8707854085975643488294) (lf 65424767508531)) (node (lf 138003407855819) (lf 123158993305640) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 1004418175020449804) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 1008895936929988632) (lf 9003056017858387312648) (lf 12550627475)) (node (lf 1126004372998078634) (lf 9150449830861283524624) (lf 8560181070686570725444) (lf 1126004372998078634)) (node (lf 1876163) (lf 1135020367875637326) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 127556167467044) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 134155384815676) (lf 13356032135)) (node (lf 319523) (lf 107214598996022) (lf 7748461254658811691028) (lf 319523)) (node (lf 129207314800843) (lf 1117004867975446552) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408036) (lf 1008923977966157910) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3293533) (lf 1062970465587028060) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 113263389204558) (lf 990907372917112868) (lf 11142328850567594852390)) (node (lf 2007251) (lf 927827292662120476) (lf 2007251) (lf 2007251)) (node (lf 136905641205941) (lf 1004396184519131144) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691192343) (lf 13691543619) (lf 7305676339897124077576) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 7084252365015470014480) (lf 8560172049193664806954) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 138546787516456) (lf 15101305051) (lf 15101305051)) (node (lf 9298289549712696230074) (lf 1004393986301149204) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 878304192388087836) (lf 1044912086343516172) (lf 51131384569877)) (node (lf 516143) (lf 9150548910053085855760) (lf 9003056054142271029322) (lf 516143)) (node (lf 7047258181) (lf 918839889314185270) (lf 7047258181) (lf 7047258181)) (node (lf 17249018049) (lf 882796792805621798) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1004411579963850794) (lf 1204359)) (node (lf 270351) (lf 107214061027368) (lf 990868890009960460) (lf 270351)) (node (lf 1614019) (lf 702645112269930520) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 864793390553235514) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 3408193) (lf 1098986069003329604) (lf 2885787659)) (node (lf 88859811120682653817520134) (lf 864791194952532022) (lf 8560199058696801173524) (lf 88859811120682653817520134)) (node (lf 1062970472097464460) (lf 837755296490520604) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911055) (lf 1008919573745631310) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 3342701) (lf 8559919828922833928200) (lf 1812111379)) (node (lf 11289920815357227327522) (lf 1135020366734786638) (lf 8560090982201348735014) (lf 11289920815357227327522)) (node (lf 47834326425623) (lf 105565196386344) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781975) (lf 1044909887320743944) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330320810210796666888) (lf 112163273441296) (lf 990866690986704904) (lf 10330320810210796666888)) (node (lf 106115288719513) (lf 1134986279256391696) (lf 8117459206319666413624) (lf 106115288719513)) (node (lf 9298167940976811278492) (lf 864791196093382710) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131228) (lf 1062972117538930708) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 105015708975160) (lf 4630618117)) (node (lf 1826967) (lf 10939662376) (lf 9003056020057410568204) (lf 1826967)) (node (lf 118211393151111) (lf 819754098428919832) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129454227497) (lf 9298276008120105762874) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887580933094851559428) (lf 3260747) (lf 1004418179181199434) (lf 9887580933094851559428)) (node (lf 31338833158153) (lf 112162669617210) (lf 1044926379994693668) (lf 31338833158153)) (node (lf 1071978770998018190) (lf 981883685282988060) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 1135026961187209306) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 9002677715489687502856) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 123156241973344) (lf 1098969576328626214) (lf 134702591025331)) (node (lf 2039961) (lf 112162668757032) (lf 2039961) (lf 2039961)) (node (lf 16712130805) (lf 1004400582834143244) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416393353) (lf 89620398538776) (lf 7748542312855034740744) (lf 12416393353)) (node (lf 33539064422427) (lf 9150404794865009737744) (lf 1044946171204288572) (lf 33539064422427)) (node (lf 1153045214564941984) (lf 105565196779584) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105567) (lf 108864469516324) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 1099000916973879352) (lf 4764852231)) (node (lf 10805813393) (lf 927837191689322542) (lf 8707610881700160389140) (lf 10805813393)) (node (lf 860169) (lf 9297996766251510611992) (lf 860169) (lf 860169)) (node (lf 8255266859) (lf 9150593972437638709312) (lf 8255266859) (lf 8255266859))) (node (node (lf 112710479093893) (lf 3490135) (lf 1044950569250971730) (lf 112710479093893)) (node (lf 15772115115) (lf 927847087293972544) (lf 120952453562404) (lf 15772115115)) (node (lf 12470404365078690807826) (lf 8265006121918684200988) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1675407238955417700) (lf 666607515869544456) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537345173) (lf 3441023) (lf 6789149491433807593480) (lf 10537345173)) (node (lf 65424633258023) (lf 7084234350616960499728) (lf 801734196187250730) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 1008919572671741992) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 1004423672578670604) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 1116982327987077144) (lf 6789068428839538032652) (lf 14698373275)) (node (lf 35738222026781) (lf 1008918476381487120) (lf 8560235113882099269700) (lf 35738222026781)) (node (lf 1892547) (lf 1117012566435889242) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 129757338239012) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 22541666164741) (lf 3227955) (lf 909834889686761540) (lf 22541666164741)) (node (lf 1400995) (lf 107215270084672) (lf 9002839851673342902292) (lf 1400995)) (node (lf 8634004080183119200394) (lf 927825093638864920) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639378441399517284) (lf 1008926176989413466) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13892706443) (lf 3408225) (lf 1062977068226936936) (lf 13892706443)) (node (lf 11745452175) (lf 119860458971226) (lf 1062970465587003428) (lf 11745452175)) (node (lf 16443400389) (lf 963856089681149980) (lf 16443400389) (lf 16443400389)) (node (lf 16443547829) (lf 122604673794056) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659591) (lf 734170311808974864) (lf 9002776794681489833992) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 8043483056850111528976) (lf 8117396152626348228658) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 1135006073821823022) (lf 14832853197) (lf 14832853197)) (node (lf 70926889558077) (lf 882810540257738772) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85837127663781805736280084) (lf 112163273539612) (lf 6789149493632830849036) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 9298140877041540218896) (lf 8707908153360427843666) (lf 1564847)) (node (lf 7315693605) (lf 9298023804341949300790) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 1004413778718703654) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 1044940128051331110) (lf 286725)) (node (lf 88521223348365) (lf 981870486713819164) (lf 8560036924712169029644) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 1134986279256981520) (lf 9003074078436385194076) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 927841586313281590) (lf 16443580645) (lf 16443580645))) (node (node (lf 79790579942186610048679940) (lf 3424567) (lf 1004418178778546244) (lf 79790579942186610048679940)) (node (lf 10773348921001831055364) (lf 117660831875158) (lf 990873288056471572) (lf 10773348921001831055364)) (node (lf 112713566560397) (lf 9298122867041077215256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484325) (lf 1135030265090900064) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140957193) (lf 3539297) (lf 1099005867393450088) (lf 1140957193)) (node (lf 131403384971431) (lf 13691805808) (lf 7231889380094826070054) (lf 131403384971431)) (node (lf 1810581) (lf 1008892085954936860) (lf 1810581) (lf 1810581)) (node (lf 8121147447) (lf 1004411577682149384) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 107212047712272) (lf 7231952413996934955016) (lf 12282159251)) (node (lf 31339772715033) (lf 783705503087001616) (lf 8560181060790966075442) (lf 31339772715033)) (node (lf 139103053766813) (lf 8264979110216524578862) (lf 139103053766813) (lf 139103053766813)) (node (lf 68726792364093) (lf 909808494965243924) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1597579) (lf 3178773) (lf 1062942977796333610) (lf 1597579)) (node (lf 86441664369572614215221262) (lf 107214866432040) (lf 7748515293456293724172) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 837753097467265048) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 112162669199418) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3547567) (lf 990900776048754758) (lf 9597722763)) (node (lf 819750800901554310) (lf 981891933365026870) (lf 8707908119275567382548) (lf 819750800901554310)) (node (lf 7449731143) (lf 1008892084880736284) (lf 7449731143) (lf 7449731143)) (node (lf 7584194665) (lf 9298276019115222040654) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570256915) (lf 3457393) (lf 6272559592575707807752) (lf 5570256915)) (node (lf 133602945179827) (lf 1008923977362178134) (lf 7305739406784581795878) (lf 133602945179827)) (node (lf 16577650887) (lf 12080513064) (lf 16577650887) (lf 16577650887)) (node (lf 66528440393833) (lf 1098983321566609416) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84122774184073) (lf 981891930814890000) (lf 7453367386077380771848) (lf 84122774184073)) (node (lf 136901614280857) (lf 864790094165835792) (lf 8707854095871248138296) (lf 136901614280857)) (node (lf 778319) (lf 1116992775226589238) (lf 778319) (lf 778319)) (node (lf 1153060609204256988) (lf 105014769303588) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 1004411580903374904) (lf 10000343173)) (node (lf 2214830105) (lf 138551552344104) (lf 882786895388770324) (lf 2214830105)) (node (lf 1035945575395639430) (lf 1116991673835913240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093924) (lf 1117004870659801152) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1206980094371930116) (lf 3260753) (lf 1044946171204460618) (lf 1206980094371930116)) (node (lf 10920940896786378424328) (lf 981886984287633466) (lf 97860561813540) (lf 10920940896786378424328)) (node (lf 7584096335) (lf 6863008536317934354460) (lf 7584096335) (lf 7584096335)) (node (lf 16846315731) (lf 1135043453861691504) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 74770817515528) (lf 10182728842672787832836)) (node (lf 1098979476296319124) (lf 1135030264486920288) (lf 7748542329347709157414) (lf 1098979476296319124)) (node (lf 67626072694811) (lf 927847081589604392) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712114409) (lf 882810539720867852) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959644171) (lf 837759151089598488) (lf 8560235080896750436360) (lf 3959644171)) (node (lf 94905178124558541550665754) (lf 8264979093723850162192) (lf 1044956066809086012) (lf 94905178124558541550665754)) (node (lf 876647) (lf 123158993993824) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 122609103093796) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10134560903) (lf 3162411) (lf 122609103093820) (lf 10134560903)) (node (lf 15100813465) (lf 1008913530592428078) (lf 8560054943508725055508) (lf 15100813465)) (node (lf 12175328513094792527882) (lf 9150449835259330035736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 963883583645859918) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154255887) (lf 3473755) (lf 1098993770618060882) (lf 3154255887)) (node (lf 1941645) (lf 1008911880586788928) (lf 990899676335603748) (lf 1941645)) (node (lf 16309248211) (lf 981896879422521372) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 105012487553032) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312389) (lf 107212852977692) (lf 8117315064743311228936) (lf 10537312389)) (node (lf 93696104730989123407757334) (lf 8264825971336519286800) (lf 882798990016872490) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 1008926169741606952) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 1098983321835044876) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237069845) (lf 783715955829489692) (lf 8707529812508821061644) (lf 51129237069845)) (node (lf 1423205656265465914) (lf 8043708236831480463376) (lf 8560280150977884684358) (lf 1423205656265465914)) (node (lf 1990851) (lf 138550545711216) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 860285396503117862) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457287) (lf 1098983323579875366) (lf 77978150488493595035746308)) (node (lf 720662262378037388) (lf 1008913529384468508) (lf 7231925394598193938444) (lf 720662262378037388)) (node (lf 17248559289) (lf 6715317487938654404632) (lf 17248559289) (lf 17248559289)) (node (lf 16443547845) (lf 1008906379606097974) (lf 16443547845) (lf 16443547845))) (node (node (lf 684626317392527492) (lf 3277113) (lf 1044942878508122180) (lf 684626317392527492)) (node (lf 25841275035655) (lf 123158390014048) (lf 8117450179329202356244) (lf 25841275035655)) (node (lf 130306960629957) (lf 1008889886931681304) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 8043744299713359953998) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3309923) (lf 630578717038575624) (lf 88520417976457)) (node (lf 12953444497) (lf 138552156905596) (lf 8560054953404329705510) (lf 12953444497)) (node (lf 16443482309) (lf 1134992876326748188) (lf 16443482309) (lf 16443482309)) (node (lf 7986667575) (lf 945830694914506760) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 107214464483344) (lf 8117396129536604045320) (lf 14429905047)) (node (lf 66524816023593) (lf 864770297587630096) (lf 1044936275599523896) (lf 66524816023593)) (node (lf 139103322218701) (lf 1008918478394753070) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672121417788) (lf 990873288056496148) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1089541) (lf 3326229) (lf 882810542271004722) (lf 1089541)) (node (lf 1564833) (lf 113262784528424) (lf 8117513225325939146764) (lf 1564833)) (node (lf 1026932878448541828) (lf 1008889885857480728) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 9298086856935755857978) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 3293509) (lf 1044957722384859206) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 107214598438966) (lf 828753594659684388) (lf 8486322024707295297670)) (node (lf 61028197523471) (lf 810743600907665436) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852679251) (lf 9298140915524447191126) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3228021) (lf 7231790284410349322248) (lf 12013707411)) (node (lf 133603213631667) (lf 1008926174237950042) (lf 9002839861568947552294) (lf 133603213631667)) (node (lf 2040023) (lf 112162400288808) (lf 2040023) (lf 2040023)) (node (lf 70926621024313) (lf 666609717040283660) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 88520954912905) (lf 107212048302096) (lf 8707745983091911983112) (lf 88520954912905)) (node (lf 9150449853405433594008) (lf 1008905282241953808) (lf 891820483057057852) (lf 9150449853405433594008)) (node (lf 1827023) (lf 1008908583192756282) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 105015708942372) (lf 974959) (lf 974959)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 1004418177973239864) (lf 13221666949)) (node (lf 2214797329) (lf 878301994572759086) (lf 1062930883167944724) (lf 2214797329)) (node (lf 4765294601) (lf 8264961083723387158552) (lf 4765294601) (lf 4765294601)) (node (lf 16644907238) (lf 927847083871420480) (lf 16644907238) (lf 16644907238))) (node (node (lf 13758472331) (lf 3227987) (lf 1062972121162809418) (lf 13758472331)) (node (lf 10994520702000933650442) (lf 102265521045562) (lf 990893079265738788) (lf 10994520702000933650442)) (node (lf 794641) (lf 7896044218846057807900) (lf 794641) (lf 794641)) (node (lf 2007157) (lf 105015709261880) (lf 2007157) (lf 2007157))) (node (node (lf 1243008891927830532) (lf 3416479) (lf 945830694041714696) (lf 1243008891927830532)) (node (lf 1499191) (lf 138551552344176) (lf 9002920926362240368678) (lf 1499191)) (node (lf 121510733439179) (lf 1135012667535654952) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956185273) (lf 1004413776973873164) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 112161126023192) (lf 8707854069482969071624) (lf 10537361547)) (node (lf 138001260109979) (lf 7896071233846752313360) (lf 1099005860212703292) (lf 138001260109979)) (node (lf 1892581) (lf 1008919578309034062) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 120959097602084) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 127556167467068) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 1135002774548742190) (lf 7231952420594004721684) (lf 8265006124671490523280)) (node (lf 129206509478091) (lf 981896879154085912) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 1117005970976735310) (lf 16846250155) (lf 16846250155))) (node (node (lf 3154239495) (lf 3195229) (lf 1044956066809110620) (lf 3154239495)) (node (lf 61026049810471) (lf 1116999922857476160) (lf 990900775847247908) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 1135019266753396764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 747672311309844488) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 107214597963811) (lf 6789167505832317108232) (lf 1237015)) (node (lf 101717107859607) (lf 702640709391581200) (lf 1098971775351881770) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 1117015860944044072) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846250203) (lf 81370236092436) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537319477261) (lf 819744752848519196) (lf 76969840771084) (lf 33537319477261)) (node (lf 532543) (lf 9298086833846011674640) (lf 9002956974950468698186) (lf 532543)) (node (lf 1876069) (lf 8264979114614571089974) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 1004403883113906214) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 882810541734133802) (lf 1335429)) (node (lf 990878240020267148) (lf 1134996726765027356) (lf 8117396131735627300876) (lf 990878240020267148)) (node (lf 581699) (lf 7600761203478323494936) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 918839889582620730) (lf 7986815079) (lf 7986815079))) (node (node (lf 83572548509828) (lf 3277117) (lf 1062957271447494724) (lf 83572548509828)) (node (lf 56628540203047) (lf 138551552802940) (lf 7748524305053594992660) (lf 56628540203047)) (node (lf 1062970472097464516) (lf 1134990677303492632) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927727) (lf 9298122896727891165262) (lf 7449927727) (lf 7449927727))) (node (node (lf 720655664502898824) (lf 3244397) (lf 7231754255613330292744) (lf 720655664502898824)) (node (lf 32439284424723) (lf 113260637323342) (lf 7231925408891845099558) (lf 32439284424723)) (node (lf 1098999269451923604) (lf 1008901980485435432) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712130743) (lf 990866691188293640) (lf 16712130743) (lf 16712130743))) (node (node (lf 31338296188949) (lf 864780748316999696) (lf 882780298319200264) (lf 31338296188949)) (node (lf 106115288719541) (lf 1008885487810969616) (lf 8117450199120411656248) (lf 106115288719541)) (node (lf 14832738461) (lf 1116988373153480750) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719085) (lf 1044957719029415956) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 1044957721042681906) (lf 4630585349)) (node (lf 1564827) (lf 119859854393384) (lf 8707854071681992327180) (lf 1564827)) (node (lf 56630687883271) (lf 918829991696121880) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908841) (lf 9298167921729048674362) (lf 1908841) (lf 1908841))) (node (node (lf 13624500363) (lf 3424585) (lf 1099000917913403462) (lf 13624500363)) (node (lf 31338833174537) (lf 1135014320695902262) (lf 909818389160312868) (lf 31338833174537)) (node (lf 1071978770998051014) (lf 864790094971142172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255332403) (lf 1008926170815397978) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013756563) (lf 3252619) (lf 8117233999950018412552) (lf 12013756563)) (node (lf 8929061900174174208146) (lf 1117012567442522202) (lf 990883183661121574) (lf 8929061900174174208146)) (node (lf 16711868569) (lf 1116992771199516712) (lf 16711868569) (lf 16711868569)) (node (lf 13872496543863466164280) (lf 122604942032908) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416393365) (lf 1135014318145765392) (lf 8560181037701221892104) (lf 12416393365)) (node (lf 1531963) (lf 7084369458605781860368) (lf 1044943972181000252) (lf 1531963)) (node (lf 12987084341976450695200) (lf 927847088434823232) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 107764957872164) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 1044957721445335096) (lf 2617319431)) (node (lf 6509830161) (lf 878307492130979886) (lf 7231871355800711905300) (lf 6509830161)) (node (lf 860229) (lf 7084387477402337886232) (lf 860229) (lf 860229)) (node (lf 7315742763) (lf 963875880890449984) (lf 7315742763) (lf 7315742763))) (node (node (lf 112710479126669) (lf 3359063) (lf 990907373118521426) (lf 112710479126669)) (node (lf 12550791339) (lf 1135014320964337722) (lf 107756703416356) (lf 12550791339)) (node (lf 1728595) (lf 918839887569354780) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 860264503768612872) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537312403) (lf 3359103) (lf 1098953083654012936) (lf 10537312403)) (node (lf 31339772698647) (lf 684626310882066448) (lf 9003001991155533185062) (lf 31339772698647)) (node (lf 120410684874907) (lf 13691125800) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 990868890009985036) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1008913529116033048) (lf 9003074032256896827400) (lf 14698111123)) (node (lf 1126004372998078618) (lf 9298023783451228373008) (lf 8707755023276515573828) (lf 1126004372998078618)) (node (lf 1876131) (lf 1008923976355545174) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 127558314950692) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3522863) (lf 891820491177246788) (lf 7305658333200028598407)) (node (lf 352291) (lf 102266662314042) (lf 8117396136133673811988) (lf 352291)) (node (lf 120410416439435) (lf 1135019266484961304) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 117661435297878) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3342685) (lf 1062972122370768988) (lf 9731956871)) (node (lf 11142328850567594852366) (lf 113263389466702) (lf 1044950569250865188) (lf 11142328850567594852366)) (node (lf 1728661) (lf 9298086840443081441308) (lf 1728661) (lf 1728661)) (node (lf 16712114357) (lf 860288693024784392) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 119859854393379) (lf 8117333079141820743688) (lf 5838675991)) (node (lf 9076653869361651925158) (lf 918820095554453520) (lf 8560181056392919564330) (lf 9076653869361651925158)) (node (lf 123709890977997) (lf 1135043453861691432) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072701) (lf 1004396185324437524) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 864780749122306076) (lf 1062926485121433612) (lf 51131384569869)) (node (lf 1581247) (lf 9298122862643030704144) (lf 8560280157574954451026) (lf 1581247)) (node (lf 7047258149) (lf 8265006136212335362102) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 1004410480183771174) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1335431) (lf 3375377) (lf 1004418177033715754) (lf 1335431)) (node (lf 778273) (lf 12080930856) (lf 1044912086343712780) (lf 778273)) (node (lf 1630403) (lf 9150287705672744402968) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 9150449853951027707962) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3440961) (lf 1099000917779185732) (lf 5033271307)) (node (lf 88859811120685952352403462) (lf 878307492667850806) (lf 8117513229723985657876) (lf 88859811120685952352403462)) (node (lf 8707854107422429315212) (lf 864776894657396764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040714415) (lf 9150593980134220103758) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3285391) (lf 8707493781512778776584) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 1135020368882270286) (lf 8707664934791293583398) (lf 11289920813158002606098)) (node (lf 65426780905495) (lf 13691682856) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781943) (lf 1044957718224109576) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 927831143100301328) (lf 1044909887320457224) (lf 10330428900450345598996)) (node (lf 136902151184567) (lf 8264925050528321617936) (lf 8560181064089500958776) (lf 136902151184567)) (node (lf 1826911) (lf 112162401321014) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 1098959680724262932) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 882810542673657912) (lf 2483200005)) (node (lf 1564815) (lf 13087146024) (lf 9003074034455920082956) (lf 1564815)) (node (lf 127007486173319) (lf 864790094702706712) (lf 127007486173319) (lf 127007486173319)) (node (lf 8121098345) (lf 927853686309896256) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887580933094851559428) (lf 3293515) (lf 990902981514461258) (lf 9887580933094851559428)) (node (lf 57728185999397) (lf 112163273785402) (lf 1062940778772611108) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 1008905283047260188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 9298276025712291807322) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 3449251) (lf 747672307484622856) (lf 1220629)) (node (lf 134702322573461) (lf 123158389456992) (lf 8117450189224807006246) (lf 134702322573461)) (node (lf 16711950489) (lf 1008908577555300392) (lf 16711950489) (lf 16711950489)) (node (lf 16712130793) (lf 860288693293219852) (lf 16712130793) (lf 16712130793))) (node (node (lf 6789122479188201341064) (lf 783715955561054232) (lf 8117477194329896861704) (lf 6789122479188201341064)) (node (lf 67624059232299) (lf 9297978747454954586128) (lf 990907372917112892) (lf 67624059232299)) (node (lf 843877) (lf 1116998272784728128) (lf 843877) (lf 843877)) (node (lf 2105535) (lf 108858027065380) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 107764957872188) (lf 4764917767)) (node (lf 12953329821) (lf 963865988708352046) (lf 9002758786880050085908) (lf 12953329821)) (node (lf 1477237857080344584) (lf 918839887300919320) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 7181262891) (lf 9298167925027583557696) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758472325) (lf 3539287) (lf 1044957723190165586) (lf 13758472325)) (node (lf 8633913991695749628042) (lf 927848738507571264) (lf 127550328635428) (lf 8633913991695749628042)) (node (lf 12470512451469747699730) (lf 864776897878818844) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407239156768868) (lf 860268901815189512) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 99516071190661) (lf 3473791) (lf 747672308961034248) (lf 99516071190661)) (node (lf 65424633258007) (lf 918817896531165200) (lf 828755793951522858) (lf 65424633258007)) (node (lf 9224371956933029675162) (lf 113257214492712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 1044940126306500620) (lf 8255332411) (lf 8255332411))) (node (node (lf 8043618171440365453450) (lf 1116999920173121560) (lf 666609714691473420) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 112159850627088) (lf 8560280149878373056580) (lf 68723839311931)) (node (lf 1892515) (lf 123157382824032) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 134153237332004) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 909834883244310596) (lf 22541666230281)) (node (lf 1466531) (lf 13691682979) (lf 882786895388966932) (lf 1466531)) (node (lf 8634058123378647646346) (lf 9150512885654113337368) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639378441600868452) (lf 119860458553434) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11745222791) (lf 3440993) (lf 1062977062656868447) (lf 11745222791)) (node (lf 16040452267) (lf 119860459233370) (lf 1062977062656868388) (lf 16040452267)) (node (lf 14161584277) (lf 9298122869240100470812) (lf 14161584277) (lf 14161584277)) (node (lf 9298276040563618513076) (lf 882810539452432392) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838921751) (lf 878285499884830736) (lf 7231925392399170682888) (lf 5838921751)) (node (lf 1515577) (lf 8264843985735028801552) (lf 1044932977064640562) (lf 1515577)) (node (lf 16980353243) (lf 8264961095818015064110) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492541) (lf 882786897200971796) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 85837127663781805736280076) (lf 927831143905607708) (lf 747674507984289804) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 1008885488885170192) (lf 9003056058540317540434) (lf 1581121)) (node (lf 7852564549) (lf 1008918478931623990) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 945860936248999974) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 1044957720237375526) (lf 90119)) (node (lf 121506840682645) (lf 981874339434151964) (lf 9002758782482003574796) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 9298275985030361579536) (lf 9003074085033454960744) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 8043744286519220420662) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432583) (lf 3473719) (lf 990899682979577924) (lf 84122371432583)) (node (lf 1315106069256880132) (lf 119858848358490) (lf 1044916484390223892) (lf 1315106069256880132)) (node (lf 130306960629963) (lf 8265123213309972791320) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906676941) (lf 136353133035632) (lf 15906676941) (lf 15906676941))) (node (node (lf 10035172900632860393480) (lf 3162467) (lf 1099008059235991647) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 136353133387896) (lf 7453250308979743342630) (lf 8781505959233624260750)) (node (lf 2007237) (lf 9150593952646429409308) (lf 2007237) (lf 2007237)) (node (lf 7986896951) (lf 909832137216704520) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 783715955024183312) (lf 7305739390291907379208) (lf 14429642899)) (node (lf 66524279136297) (lf 98965710503952) (lf 882806686598266936) (lf 66524279136297)) (node (lf 15101305037) (lf 918839888777314350) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658419804) (lf 1004413777510744084) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335443) (lf 3227925) (lf 1099000916034355242) (lf 1335443)) (node (lf 1319067) (lf 105564055535656) (lf 8560172032700990390284) (lf 1319067)) (node (lf 15369609413) (lf 864774695634141208) (lf 15369609413) (lf 15369609413)) (node (lf 15638257831) (lf 1117004870257147962) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3178821) (lf 1004423676470984774) (lf 10403029131)) (node (lf 1035927981531652258) (lf 1008906383028650038) (lf 9003056024455457079316) (lf 1035927981531652258)) (node (lf 5302181903) (lf 85769423487004) (lf 5302181903) (lf 5302181903)) (node (lf 13577380161132323242088) (lf 8265123247394833252438) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3482023) (lf 6567707497755597504520) (lf 5570453523)) (node (lf 102816485367955) (lf 117658683834454) (lf 8117396146029278461990) (lf 102816485367955)) (node (lf 14430036119) (lf 138550545711144) (lf 14430036119) (lf 14430036119)) (node (lf 66528440295481) (lf 1098953083654496264) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 101715094462613) (lf 1008895936393117712) (lf 7748515291257270468616) (lf 101715094462613)) (node (lf 136902151184537) (lf 112162266808336) (lf 9003002001051137835064) (lf 136902151184537)) (node (lf 1843423) (lf 1135007173736103990) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 122606955348004) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 1004413779926663224) (lf 13221568645)) (node (lf 2214830097) (lf 98967724777518) (lf 891794094777729044) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1135006072345427992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080093924) (lf 1135019269169315904) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 86321394720907) (lf 3293521) (lf 1044957722653294666) (lf 86321394720907)) (node (lf 1400875) (lf 981891933633462330) (lf 101159096746020) (lf 1400875)) (node (lf 6510206993) (lf 918834390011133980) (lf 6510206993) (lf 6510206993)) (node (lf 16846315699) (lf 105012488036360) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243008891927830546) (lf 3219847) (lf 882780298319003656) (lf 1243008891927830546)) (node (lf 1098979476296319124) (lf 136350381572208) (lf 8117477210822571278374) (lf 1098979476296319124)) (node (lf 104576584825608357357961242) (lf 1008911876090232872) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 882782499154460684) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107127819) (lf 878304192119652376) (lf 8707809033486695284744) (lf 6107127819)) (node (lf 94905178124558541550600218) (lf 9297996761853464100880) (lf 1062970465587003452) (lf 94905178124558541550600218)) (node (lf 942183) (lf 13691682928) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 115461539381284) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 122609640030268) (lf 11208302727)) (node (lf 12953329809) (lf 95668451278894) (lf 9002776801278559600660) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 9298023787849274884120) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 981897982155374670) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 3490139) (lf 1098993765584724050) (lf 5301739535)) (node (lf 15839084684) (lf 1008913531800387648) (lf 1044942872669356068) (lf 15839084684)) (node (lf 14698569875) (lf 1008918477186793500) (lf 14698569875) (lf 14698569875)) (node (lf 139104664576181) (lf 74773166325768) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147990677) (lf 89620667195420) (lf 8560036922513145774088) (lf 12147990677)) (node (lf 101717107957927) (lf 684626315713904656) (lf 909820588183748650) (lf 101717107957927)) (node (lf 53332555816989) (lf 119854284357672) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 1098955282677751820) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025421) (lf 878297595318222876) (lf 9002677717688710758412) (lf 33537051025421)) (node (lf 1423205656064114716) (lf 8265069165716397735952) (lf 8707908146763358076998) (lf 1423205656064114716)) (node (lf 1990819) (lf 1135043457619820664) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 801731999512805414) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1099000915765919782) (lf 1106053)) (node (lf 8117288054694580748428) (lf 89620667564060) (lf 828739301277106188) (lf 8117288054694580748428)) (node (lf 1153027620231119008) (lf 6862891440528599253016) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008067021611204) (lf 9298167919530025418806) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 79174032212100) (lf 3359035) (lf 1044942872669577284) (lf 79174032212100)) (node (lf 30239321546759) (lf 12080930928) (lf 8560172037099036901396) (lf 30239321546759)) (node (lf 121509793800333) (lf 9150593950447406153752) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211023) (lf 8265105228598277226574) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940489) (lf 3342691) (lf 6124949611188743929864) (lf 9731940489)) (node (lf 1581201) (lf 981897981551394894) (lf 8707628905994274553894) (lf 1581201)) (node (lf 14832672917) (lf 9298275991627431346204) (lf 14832672917) (lf 14832672917)) (node (lf 16712130803) (lf 1004418174752014344) (lf 16712130803) (lf 16712130803))) (node (node (lf 7896026202252887867526) (lf 819744752043212816) (lf 8560117987306438590472) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 112159850037264) (lf 1062950674377441336) (lf 66524816023577)) (node (lf 123709890863261) (lf 1135019267961356334) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792886373586534460) (lf 990873288258060308) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 872488965) (lf 3375385) (lf 1004410480989077554) (lf 872488965)) (node (lf 1826977) (lf 117658683621416) (lf 8560235083095773691916) (lf 1826977)) (node (lf 1630279) (lf 83570400231448) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8043744288718243676218) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3342661) (lf 1062958370959122502) (lf 13624270987)) (node (lf 31338833174565) (lf 1116992774085738550) (lf 91263491948580) (lf 31338833174565)) (node (lf 100949364644899552838074382) (lf 918829991964557340) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679219) (lf 1008923971792142422) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161191059) (lf 3277173) (lf 7305577260705321746440) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 1008926176385433690) (lf 882796790993616934) (lf 6863008549520194945170)) (node (lf 1761433) (lf 927841584031383592) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259515496) (lf 1004384090159480844) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715631349909) (lf 1116982327450206224) (lf 9002893888271801679880) (lf 101715631349909)) (node (lf 1116994424628740248) (lf 98965711093776) (lf 990899676335603772) (lf 1116994424628740248)) (node (lf 1843297) (lf 102266661896250) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 122607894986788) (lf 974943) (lf 974943)))) (node (node (node (lf 882786900221427845) (lf 3227941) (lf 990896933730746424) (lf 882786900221427845)) (node (lf 4362346521) (lf 837765199141748782) (lf 1098959680723779604) (lf 4362346521)) (node (lf 860231) (lf 819738702581776408) (lf 860231) (lf 860231)) (node (lf 16644907236) (lf 9150512907644345892928) (lf 16644907236) (lf 16644907236))) (node (node (lf 86321394720901) (lf 3277139) (lf 1098989367538212938) (lf 86321394720901)) (node (lf 10994736881380318601250) (lf 1116994973108994106) (lf 1044936275599491108) (lf 10994736881380318601250)) (node (lf 925713) (lf 8264979100320919928860) (lf 925713) (lf 925713)) (node (lf 68727597867123) (lf 107764958093380) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516071190675) (lf 3441021) (lf 990866690986508296) (lf 99516071190675)) (node (lf 31339772796967) (lf 1135043456478969976) (lf 8707809049979369701414) (lf 31339772796967)) (node (lf 138003542139083) (lf 113263388508200) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018041) (lf 945860934504169484) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550643867) (lf 112163273506840) (lf 9003001974662858768392) (lf 12550643867)) (node (lf 138001260044443) (lf 8265006115321614434320) (lf 1099008059235991612) (lf 138001260044443)) (node (lf 1925349) (lf 113261778174030) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 120952655151140) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 127558314950716) (lf 11208417415)) (node (lf 1335331) (lf 1135014320159031342) (lf 7305739396888977145876) (lf 1335331)) (node (lf 113813212455051) (lf 1008918476918358040) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 1135020369486250062) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 3244381) (lf 1044957723861254236) (lf 5301723143)) (node (lf 61026049810447) (lf 1135012670153392192) (lf 1044943972181000228) (lf 61026049810447)) (node (lf 1810643) (lf 8043708243428550230044) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 1004393985495842824) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1677910035) (lf 105564055560256) (lf 765686707470549000) (lf 1677910035)) (node (lf 135802102669479) (lf 810733704497561616) (lf 7305793452179133595690) (lf 135802102669479)) (node (lf 1567305453124927516) (lf 1135030259721961512) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846250171) (lf 122605478903828) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 878301993364799516) (lf 882782497342259212) (lf 33537050976269)) (node (lf 516155) (lf 8043744265628499492880) (lf 8560280153176907939914) (lf 516155)) (node (lf 7315726437) (lf 9150422830154240180278) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 105014501015590) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 882798991828877354) (lf 1597573)) (node (lf 990879889489035404) (lf 1135014318951071772) (lf 8560117989505461846028) (lf 990879889489035404)) (node (lf 614467) (lf 8043483061248158040088) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 7600923351756606799930) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3350935) (lf 1062972120760156228) (lf 1138699)) (node (lf 56628003266567) (lf 837769597188259894) (lf 9002902902068126203924) (lf 56628003266567)) (node (lf 990904631520952460) (lf 98966515810332) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449731119) (lf 8265123242996786741326) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3260781) (lf 7748263089678137262088) (lf 1204243)) (node (lf 63225878470707) (lf 113262784806990) (lf 7453286337776762372134) (lf 63225878470707)) (node (lf 1761367) (lf 100067638165544) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 1004423672310235144) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 878307490117713936) (lf 891787497708158984) (lf 31337759285257)) (node (lf 101717107974297) (lf 79172353720336) (lf 8560172056890246201400) (lf 101717107974297)) (node (lf 16980353181) (lf 1135002771931398190) (lf 16980353181) (lf 16980353181)) (node (lf 141304224653533) (lf 1062954525352886292) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1062972119552196658) (lf 1409392645)) (node (lf 1826971) (lf 123156241842216) (lf 9003001976861882023948) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 8264925054926368129048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243881) (lf 1116994970223247418) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 945866985240674378) (lf 7453250302387237781643)) (node (lf 57728185999399) (lf 864793393975787578) (lf 945847186716147748) (lf 57728185999399)) (node (lf 999912930287337614) (lf 112162266906652) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 9150593986731289870426) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 3375481) (lf 8559955857719852957704) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 1135026963804553306) (lf 1044926379994873894) (lf 8929061901273685835922)) (node (lf 2040033) (lf 1135007169977434152) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259417144) (lf 860278797688422412) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10805780617) (lf 734172511369134104) (lf 8707754990291166740488) (lf 10805780617)) (node (lf 33539064487979) (lf 8264961079325340647440) (lf 1062958370958917692) (lf 33539064487979)) (node (lf 17248821469) (lf 963875885453852736) (lf 17248821469) (lf 17248821469)) (node (lf 2105591) (lf 107758515421220) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 1062972119954849848) (lf 4764803079)) (node (lf 6510092321) (lf 112161864310830) (lf 8117315071340380995604) (lf 6510092321)) (node (lf 565257) (lf 918836588765986840) (lf 565257) (lf 565257)) (node (lf 7449960523) (lf 8265123235300205346880) (lf 7449960523) (lf 7449960523))) (node (node (lf 13758505101) (lf 3408215) (lf 1004423677276291154) (lf 13758505101)) (node (lf 11745452171) (lf 112163072270400) (lf 111055640952868) (lf 11745452171)) (node (lf 63227757748243) (lf 7600923335263932383260) (lf 63227757748243) (lf 63227757748243)) (node (lf 1675407239156768882) (lf 630578720997998600) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 12147925139) (lf 3383707) (lf 6272640657369000624136) (lf 12147925139)) (node (lf 65424767508519) (lf 810731505474273296) (lf 8707908129171172032550) (lf 65424767508519)) (node (lf 138003407790235) (lf 136353133035560) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615731) (lf 990896930777956364) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627467) (lf 89620399128600) (lf 666609713080860684) (lf 12550627467)) (node (lf 1126004372998013082) (lf 927853683088670736) (lf 9002902928456405270596) (lf 1126004372998013082)) (node (lf 1925351) (lf 117659824685142) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 129755190755364) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3162419) (lf 891820484734795844) (lf 1122313)) (node (lf 417827) (lf 107214867431482) (lf 8560117993903508357140) (lf 417827)) (node (lf 8634058124478226456770) (lf 7896134288639582126104) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639371844329750628) (lf 1117010369023246422) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11745239183) (lf 3318163) (lf 1098999263142862940) (lf 11745239183)) (node (lf 11142328850567594819598) (lf 117661435715670) (lf 1062964968028782628) (lf 11142328850567594819598)) (node (lf 14832787653) (lf 8043744272225569259548) (lf 14832787653) (lf 14832787653)) (node (lf 16980549861) (lf 1004403881100640264) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175955) (lf 123158389325859) (lf 8560054936911655288840) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 7600761199080276983824) (lf 8707854088174666743850) (lf 9076653869361651925142)) (node (lf 139103322218715) (lf 837768498414829614) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084797) (lf 81368088805396) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85835946946058649289785356) (lf 878307490923020316) (lf 6272640659568023879692) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 8265123208911926280208) (lf 8707854110164899299410) (lf 1564859)) (node (lf 7852630117) (lf 864791191529979958) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344150720) (lf 1004411579695415334) (lf 1157563659344150720) (lf 1157563659344150720))))) (node (node (node (node (lf 1597575) (lf 3440913) (lf 1004423674591936554) (lf 1597575)) (node (lf 221199) (lf 100066497314856) (lf 1098955282677465100) (lf 221199)) (node (lf 1663171) (lf 9297861658262689251352) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118569510) (lf 9298023806540972556346) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 2885804043) (lf 3473729) (lf 1004413780866187334) (lf 2885804043)) (node (lf 100617059360903) (lf 112162401181750) (lf 8707809040083765051412) (lf 100617059360903)) (node (lf 1062970472097415308) (lf 112160655343644) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1076488969238724782) (lf 9298167932724164952142) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570207763) (lf 3375473) (lf 9002641686692668473352) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 981902377450422358) (lf 9002812839971183280166) (lf 11289920815357025861650)) (node (lf 12618104422856248672278) (lf 117659824472104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 1062954524547579912) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 927848735286345744) (lf 1062924286098374664) (lf 10330428896601853558792)) (node (lf 136901614297241) (lf 783705507516235792) (lf 9002902921859335503928) (lf 136901614297241)) (node (lf 794719) (lf 927841590876684342) (lf 794719) (lf 794719)) (node (lf 1153060609606975708) (lf 1099000914557960212) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 882806688410271800) (lf 4630683653)) (node (lf 1826959) (lf 136350381572136) (lf 747678904554389524) (lf 1826959)) (node (lf 1035945575865442498) (lf 112162266873880) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 963882483328925760) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1206973497100812292) (lf 3342667) (lf 990902975072010314) (lf 1206973497100812292)) (node (lf 57727112224777) (lf 927843788759089210) (lf 1098969576328445988) (lf 57727112224777)) (node (lf 794703) (lf 98966516400156) (lf 794703) (lf 794703)) (node (lf 16443662515) (lf 1117015860944175200) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944596496403) (lf 3473785) (lf 765686706262540296) (lf 15944596496403)) (node (lf 134702591025301) (lf 1117015863829921888) (lf 8560172046994641551398) (lf 134702591025301)) (node (lf 136354475983000) (lf 102262098051112) (lf 136354475983000) (lf 136354475983000)) (node (lf 136905775456441) (lf 1004403881369075724) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 98966986489880) (lf 8560199052099731406856) (lf 1269787)) (node (lf 32439015923739) (lf 7084387473004291375120) (lf 1044950569250865212) (lf 32439015923739)) (node (lf 876645) (lf 1135012671294242880) (lf 876645) (lf 876645)) (node (lf 2056439) (lf 122608834625572) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4765048839) (lf 3375401) (lf 107758515421244) (lf 4765048839)) (node (lf 15100813469) (lf 981880387217866798) (lf 6789167512429386874900) (lf 15100813469)) (node (lf 1663051) (lf 7600923333064909127704) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1116998268758130752) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758603405) (lf 3359067) (lf 1062964973599031378) (lf 13758603405)) (node (lf 1400973) (lf 963877535526600768) (lf 129749620326436) (lf 1400973)) (node (lf 12470512453668770955282) (lf 9150449837458353291292) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 666607518017028104) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268876933) (lf 3506559) (lf 7231871349203642138632) (lf 10268876933)) (node (lf 93694038668630720082395158) (lf 7600743184681767469072) (lf 7231952432688632627242) (lf 93694038668630720082395158)) (node (lf 9224371956933029609626) (lf 1117005965339246632) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255135803) (lf 1044912086343999500) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 1135014318682636312) (lf 7231790286609372577804) (lf 1286173)) (node (lf 68723570860061) (lf 1117004867438575632) (lf 8707908145663846449220) (lf 68723570860061)) (node (lf 1990891) (lf 1117015864970772576) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 134148203995172) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1677860873) (lf 3309875) (lf 1004413780731969604) (lf 1677860873)) (node (lf 1315073083908046852) (lf 13691805876) (lf 891794094777925652) (lf 1315073083908046852)) (node (lf 8634058124478159274122) (lf 9298086838244058185752) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 1135026966556016730) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706439) (lf 3473761) (lf 1062977070374420584) (lf 13892706439)) (node (lf 11745419407) (lf 123158993854560) (lf 1099005860212703268) (lf 11745419407)) (node (lf 16443400341) (lf 8265123215508996046876) (lf 16443400341) (lf 16443400341)) (node (lf 2023543) (lf 882780300131205128) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 734172510832263184) (lf 7305712368694143107080) (lf 10268893331)) (node (lf 35737953558569) (lf 702640714223419408) (lf 1062947375842558002) (lf 35737953558569)) (node (lf 14832853149) (lf 819750797209681966) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 1004410478975811604) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 927848736091652124) (lf 7231871351402665394188) (lf 86322065875085)) (node (lf 70922862567481) (lf 9150593946049359642640) (lf 9003074072938827055186) (lf 70922862567481)) (node (lf 7852564517) (lf 112162400763958) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 1004418176765280294) (lf 3260675) (lf 3260675)))))))
set_option maxRecDepth 524288 in
private def p37681 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x505e20f94168b77169c2dd4df9883a54ba2f4c5e91bf1085e13e8216916f0fe445b467d84f219f2aa3c19d11fa20c649e8830aa8b18c415455438bb21bf2430c93d10c1550644488db9206236a442c93d110954fea9c86d8aa7b0b541e8553b839e0832a9cc8ad126154de436885eaa6b20ac49855338c5e189c3a9553183b20252a97c0730c62111aa96c27d0ece1d8419b552b8bb6007ca5355298b3e1fa42da4c0d87160dfc606552784920f6ca92c1c103f5548e301864a907f229441f551384ae544aa90c261037934ae3b383d298930fe40c18372984f23f449dc93d1275308e6248d2b184e0e0c6114d2b871e0e246954c4987220e1c1c68c48aa3f034c10a551da33a446c0f79136aa2f545ca8dd51b03e607d4885551ba26a07bc88c55198c4e191aa8bd12b222607c48cd4c6580ce01140454c3198ca30c2a8ac1cd019608324eeca4113ba01f44d855138b3e1fa42da9495080d544620f866f0bd5543e92b920303de4cd26fcc5db003e0aaa1eac3f707a934d6113823103793196632838b070234d2632cd4b070a37e2628c22f047606f2618cc5118620dfc632550d802e007c045550b80ce0aaaa84c62f0c561f4a18ec2770639541e12c81bcaa0b1d9c1ea4e279c8a33ac1ed8e26aa07195413a9472881f1fbc207481191ee2042a80c04503660242a7fc3790306062404854fd84f2189c153480987ea098c20746b381ca0bda30dc61b0d660d6c2e5829b1012243a1ebc3f707ad53ee1fb876707ad53e60e78212a9ef09d404d82cca9eb09d404d82d29b4b50cc4094c45988a53d46cd838f1b4953d61c083891b7931166228c3b070630f2a79ce7d1d12159474054f18fb21e2aa13c4170cba509ca7554ef80761092a76c3f70d761afc1e954eb84ea028c16944258bf210923fdc5f90caa104c13a809b00761fea456c8f71159233e08f803d28ba51540a4482b91ee20aa142c5ff04e2233c464891d128a2144495828507221b62a74c41303e25184a4394e7915e20b644b882ca9cb175c2ec8772a84318c4a1054e38f8a1f043df82a106f608e418342a38f8a1f0415183068973169c07c84b8a9c30fd43fa826b081d537e3fa85baa9bb1a441f980e505e924864a5894d1241536e3ee84048f4b037c06980cb0f4a01ac01554d98bee00cca3654d7813651e2a3ac5f728e953562fd94d38caa09d404d828705a25346a19884aa99f21dc41254cda9561fac3e954cb883a16b42d58446a9931cfc3a687d2a98f028c1684877928a21daa62c261298703e408a54c1a9820aec15a92b0a9834c8c15892c8a97f04e4276436387e20d8aa48c3ed292152f620e806d0202111a154c27900e60c0415454bb815611e2a5cc1d1039a11e2a5bc5ab030e00ac0e58240a96b13442628bd6a9670fb43f29493293252c644c886d92ae21b2a57c22d047a0452a56c8fb1073253441c548f8e0a523aa55c7630ec217aaa54c6670d3d529e13c82a8a94b02ac23d542184f25082a51c3f5081d528630286ed0c8d527e30287470c8d52763b285850f41526e0e18548a9331a4414582f6a87316b40809438a92f02ac23e5495914224064818900a9270fc41bf949184ae1022a47c3f105161a4417b822106c952363af81c90789522e2d483f70ee21f4aa44c04d08590cce376879e842f1b2409c8332842b08541138216a8e7172ca39867aa90f04740a5548587160e146f954838bea0a12407c947101d520648a884ea8ff23544ab882ea8fb0afc141547b8efe19eaa3cc02f28ef041405f54758f0219eaa39c913128a241aa38c77f0db50a061388280850f09c401c8286a8df194c33b546d84e20a1aa35c413084951a632a8676a8cf06440a454659152245649a8914a8c71e0436d4865922619da400c801125e1b6a3fdc2d310ca1fec4538424916f1c7c0c68376835b22dc4a288a6834b06b40d28240a8c317f401f8424a8bf047c0a5545d8bfe0a1aa2dc24b044a16d4420895711f1516620c86ad023e137aa2bc14b28ab2144414c91d1051514e45b894510255146025842ca89f07c4062544d82ea1c0ca25c1a128931cdca23c83312062502a22c3f102e61c141b294438e6e51064418957126d02563b2855c812702540078092a87f1cf43a587d28cfb189c1b6806f055519e633e85bf0cf150f6329867aa8771dbc1e94129825604a412054398d3a12e2a06c5ad0d3a12f23d2c1ff040a032c120812928191e8e3d187b50f49503613c80e1005607fc102940ca83709f419e941aa86f060c1cb81bc90bb16b425c480990122172a1ac92b285b251445b48b18ff622c2002c005000650b2a19c94510c950c63c2867aa8531954a14542f9002233aa16c3b70d5e0c7a43ec80110f950ae45c8935119950a6489867aa84f1194402886a917b22dc4a2891290b3251c42c4805900a22f242bc94510ad219e43d8821926a219a0c5c9271041061e0c3818b005550960c481850055508e0c0817f0055508603982aaa83f16a423584b8a83b223c4ab8948880f0fb420342fb815a0bec16e541b825a1afc1995419845208c41095417839a074423e54158be21cac3695413845608cc109428384e20a0aa08c7bd0f6a073c1ea538fa71a1a949c7540f89961304734540d80de0902a05d40b281a00bc01991d6a81b502c89080392215502e0188037007a4432a04c2570809) (ReplayFast.packedGroup 6 0x36f4af68ddf2bce579413485bb0fda379c1f08de30f72376aaf6c4cb1bc557ae2b59512abcf579c6e455e99062227420455e78b26372466095e31b7a379c1f085630b0e544c6ef557b8eca55eaaf2cbb1099e378aab4c2492b1222844809568abc70c3c5d88de309a2377c6e495e184d61fd4ab655df84d255663f69558abbb038c40555db8b1a16eaaecc39b29c1575e20381fd107a2282aeac593093d16463f68590a96f033ca5b416f82e205bc18e887d0ffd56de0e095b6839b072c0e6802aab6f0f7cadb55d382e60682ae8c1d10425573e0e58155042157363db87bf0f41572e06f868929f2084c3d081cd0ec6572616e82e6ab8f14e404948458e2e1f4a361c6c30fa520164028844ab8b01a404655c38cda0b72ae0c7650aee1e82adfc7f92b7b212ca36558987c25622addc7c7060d56e60e095b78eb60f1aadac7dd2b67101c3c695b1925e226aad7c1d12af556b606d8165041d56ae3f6858d2ab556a620295a7aaaa0682ad2d42506f1568e3b88560ab430344064802aab3f10c4386817d0a4156760c18376ab37012407055998f1a565e41f8952ab2b07242a4559383060de2ac8c067294d563e31394a6ab1b06ec049558b82ea0682ac4c7dd080d164612f85910b75561e31284b4ab0b07442af55838c621112ac0c2330229376e6ed84cf1761376e6608dbd2ace228444b84c11ba212e422f846b1bb655fe0e185692afb1d642a4557b88d6157aabcc5fb2aef54bca40867aaaeb09640ad820eaae711bc05b557188d650e2aabc58f2aad55be134956d8b0e16eaab5c1db0ee2157aab4c56b2a51559e12495658fce101aab1c7e9080d1a0e34186f70f355586a5681fcaabf1814325555d914624a2aadc2690b7555662c485baaaaf097c2dd555590662282aa9d49b011d55461878092aa9f1a5c17b554d8c4e542aaa5d42f115554f63ac8546a9ff052c00580c2a9d324bc47d54df925e1e32a6dc0d5041d531e4568844a937018c0328240a927200c422548f844a2432a43c0190115520e3019518927b1d6449e54718ad616d2a2ec1752889516e09c86c90669513e3c585f70f191e9602487a4a88b167ca2d542787f253fa30dc2730c3550261c3948e986300dca2749618bee51c24afc5ff28c525762fb947a92b70e24a22495987ee54f24abc0a3284d1ace1f986b292ab308c618494d8b4e537a4a5c3ed29b5233e13888ce884b104c2124947807e53a24a2c65d298d24f62d0949a926b00f4a2e49278bfe51b2481c271290523de3f4949291cf00fca4343338fd60cca18cc277063109fe138827e88130fb420442f587e60bd2167c275059d0b4e13a82d285a309d41684469882e11a21b2c3f106c90a6e139829a853309cc14c429d84e60a7217bc3f305ed119620b846486c30fc41b0435f87e20d7a179c3f305e50b3613a82cc863f09dc18f431b84ee0c6a452c3ed281110161f6840488070fb4201440187da100226ec41909b910de20a843689b3106426c44e18832138226dc41909b515262d085489083229442048a3914a228a449c8a51125222e452888a90eb229443a4835914a20d2112c903044920f6481883c9183240c46048979206239a411c903104520ce4818832801b225c0064855912e215240dc8971035220644b8880900723dc40148f391ee23ca463c8f7118d206647b881891a323dc4684807924e201a492c927124921c6493887091b324f446c48b5927a22d2497c94d129523864a688e091232534448490992ae2422405c9571015237e4ab88de91ab255c46a488f92ae223a441c9571105247648e892e91e324744784895923a2252446c91d111923be49a88ee917324d445c4815926a2052461c947118521264a288488ff325143fc48c9928a23223d9c95d0f6524464b087b2921f25643d9490d92be1eca485c95b0f6524264aa87b28c3f244430f45cb9216172a483c9090b95212648385ca908f243c2e54845921a172a112c8470449210e422822490832124112480d90860892405c841044901864058060900f2034030400d900e0032401c80300191ffe3ff800c8ffb1ff400647f98ff20032aa4c49f08f90f161f783c4878f0fbc1e3454b8b42152a2a3c5a10a8d147e2d1851e8a43168c29044af8b4a12ba231c41708c5119e20b846688c3105c23044df8832137a2dac59f0b6954c62d49530aa53095ca944d2b87ee34aa04ac5a90129103e1fa840eaa1709e4a85551184f65442a82c3f72a0953ae1d08808a9231fa4a4842a38cba53aa07ec0fd054552e620f94b8a977107ca5d54bf8d9252faa4bc41f292d51862099460aa5f17ec143548d87de5232a52c41f2949522620d9488a8a3106ca28543b87ee50ea183c3fb060d12f62d684bc885b106c21645598b52156223fc41f08fd11e620f847888ef107c23b44b78b5a12da25ac5ad096912ee2d684ba86eb0fe41ba437987f20de21bdc3f906f50f661fb83d887a70fdc1e943d187ee0f42155c27905550a9e13c82a6855b09e415642fb84f60bea197c27d065d13b621084ec854b09e41524445883a1112294c5ab0a510dce1fc837286ef0fe41bb433784fa0cda198c27d06610cd613e833485bb09ec16e4447883a111a221c41d088510fe20e843e88831074220447b883e11ea23ec41f08f915862d485608abb16a42ae455b8b52156a2afc5a90abd)) (q (ReplayFast.packedGroup 6 0x3ff4351d67b02950d4e3be90050a0211547f842178efa085c7b88353067e4014351900d1b020ce47f28fef1f4217d43968fe3076e387c1728f3700725942396cd811f420b7c1708f37201254bc3c0872790a2247436a46a387f20fd439181b507610d4e7d0877d200a17d410b83f707f20fec1fa8feb057a0a0442789152d0a0cf47f78fe506a61c8c39687271a72344c4aa83b9076e056464e83df1fc63e843be90050bea3b2c1f582e12cea4024b34867486a73e843be90051fd60af41fd83f50d460d4c68946a39f421df48028feb057a0fdc1fa8d3886a7085cb42833d1fca3fac7d0877d200a0af42fa828110a222341c983531fde0ee41db8fe31f421df480285f51fd60af4140884f122a3b2c1f582e1201259a433b86a32ce95a167d0877d200a3fac15e87bd0f960fd480687530e56352a3becfa10efa18042ff8ff10a0e4032b3dc1f31fdd1df6b3d900d1f421df401e946d10a620ac7fe814b1fde07cc2819000acf73e843be803d28da214448e8d812cf6400436d87831fdd59ee7d0877d007a51b442988ad28c214047f84d818d5e36047f24ffd823e04747fe8fe52ce30fdc1fc813982721b2419b5667808e10b27fcc60728a136061fb83f90d521ab419b81391ff91df67b88fa1042e3fbc3be8fe5067a40342ff8d812ce251b4428891d2cce3fe2b38cfa1005a00e40208f372d0a3fc2b33c7830a0a40027fcc3f707f204b419b86a91f42085c19e900d0bfe1b6a6c0c77d1fca0fdc1fc812d066e1aa47d08217067a40342ff83391fde40243c08d81100221426c0d0091f4240342ff94d9050259c4775477d9fde3e8410b8ecb07ee0fac1fc83fb07ea3fe480485fb2d123cdc01c952f1096213ca1989152cd219ecb33867728ea1de43be8fe3201a0c4419f81031fd659ec6f48d8106a659d2b34c6552cd23f8ab44cfef1ff2085c1fb83f907ea0b7c7f183b71bd234e470f833f1fd60e140b08c549c3f40247f787c507ee1ef41fa900d0f3a1e0470f567f922a19d27fcc2e11ff1593eb3e827e9ff33fbc301964f008a3e847f183b72cfe5a147f88601008251b442588512866225415183e51ff21dd424596878cc61a2ab42c6032d07124421656818002000c1698867063d59fe7f18fa107f60fd479b803901360c44081967f29ea16fca36967dacfa214ab3fc09b1f4200e4435967d903202fab27cfa11dd600cc7f7967d05be0b947f19009076e17eca368851112a0f943c087852c9e4032b3eceeb1e6e59f41fb83f51e6e3baca578105177d59f67d080331fde0edc7f19679020659ec1709008acf73e842fd952f2cd2214c4278819122a03141ef867aacf30fec1fa8310acef397c1c48df6aceb1a441798875122157d638296190fbe57d2b39c1492a6a1b62b38cfef1fd640343e287bd07f20fd4804879d0f0237ec1c281b318cd59be35f8330acdb0f6c6d8566b8136030ab34c3f707f6194432982dd016a3fe2b33c3b72ccb1954a7a5663902a213a659ccb519660f74661566182925154481565f807a59760a4965ba8aa0a0ab2cc7bd0f96595628387529b3b18942224d1f923a1b6210bc3f707f20fd468f8fa11b3a3f9419882172bee1afc7fe8f711b36345c80688cf03220e2cb2a5657923a21426cecd1f1fde0fe41fa8d9b07ee36643e287bd076e0f741ed8fe31b4e32c417087a10b323672b2ac3a91fd5594e2ff86af2ca31b64b26c9332c8f2154a364d1f87f20fd4b2683a906fa3e84b238751037614d48028eeb057e114c68f870d02fa58b4aa0d5410a41593e2889000ac9b0fd47f5964b0a76591ab25d64b06fe0e1461e564b98420e0468d56498a760ea2b23c3f907ea2ec41d58feb07060e1c68d564587f20fecb21c067054959061f7875b12111b0e36386c2ac7f1d6c3c6563d807a09fab1dc7030e5d58e606a825b042558de0ed87710ab953a63ed94e8ac6b03cc07a802aac670224043802aabb71fb4aed563183821d6c1e2494d84d62532b17c71d06f558b6386817d06c958ae2b581fcac5305d4381851eac4f2154423562586261b341a44dd187be3742b11d42500560c8c1bb562189e614a2b0fc70507121cc2b0ec4cb097e33cab0dc4cb1d75558612581c30ace55842da5619871205cc3828364ac2f4f1490e81f1250d585631e8d74ac27063429456118aca307ab07c251034104de3818732826704dc0998240ac1b059c106560b87ee073c12055f98af216ea750c1cf07ad2fae5f584c3099e3a825f5cc0309822faa06dc59501b610a424f55d380fe574aad6c5952b5a57e401556098d3a040425d557381f655caaf7c17d2bdd0f1e1e396079122226ab02ce8709963a0aab1d4b105e9193e12b95628c9b19342e6864e82bf05f4386822511120d8a0a8c15102be00aab01d42f09bd58064068831033157fe30486fcabfb01fc0d055fb8eb21e32afcc1cb02aa083aafbc12d065d53a62da94e90f1557d64458910abe7108420f855aabe3073c10855ef8e1a0d8aaf6c46b1bc5578e19a8376ab3307541204de38f6a1ee42af8ddf846621726e8c1c10eb656640fe4dc98466157a660c7c50f412ec66f184cf176213046e880f91982096caf184cb1bbe16ec3dc84bb1b920354a6182152bcf01a4a8055e5ab4e1022af1cdc90b2a33026f3c76f05b60f5a6edc045293600aa6ded4e90b6933066e48cc12bc6) (q (ReplayFast.packedGroup 6 0x65610b8ec7055e040ca0d80411e82519c141885310a220ac408891d28c63b340ca8ec9042e010408182af0506214c408946310561aac0a44ec9822e4392355c10f03220fe41fa8f191d923c920cad67107ee0fe41fa810f1e16047c356945f02921b6436d819507120e3c35583df1bd11aae366967106260fdc1fc83f507120e3c6f481c10a2a158c0fe8837111e0f14b1886ab0db53b3610b8041055e0a0c4298851123a20acb3883f907ea3d747a7811f029206447668f650d5a308c36c4ecd83220fe41fa8ec98e8a2552763d41b00823d04a3396711d8e3b347648f4f1e563cf4b6b964d1ec93b3602096712da23b3477a9049209e115c785504f8506212c464811f2dae1ab42d184dca0935934b694ef588ae3bd2766d6d1008259c486c8ecd2092047cb6b9059050640ec429882b029607cc281904ea1b30104b38964d2daa3b4c86c91012daf5b5c14156d587f20fd40dd875107615b4608784571db93b1e10b82b11d8e3cac0878edc9d8f085c020967104e63b1c7648f4f1e7a59347b296d7126959361fb83f92da13b1e10b82b11d8e043cb2656d18d7e0cec198564d87f20fd477a8f251e321d1c19d83aa9d8f085c15880412ce251b40878ec72dae3c2aa0dcf4128ce59c410b8ecf1e8a42047bd803d28365b54b6896d705060ac4b2656d78d5a047c20c821704e60fac425885310a22324415891d09ba137ca2f81490db21b6c38181750eb215a40e182450fae1cdca26894100aa225c11287f901421522b68c103007a3d14b688216adab040c189803d042e402484c833b207a5b46157828310a62044a31964d821e3bf2a31c055032e0212a0dc2e52126417401e967121020fdc1fc946d1096214c428884f286620ac48e89152052426435f833700260084a2f81df03e60384843848920f6506c16f9014a837195433d83df054540a635694629e83519c10b83f707f2506cb5195f70d520ce47a08f45207a0abc1408851123a417484c82e512be424a7abc3dd0da93d06020964d07f25a8c354941b20523d947a086db0f0614147ab502987f20fdcafb83392d4617442ec941b2da240a439196d50e460fe41fa96d7207606cc4aa56d78d521c8c4af85d10bb20b9432590faadab192c880569f87ee0fecb4f50298082085c81482af2d995b461fc96a30d52506cb6886d92da7115c792502987f20fdcafb83392d461aa418986d920515b461fc83f72bee0ce4b5185d10bb21c8c325905307f20fd40b08c22ad9f1cac36c5467a8ce010410b82b32d9b0a0c1a98852a8cf59c484084191e8a085c30c82b304e60fdc1fc83fb28ce0cbcafb8331022e00847bd86a90bbe00f416e8903202a212c464884909be195432e8541212641ecb64c48b1f41519e10b82b305023d1442988511056247422d8efd05ca424cb38908107ee0fe4b649099067a1afc7bd8337007a006c08f8043021e519c04656cb87ee0fec332969ead9359c484086ad12be4172b63c65512b95b162a18466ad8721541404f03a90219da10bcf03042e0fec1fa96bcad83028c32e96bf89461192b5ec0d706215aee04d8853103251e2861c6550ca64084b4e90c2ac8b0edcb404217842e5914b5cc3fb07ea52bc18854b381e252cab47c03d2d1e3b72b5bc77f1ee15ad63c28f70a0530fe482c941b20515ace1db90149e07085c8008f02ad63010401a8ee4ad5f177c16e50e5823e0fdc1fc9671066e1afc87256ad8a7e1ab439186d8ad57026c04e90152d3a41eab54d6a90bea17cc7da56a9a11a18047e956a7910a2032b42c5d70d153c0e10b96851e055a961a583432d470fdc1fc96a1825a0cdab25d44703393116b258d16875b1c8c62283ad207959be3fc8813017542a61fb83f907f60a9400d83370bb20a9a804c3f707f24264b37902c9e074024781908d215259142268f18ad3f02a416e5075813602fa781d0751e06591477e4f03a012112cb228f02a0eb4024229845920e95a761fb83fb2d3719bc05a82dcad0b085cb4283fb07f2173415356999092212c1405697801e10b2b42d685042d5a56415814aad271974232569198e65a36b468e00ad1f00cc0188f6aad0b0fe41fd9684ad1b0e041c48e44ad0b5a14216568b823e1ab426e56898bfe0a0a5acc5a501e20892426cb5907062d6a407c80f109a0a0ab30c11d2cc15a1600782a4acf717fc880567591a2214ab34c80310a5591e28085baa01b1f1411a84f10a021572804c3f907f640163188073055940061fc83fb29f93fc601e81972cc13e8633194969ee317eca3694812879085e10b8f711f4214247f84ffd811a3fbe00c80e09f433e847f5c0410c0251acb2388ae9fcb212c429884f285a206448a8465017e132433b4fe3813a3cde4298eeb9032030a70fc5231b0301a4222472d8146197423346a3813a51e210bcffd0d46400470f8851123a3e8401e88531056052c77582170e5a403210bc2171b021b6c1f08fee9dd73e8435190010c0217fc7f8850d2019387e7d0803d04e251b449a85ed0c0217ec8068ff12012387c24696668d473e84138872d201a24d47d08ffd007a214c41586a29c3f3bac7d0803d1c3e17d4802963d05763fac765c7470c99387ea368fa08e5b3e8401e85071fe21804396877d90a651b2396cfa10c0200f41a9c8ad28d5085e1a990011f421df480285f5042e00f4a3688531056) (ReplayFast.packedGroup 6 0x454c332913e824b011c01685f71f4a04941389144824b17dc32886ad08321c2409288488e1300b42fb8fa5008e212c49a9144852f5a7cb404125805a17dc7d280610bae1ab4023800f0832232426e8517088a04943fc84352362506c0bdc5012365049604e919880c319443568047009a00b400784190cc619bc4038313024a44848a9913f023e17dc13a809b1f4a2084a7a82d102f60184424417b808e244cb584061883223243fc84df09ba05ec0768297086a52344488060824b201c189802d009a011c33786630ca21ab420c82710bfe1c24a36811f024a212c4288edf1db644e48929433109224744af94d529ea1b6c36c86950eb61f5c380890f11220f12403c047009a210c3848127023e449a384c5ff001e00b402386ad0cc619bca368851123a1b6436d87d7109e245413886510832212c42488c90bae137c26e85a10a2e1d642228ee312ba1c2428091748e131c24138809b29aa1fe41f9869502f603b414b8435100e1eca771d179236e026c21a87f89087003c016804d008e19bc33186510d5a3b9c8908ee322a644fc8a0811f0bee09d404d9665077e20841688843122a5ac64ae96818a02453a421c11f0d5a10644668827120e1ff426e945f02f603b414b843503d2210a410c5d70ca21064435882111a2200c48384dd0a2e10d4b405665863e219cb325681888a4522b38c047009a00b489d9155023e59c48ea85fb2d6159c6023967123824554026913b023e10a401680110cc611f42a096811192137c2e096b1a0b24682b40c047009a44ec08f802d104a5a040a55671808e013489d802d2ce25a7e04e811f03e2150c0a58825285a232423396958b92137ab40c1f12ce314048e74fe5813a194c7f255d78c4a110aa67c14b28cf20a440b4843900e210aa31d4572a5d506e356811f03e2150c7d0d45f09be2324412491992ba07c47d08918a1cb111489750d983de517a843c7650ab141660f7945728d9413e337847ca09304140624ffd813a02fa04cc419024a02643fc4fbb837206ac1204fa98ca61a9433b4465813a194c2324fa5a05207bc4988fa19056517a7b5c36705553d9641681489e7b1c7cb094f31807200cc88a4f2b85b2075c1e84291824e0c7c148946c9be33cac2e08281109650cc43b8df09e570c6cb40887d10a209fa764c03d076e04741698869286621f4425831f0b8251b26f8c31b0632172400582d290f701647f5887a9bdf1804020946c9bd71014662873290f701640ca8f45205a085c7bd8deb069e40f408e803d20ba37bca3685bf0b8217ec84996cb202a0edcb1e831f051621ec41082ce9bdf40b47bd811d007a214c415814903220fe41fa83a907621bd41a44deb823a00f4172909305be17ec82e901528da0edc425887706310a4643b884a851f09cc1478291292537a612495d69b63049c35b84de9b332d644864d7780160c7a662c8a3128521fe6bb887f1b310cbe1fc83f5075101661fb8fb1032a3ea47da8f31065e016416f8fa5076e0fe46cc821707f635dc43fc28b1a3101667d88fad1f5201647b5833f1fba17f4357887f1f4a5b2cb4f8fd70ca236c2440c91d122d21fe7d6833f1fba17f47d88ec9076e1abc18f887f10f621dc468882112561b6c3c087831fae3f341518fc12d9215042a684df1f8d01667d4813d00b20d22288c24f0811027e3f1840880b3047402c85c1209101667d8811d013e3e941db803f063e220402c409fad963f5c2fc8f2a80b322bc2128f64801b09cc04f8059001913fe1fb83f907ea37a46f883e119890d4e6638df307b637aa197cfa9042e0d3c79887c5046a0cbc2e085f90bfa3f5c7ee96cb1f4a0d4c6f78f3d1ed613fc7e38511024e3ff47e6855d063a3e8443f8fc111a23d3e2a184de9e7b047401f8149299e0c726f7d6cb1f4a085c1a783f707f20fd41c78def1bd10d4eb658fa506a637be1db8fb086a70fdc1fc8d990dea37ba197cfa906a63dac1978ec9824e13d47e3432f9ed63cc479e8ec9042e0d3c357832e9e7b5ac482c81b301253b262858fdc86a73ea4798811d007e41641a981490b8720a4455946a86a73cc40cb8ee500863d3c03484491f750cbe18e835310fd06560ca85c31f6a3cc41978f3d1fba0cf47b58ec9209d416608784571dc9413e7b590499e563ec27a7c191032e02347724f2b807e51ac457882d1e553cf60ca8f311eca0654b388fc70b863cc47da8f4f2d463dac79e90291f613ff6249848b1f9a3f04051865d0a86137ca1584669e9f3d942ef969f1f4a1954b388fc70d5a3ec46d8c7810db624b448a9474865f59c41fb83f9065e57dc19881170d7e36c277acef5123219ea6d8cfdd1f8e3ed47b58fb11e9e36c47b2c2e51fad3d3e3e287bd1e830b943ce4db1807e0fdc1fa8781205236c46df893107b65a5279ecef51261170e0ca85c30bfa3ed22e1c1952ce20fdc1fc8fb51fba1afc19b8331067a045c7e38f6b007e17cc2fc85c10b86085c13983f707f21afc19b801b1f623f4c7988fd72d963e9479588251192137426f85170a825b247e080a30ff2017c6ce8fba9e57052c0f985031f9906561898217032a18042ff900921320cec19e903d20ba3dec157803d1d9258f4429882b029607cc2819086832b0654b3c4f0b90aa24d277ac8ad28c13b360218ffc9d8f17442ec864a8d570104b664195a8363d040ca96d11e55)))) (q (q (ReplayFast.packedGroup 6 0x47436d86d9048a070c0f4831f063a15a42a383df02e6238c474888511262104b0c800d2b71079688285fd28d622ac48e88af105a229c43b841309563b442d585a91916437421094bf206a09dc35784ef21de13d47ca88e7023a1b6412281e5063a539c2b586daa9cf169c2d5859d0b5216b47538e9702fa58a407588d91019322e88285fd28d6229c46486ad09be047c7ca8c8b0a0a43baa18c17504a21f6caa385b49917322c882506f87225132645c5fd28d61ab425588ab191624742fe81910b4e16ac3698fd58e4614fa255c4ab1fa9146632988cd285e22e4455846700021092255d4e7212256f48778519218e12ac2fc8653008210944548915286241baa65c069299556c602a87f8a9cf141c88284f121ba1ab428c90c70a021424a7390ef1f2a22ec2a1811f2c05539e27890dd0a0e441428c90c7095619c43e187bb0b4e16a428090ef0f36150c3bf94e7097e3ae2a73c6530a861182a31c5ab0b5a201a255c4ab2b623d82502cdc5196e159c6e1451b823a0522255c4ab0a3613cc86e451b8a06141c28590ef0a32431c2a194e7017208dcaba90910076027420b8f3b0b5616a42d68f9503e2047c5028cef028a209421887f9215a014422044ab8a3643bc28284ab1f2915c608f8148895712ac01b8519218e027406188171052053228dc519218e0274a3185711f2a07c406188171052146a2b8d4630a32431c882809d0a1242442fe857128d5518e01b803b2c223e5228dc03703e2053228cc51921ba518c28d958389ea3e52a31c5ab0b5216b423c84770042177c276451b8a363d842d585a9083e146486e94bf206a16b4a3190ff0cc6120c243847f212243bc010894709da1af488254638a363d8401b96652046026c2d585a9083e146486e94bf206a0474a319091090243bc0f880c3102e20a40a254638826146c7b080370b5616a420f851921ba52fc81a811d2b0653ba28dc5ab0b52107c28c90dd297e40d408e85ad2d9252ec87f8489090a43bc84885f928c514662d485ad0a323d84b6494bb21fe122424290ef212217e428d8f95023e518e01f946b115e20b40a281f320dd146e2d685a90a323d84a5d84852122539c0d984571e391466a7385191f2a146c87f968121de518c0b0815b20de1e140fa8cc2a8c7146ca3196818a3214147ca567181720b9ab32c5a90b5a19be05a866f08fd58462849090a24f1afc19a4571915e206c06181f520dd146628c90ff0a37243c2419091089254d48564519806e047c09e84ab0a3242442838145104e23bc2809105017208bc11b85ad21de083c3bf961d0ae1146601b811f0832449ca7744ab83de41ba254c51b0a3212ac254948ea9cf539cadec5051f2a140c88284ef21ba047c28090912b6700fca3095839eca22ba077c50d0f3903ae07580ef0ff132462d68c7f1922131464a54e7ab06539cad985a721de16a463a817b045e08dc06f820eab07142cac155b3a1de169c2d494e702f608bc11b906f04261e14ad8c2e521fd560e87794e7220a169c2d4817b045e08dc83782130f06037c63a55818b5616a476c55358b5616a42d6843f0882175c00c847ea9cf539c3e187bb0a161e7aa73c7c30f761e8483790ef045e08dc7ca821103e61a2460954d58f861eeca49c6f90f3d5236a9a86daa8c71f0c3dd87a099171e0c837417b82f6518c643856b1915518e2b385691921506e0b38210a36307c467151799db214528bac0411fa945062d585a90aca15ac67b5127a9ce0512892c11f0d5a524a79dcf3b0b5a16ac74885a7097e3aba79dc4cb1e75439605f88150ff93cee2d385ab0b5a3ce674784c11d5d3c463f384029e1756c43c54ee3825e13b2423c8471ec13b6e2d585a9022e047c08e8f531e761b242764ed9884252fa62ac30f0765305e7a58df91e71243e2d485ad1123198c23b48478b5616b422c844b1db23d2c403c06908811e3e3ed878e8e131c0c0ba87e3071e102444e883111b224ec0d086b58a42114c39b44358ee2076c1eb443387c20f7c62a42978fba1d64ad941e98d6a1d6c18f41e180e6560a0bdcc172c223062092c2272b0101863f8955a80b759c4030805b008e0134890811f0d5a10a4016801102f6452c23e854109be234c416812482f7011c0269121005a0a5a092d0d92289016e0309671024a05ec02d85ff0d5a10a4023802d002254bca31884b03e2232426f854108fa14047f291bc80b700b409296710bfe05ec82c82710d5a011c20c8935119e212c4298851119220ac48e84df09ba517c36d86d90b4205d40f481e103e21f5c3ac87030f1a253c4a888d9112e14842a4809d1006016c11285011e2105ee09296710bfe01843568429008e0134016801128da212c46484df0a8211f4898854302f50496b38804d008e047c2ff86ad005a51b4428891d0db604943c1817a824b0134023811f22550186b388047009a00b43288061024a047c8909131124e212ca16882102f7140489a4125ace201843568047009a00b40078125224244c413885ff013a56f42eb86510832232442487f909ba145c21a90e4824b59c402381250e12201c78588070bfe011c09287090ca21ab420c88d3108e1374219800f0bae145c2228061008e00b48d8969f02f5210e17c94a6900f011c03086510d5a452c40388cd11725a04410c09d2d89201e02384df0a865a02384c27104ea) (ReplayFast.packedGroup 6 0x19c7b54639807a05222e3d0311bf23fa22e1c6190c2e3fb4b0d95810b863bbc31c80310ffe047c2e347ff8b5616b47ff8df9214518e631c8635297518e630c86171fda1eec3e48635201e1d4c3958bb10c7206b40b096028c731eec3e486350ea6170c2d385ab027a314429f45c38f76169c2d587c90c6a18e4a9a86392c3658a43ff8507291a560430b946321465a0c08f86190c2e518c7fb80670a0641542e1814b03e2305c80ec0430121170e2de85c28c73586cac0861728c6428cb1487ff2d06047c2de8191029220a4428863905064072b41c03d203958a60d99602ac37186430b861104761f241bb961b0ffe58a47fb96830062542c78256838c32185cb148ff704761f241bb86112a16586c3ff86170c323fb4b149031023a3bbc2e3c1970c2e18642de85c708b20524a46882b0a0e24c4b40d6cf201d58a63089610ac37186430b96030366116c77756118b5616b421f4eef8b5616b47828df91ddd580e28586350f76169c2d587c92a6b1d4c29f4fed8b5616b48228df91fd9305e2d585ad182d531e15982bf1ddd211e17281ad02f2211c2848f48a03b16ac2d6901ca977142c0d64c658362043c63251098c16012cb4150738efe1a943394efb8b5216b4055847e9d7716a42d68485297536c688490f90f0a41ca454d0cd0a86438a3fdcebb1a1905e60bc947d0ff6243c241800d08aa3ee23fdc1792cca0034a9a85ef0ff61ffc7ba82750caa22a427785030a023e2c7cf8f7f0832531a454c7fb02f259947ba9535001a3e443ff85ef11523e7c2838efb1efd22a632a82752c061dfc7bf84f11f161064b0847fbaa6a51f40bc800d2cca3e9c2828fd10ff614247dc47fb8caa026c2f784130076580c7f084f51f9653bc3fd88a7115e22a41da88c91036245478e80c30cf63eac2b48db08da71dfc36954c78d5a531ca7756118d5a51cab01c4132d8e5194a775535801a05e4a9a8f9aab7b1ab4b6755b98d5a1b62ac1c505093d54d6a9a90b10896142484b4efb9df6112c7c05547903641d2a73d6271dc13aee75d85671d8151f60bc96652ce2003422a85a902f216b4331847f012e243c24184ab001a422ca3e881910a60a1aa3ec039018607d4830510590ee0c6a856c4a3122650b42325039a8c63efa770c5f528f905e60bc85051dc1407630c86171f473e8c6fc8fbe9f2b095c3f48409292a54a2770c179001a3b84280844b1efd3de60dd853e9dc305e40068f8128c63b8428084591efd05e60bc81ac9df7518c22c8ee08fff16ac2d686190c2e3dcc6fc8f80835b00342278f8128c6116c77041798a1242b47bc800d09ea1ffc20985f3007605e40d690bb21a21ab4a3588a71df621241388fc49df716ac2d686190c2e3fec6fc909e835b00ec00685f3013a06b422c8efa835b00ec41081ad28d53bee00685f309ea3c3ca31946b2146229ca1696be82f313d40bc90bb0ca6197487182e1203905e68568f790ffe00340bc8efb08b23c2277dcf7902f242b43ff800d28c6112c84f4179a15a3de43ff803b001a17cca3588a71192172405c87bb0b4e16ac11782370f92150c7ca84df022e05e481c84591e5201140d9853f220a1d4a0bcc5c91ef242b43ff803b001a17cca3588a71192150c26f84d902f250b404e846311562474aa394e70da61e0c22c8efaa9cf1caca7381b508b23bdaaa3c0b90b5201dc0d986d90e4a1cac24b8c6d033e128c41788d50a41539e2d385ab1fa91ffe00685a70b5641fc84e87ff0e461cac8489040a91b16ac2d686190c2e45d67fa8df920f143fe3c190608fff13d4842800d013a1eec3e490ff0ea645d483c84531e0243bc7fa827300be523481787ff00723ee2a46c045036a02e41178237025a44128bac1b509ea421404e80b90b5608bc11b85ad1bf211047fa800f00a2006c03482731e0200bc3ff902f220b0ce4109816a8fff105c7ca81270ffd43fe2d385ab0a7e05845d850ef808a06c486ec0670121403e2d585ad201e37e485a4ee38b5616a477150c7825a0cd2856c00d0a1211548455091836a14fa82ac5ab0b5a186430b9035a00637e48534f79801a142c7c38f91013a3dbc01c828710a6206406181f51ef10a1e2fa82869f2b150c6d84f1d8d7e04b419e833499df07d406144ab890e243a006ccef2122003425581910b4e16ac2858f950a7e1d2482a81971e3a42b40349034a15b16ac67790910b5a110481ac4492159408e3978f619276242a677c5070019322e24494ba92331ab4a46945e801b44143e187bb0b4e16a400690911232140487784f121ba322c2428491218e43fc3cd85430efe586c75c4c8b8b5216b4a5d90c70a8616a42d68e670b4e12fc73d4919801a42448828c8b28c642b47b085ab045e08dc2d485ad0a0213c428490ef21ba3e5410781f11232431c2a18cef086233da48cc5091f2a13c486e850121de16a42d6891908ee173cb334ed18b5216b4251854319dd246601b96650906408c87f86551231322e00690911e3a14048778f61047e169c11782370b5a14247ca820f03e204540828b77097e2df23ffd42f0ffd00368ba91050bfa51ac455891d001a1ab464586d8984f09443f085b5184e1cda645c7230956224e0c881e98b4e07962d5853e801b079488285fd28d622ac48e88a710ee22bc2558ed10b5616742d490dd084252fc81a95830d5e20b42fe841311ce)) (q (ReplayFast.packedGroup 6 0xa0a0d1c7510c99067e0d18219033d5c8e44296daae4314fc2778528ae3f1f8cad4571d972e2e442628b94ae370e44631571980de0aaa699cc2f1a920e0469955a9849e56a2b8bc073294d393672684bf1cb15c563a483b2a8931c14a2495d2ae27093cb88c4052e1f331439b570d80e2149c222570b8022006404857098e0a5c1e0b9948eae0b019c032837aa90f0044a4348b391aa22cab81c4310a415256094816aa7ab114c22c93d4914b54a4a4a88a4ae0304cc27640c582c20d2a060c7050e6d0006062800101815bfe03495d69ec33d8439b56fd9276248ab7dc25b04195be60348442adef04747f64f6b8ba217341b38f6b00360cda3d2c2790f49203e019880e85231adc148415f8b46057aaa4c6672a915b3e2f896cea7a7094c9e94cef813633ba369c5f70da55bd601f946a9f4b17dc7d25049805e4122b30c03d2cc158ae125962aaba70934ae956c98c425b22aa0c24b2a81402e2b3900aade700e414156f1807a0a0a86cc03721b15bbe01d946aaddb17e4a1e4fa98bde3ea25acc3f316b11a0e2c98682a9330fcca4c56eb8fc2256aaccc71f2b313cc60208f30ac630f7cb1855f984be57e2ac4c2492b1155ee2c0957aab5f160cad754ef882653ba4a2c275128924d61388934914b1fa445254eb8fde53aa803c0a9200d5ba6b7496eb15a60f6c50a56eb87ba0f844f856e9956e2bbc1ef89f4adcf113c22a92e2adcb026c32a82d0adc7153423e56e18c0a1d14a8c56df8c42188c3e948438c4e210ab6ec6072ccd5b6e3828362adb30b5421a56d783a215725f2cbe5099a130c74b4be597ee12fc5f256d581060e14b0756d38bb6174c32256d18c8618f451d56cb80e211025f4c2310452083a5f3cbe917ce130c2678e9a97cf2fa45f384c117f95b2632f86030bd52fa626684cb097e2fa2b62c06d04812f6eb628bdb098639a2b62c4cd097e2f5ab58d6b12d7f13342658bdcad632f6c2678e80a7a71004a5886b2a36b096c07a8240a3474f4c8d191b5089e46aa8d1d1a327a7115c9e951a3a36a468ab4fc399054d5a6622892eead2b112422a93e8ad03186414c53d388b611449e951b588aa11248da5053842e0acc1579052901f0ac44078084acbb1b0c19a56138b5a03e412055bd849e0672accc4f32c2555062b385b4a9cf23bc46654cb87b632f2a5fc6990bd551f62ba846b2bda515e2dd82270456157c3e0885c8aa302cc2a8847ca2eb1ee43e0879aa13f16a4acc502784b60354a61501b84ba528a805c1c32015403e12581faa017092c0fe41378fc204da7fdc9051146524248cc03d12313fc68689665204d3fb6357831c9e9f047c7a74fa39192137277dc5ab0b521af42764eef807a515c1414c179e6a07c47e8482191aa24da328c0430ca11ffe7e881f31f651946033810f0115170e2a19695104102a622780a90b8517a608280bc8b8716ac2d68fa2815318d42e181ad015213d43ff40a98c6a170c0bc8c1701523bbc01985f504e216f420c85e9201e1ab47f694e70ca23bec80d909e9fdb170c31a8179182e16ac2d68df905ca17a480786ad083218d42e18179182e02a477780330bea09c42de900b29ce19443298efb1ff517a62e18635035a3fb428985e89fdb02a422c8eee8bd316ac2d691748b87532c0548eef00660afc2fa85ab0b5a0a0c425885310a221dc464882b123a3fc4b2e814b28fa3fb40c98df90bd2170ca5f87ff08b213c483c54bf8d6e0c7426e962d0e1a55022f4c5ad0b5637e40548eef2b020d9c3ff85e908b241e4283900f297e1b6c26f85690a02429aa65c11f023a532c3ff86c90b8551f67fb841d01523bbc15f80330bea0a0c428891d0b4e16ac7f8965d1fda064429f87230e92403ca5f86d89dc300cc7705455a8aa18e2054d46320c6518cade8c171f7e02a42ec86350bea51f2aded4631fee542e0338fe8a8fb51f4a659059807a4162a65c5ab0b52045c08f84ed0ffd52fe2d585a90d5a1abc3ff94bf0b85406e32e865320360b8c8584c65807a171e14186430db102a6a658fbf18ca170c2e38fed057a17d413895810ffe1064a6585bd0c6a02a480d968120f256f460b8ebb213e1974a8581ad0a26403c3569698ab7b532cb40907918ca170c2e38fed057a17d4ac087ff00720a0c428891d0a0e56f4807568198ca170c2e38fed057a586e2fa86aa815331942e185c71fda0af42fa94cb1fee019c13c86352c3605e40d68c17008a04b4054802b08361aac83c561ba996599484f950b08aa41e2a85cc650b8656043ff85c71fda532ca8585070d5a403aa85c41b057a17d401e828310a2247442582712b021ffc20c8ff704f216f442486510ca642c430585eb0d7e5a02632d4cb1fee019c11d87c9062631941bb82aa98cb532c7fb950b2b2231947df561183760242a46c4bf1ab93fa6021810f011d3196632803d0bea0ba47fb8fe9182e0be480d809b28da212ca19887705a21724b0d4fe980863fdc033810f0376022a632cff70c6a05e40d68c65182d171ea658fe88b8716ac2d685c68b7b185c30c86110c6a170c22a948d2c223fdcb148eef0b7a5a0e28481acac5306ec82ac04721b916f601886170c321154a4684f10ffe186430b8455291a1844b0890632c52403c2de96570a024152b2bc1f30f062462b14c4550a0e5232b0dc34d06ce40c408e831cac07595c1414fe99fee) (q (ReplayFast.packedGroup 6 0x190c3208c928e13093c38458638a5a10fab49c0a32d2545968b2914f0566472ac30d1f305624812c2fc267081d617615d82b12659616e15a92bea21f443c159911ab0b347cc15c91e8b0af4be415c92b8b0ab026c0f880bcb0a7508ca905847b08e0ec2c28c5fd25fd613e6148d57071e350a978d2f105724ad2c26d2bd05724bf2959c05500ae4acac25c48f0f353d0637c87c10f723d02c24c34b308f0d9c1a458458bea501a95dd2bb22b6454489e82b72285456e8ad82bd055e459a8add15b231d4aeec2282c1056a0aec95d5845a6524ab415c92cea6530afc1589328b08717e42f992fcb08317d42fd860127bd60fe31594a6b07b18ac18094a6a2b70acc8ad583b8b020772c1cd1770566455ac1bc6ad0db560d6c1a919d228a0acc8ae5835b06a4b7415c92aeb06b0ac415f9336b0671884c18c6030c9160b6277982cb05f34fc1ed8ca6b05b0ec479e853eb057351c65283db1a7960a657f982789962c0ac12c4c11a9d608e32186411d0d60869478457226d4b0e96182b9057e4aaa961d2c305624c32c01d80322e211548bb580388b6600ac0fd81f233a11548ca581f88b6115c9d8581d896252a2b27c09b2c9d5ebe01e8f709a133424bd7414f8bc25f1c0a7581b9c86132c720581999d21304670414f84c20454bfa814eaeff054cbbf576daeda14fac0bc455089e4e4ac0ac75f0a915ebebdb97aeb027095c12789d29c9b070c2b3900e9c9739342658e4ab02317d4b92580f8fce1022c06cd051c670f6c719580b87060e3c62558098f3e601e282834ab00b38341c08c8cb007115c9b9580184fa52fabffc16706955bf6b7e86a6affb1f9c35357fb8dde1d4abfcc46b096d5fde3f386a72aba5592bfac22904720452a49c7c10f72524a62cc901107a16d462c9527183138d631e86a69a135edc12782491831333e68483dd07c2333a684ce3507b63422bf9c0d70931565e3ad81c12b2e1e32b9dd73b066d38ee19b834899a738ec1ee83e119a538ee68783db1c755f265b88bd48f9b1f3c3e6866905ba5f240568240afe315f43cd57ef82ce0852bf6c1672f0551c63eb9470afd7168c381948e977f04f40ce4b7196e22dcc1ef8bbea83b5074adb57e98b121e7abf3c6e70691221e438888696e30f741f08b70afcb1f043dc858929255f8e32f868aafc31ba41a157a18d0a17aa2bbc5770f352ed619097a107a92ece021808c909b2ecc426838f07122ed25d9cbd316d20e045dd4b6f97660f845b757df8986335abeec2270b755f6e3e087b90f395f6625f8becafaf005401180e09fdf003c7f757d58426141410657d382a60832be8cb01097e2bd2be7c0390e715f3626584c118f136f62b58dbcae771f3c3e681312e755f2e0b68378af9302c4bda57c78bba178c34f57c18fc6101272ec41d2f81386666d8e1907be3972be2d7c519da332e1ee8ccaaf8b5d5c1ed8e289c5b0f6c71657c38f821ee42be949286bf05cc1af57c1883e1784bdfc0f9096d36be6d78dbaaf7b1f843f18e58ae231f8cb8857bb81ea01d2baccc4f0706318ab3bd7592ced5c4e3f19712af733a242b58ce8af6f095c125825118215ed633482dcaf67181cbbe57b18c5210fabd5c5cd2f55386e7308cdd07be386a53dca7b17620e3c4e057af98c2091466d57ad82d61452bd5c5cf0d3d5ea66f283e1197d5e9e2b48e7aaf4b32b41f08d7a9b5f32fc1ed8dae8bc3176c2f057a3814e029412057a184620dda35ac38f0d695076a0e963eaf3f05b41bd4dc38aca370abcec56703865112bcdc4212c6e2ce2bccc56b295a58aabcbd6fd0e69592e38181752c961cdabcac57d03b95e4e37c879caf23188432455a9803a110aa20c28b22cd0306a2080c0829f06f40a7815d2c69252e2ec85df0d3d1ad60ba8703049e1f8c1f0894b2b52227446c893b0d695c8e1bb83750312529a406d72310195e3e47e85b4af1b5e341bd45e18bc21a7abc6c23107b15e2e272846b0ab15e260e7978786420f52bc2c0d52f07165410a578184f209f41ba577f8f9e1f3410081632c6a0902bbec6210c8952fe34d94beaef70ca41ea57798b1e556a386c63d0e191b2613e84210d9217aabbbc32506ed1c361c180c089ab1c340be87c10f8e236444284d4abdf4bbc22692e68e7317ec14144d58a3e57bc26a83130d951cd639c87a70e695dd63818736aee70e1c060577184962dcab6ac1732da9565eacb81faaedf165424f4dbd9b7a58fabb6c4f10a515a56b4a93e1089e4f5abb5c5852b095da6b258732aecf06341bd576589de1582bb1c2450fae15ac6de878eaec30e743a954ada95a16d2bafc069096d5d7622492e6aeb70c841a45759871e0e04708547fa8fe0682babc56b07c22292a23c1730712511c060575582ea5d32ba9c3212a095d46118837aae9f05ccb6d574d88625d2e3818520ae9305cc0ce495b8c7a256aba3c45908a64b8aba2c04128d55d0e094818e9c97130472557418e0a0e2439b573f8df6183ab9ec6fb084e183ab9dc13504815cde07c9736ae731c140b9944aa88f511c0d05737814e02acb09970d096d5cd6271853eae670684a238732a453010401c9228ae6306341bc495b8fbe256ab97cbaf0986373ab96d1d127be11349f3567facfe213aa21d4432c595cae124972987c2252a470c8e1113555d62ca9574ae4b00e4b929074ae4f00e40009725acc6) (ReplayFast.packedGroup 6 0x16942d0865308c13e7615e96f09ecf02742314f27b1923e747b3909b007e115c22a84491e4e440c85986251b02148c87384db285e22aca3586011fbd3d9ec648f9d220e3c9c22d8451220642cc30386251ece003c22286070a5a19127b3c5a10b3e433c278850121ee3d9a883d8c91f3a011cc67910731aa3d9c86785cd0c0e440c22786a5216601a46c0852321ce136ca1788c4a19f633c88385a50b4210b424284f1219e439c32984612856136a462c5a50b3e23142698103011d6356c648f9d0b42167c28084f121ef43dc87381f109b6634ea73856eb1a307c42b744db8b42168c08f84dab19f16942d0859f0c1644242168f67091a120c87b90cf03e202742b78463285a23aa097c12f00556336269810331396326c6498cd1e4e1124af390b2b19b115cc64c5092135203e02a84cf101d0c7635b831cb18f1664c4d44678ca6119a882c7810bee19d2406c2af069e09fc6f8884b0b92441208cc11b02320474406574787f21c543e9506f849a01f4837504f816a413a9b9c07331914dbe9b7937308a645c2af7d8c72e8e57bac65cb8700fe3082c64c6310885631e8a8914708964522c62c08301022d5abc5c5d70b9e192ab28c5ff2ca133d62188e988d8b10c467a46c18d8a1b043e946b98d761ae43e94bf58ed25e2a5e1cbf507ba2f0aaa7c0f12a9d630e1f08e4c8e1f1c4438785eaabfb20c4afe58c184a60e04af495d2af4319fcbd058bf8fe60e8c80d58bd874a19321cfc39f2b25514e11c84ba88cb3ff4a298464b1772274a48574b82ea5d2aafec24d2bf962e63d384088a8b0e3ca48451f8d2e0fcc2d0889d1142226446c8b591212151428f58b7804611f2c5ac3e11bd162ce331847eb16310fcbd898af8c5a1f4ac56d6df0c8962ae31e8d24ae5f09e41834ba9ae5e133c2608ba8ab7756ec1bd406d80da11029fec253080d4fce9f994030a864ff2c54c1830379629ec4f84b4b14b18f439b55a98bba56a2c51c15b04216286047806300d212eac4fc44500da2172c4ec069011d5c3eb878408b1371a243d15899845608cc06996fb2fa6058cb1a58978742406ac4ac6ed0ea5624e37698918b2e1e8ac47c6f90f45623637787a2b11704f4a93414d815200320a3c14d0006051ac44c6250c91621e13882b100aa59a6b34827e99370f7464d58858c1612343454e1787160dfc6264cd799ae385c1ef8e509c3332746a683df1a7134361ee8d0c999f333c70c5883860a6002c40ceb51d8215a4682587f9aca35bc2b48ca4b02f605c9cb8449273924662ff8918a05317dc8144fa5806e3e92c21c60130855ef63ef97bcae9f0e24ba7576b8eca5daab98c71f2e615c5e318971689531694254416f82e605baae5c5992b9561e637c834ab09f613cc3f98791c8961fe1c6839118b960263f085b4829f1be40a79808b0fb0adc15e92b8a65b4cb415992d2b0f74c9c9d182b3259961e61c58c72b0ef004c00d8090b0eb5ed417358738c4261b63038648829f053cc36586f8586218444e4d3b9a76327ac2bce431c4a0f6c6744d3b9a760f6c6a1540fb0ae503c25f8e6aaf87005400e80908d3f188434f4e5d843652620a7c6f9029d256e145895a829f5f943e087b90f3e164c0a7837d03761f043dc879f0ac60c3c32f970b2f8611f428283490d0a0c2c72e986f30363e54c2b586f84fa053c0dd869b2f7e52fc6c083250a5a0ec2c2bd40f1d0161362248455276955560d09555080160b631484b12df16006033983eaf271f043e3852904621572a8ec55503b9524e99792d505664ec292ac1f10296002c05e5245a48a4954159928ea5cb47fc8f782b3244d3d0699e92e505664f726a7c38d191d053ebf2814e8553545c15481f5057e61622f0c26929850aa6c1a951d30c207bc92582b124b1053e3e087b92f26524c3428f4105520c2c6a79833029e4aeca9585e0a9270aa47a08685074a5df432f830b298a524c280982caeef0f6c7115165a2ca615c15f82b126a10aa63e087b905525e4a2f0c69d0f8e09e4c1f980d297e01bcbbb42a98f821ee437c879f0552601a26ac08323550aa6154839906fa1f043dc86f90f3e158cc1986890d0a197c6a7830f1e82049418585e11cba0b84c068d0907ae60d4c0d8f950a5a140428284d5305a60041a4582d8d3e18a48d142a98f821ee437c879f0d0a197c1878f41305a107431482a906166132c36c7c10f725e4ac06c62b054d3646c36980e999337d41c28c60990737dc1c28c6298b34c848c182b1258d1356664980d301e1f9c44e88a11062221462c813d06920c4c26a8d9119060a2c1af4cc999920f6c6f64c5998b206740b981751c116136c26869e9a9f353c37c98098f821ee4c044d4f8f821ee46a79792adc70c846954d4f8d120df418787c10f72353c377879f0ac661bc6a94d4f86161a247a096e3298a353ab71c6890d0a197c18783b10df239741878f410f821ee43e3879f1a9e1a6cc268279055260fc1b394bf2f7e0064b7186cab0e31d44a91586f9f2a350ac26d7f50f8e1a6ca6283b106f60c9413e85ea9a9f353c6aa582fb05e3522be3cc291a860e046964d4f9aa613146a7577fa9ae3694b725169a2d24d5c97e82b123a145a6bbf9153056645a2bbfc2bf3099178612d97f5024a0454a6196fb042603dc2f097c72efd61b6aae97fcb0d7020c0d058698982619e2658d5ab0cb))))) (q (q (q (ReplayFast.packedGroup 6 0x5df429a84708a9b14b429784d9086e1534086805121b619cc322977d08e3189423846738a4a112485044d98af6136221bc57b1e4e1534280908300b22324495857d0856014421b868b212914d631187170bd510de21b8f2689c318943254471a8a65c82215c42b08e211cc26cc5a50b3e14ac73444698a563a5a230c5a10b3e14ac73d442b8b4a16842cf852b1d2e11b473d41a585f25c5a086c461034a11a4793842b08aa04347db44d386165c5a086c455021a115422d8eff09a61a942d2859f126a214c46398cc89a7115435280451efa24d442789150a69118628081a588c210ac3528f270b4a167c0d284f121aa1ab402c88cb1192230c49584d32d9e116c08190512b1a3c520d2c45b1e4e17c421586a50efe136c23485a50b3e069447688f111e6230c48b893109a619cc08185c9282a3b9c0238069011a13c40dd904a88c311a4793842b08aa1a942f885a31d9e422426d877f21061184291907d08b63bfc4328e7488d311a4793842b08aa113c83b90a509b63b4a234c455089e140483b442b88d210ac22a909488570b94215846909c2125c79384551e8e41f426c88bb285e0164277908289c31154793842b08d23d1c227907709c222f622d8efe89c3121c8448ecf0b42167c432908300b22334477856f03e21382432c0690b4216742d1859f0a46387c40385d908d612cc75384ed026614e40098ede8927040c0464469885611a4248848d09063c9c2d0859f0a1213c424988cd00b23d4486a90b91f1213640f888bb11e215ba249c5a10b3e23bc2498f591e5a15bc0f98f42892723bc45c85a10b3e136485f98d11f0911a62158f270b42167c2348f6309261364865848121e614242788f9921c207c4c6980588927124c79344699e4e11a4249c8bb285e2192234c42b090a432c23484928ae32344498456d8072249a234c5a50b42028c32e84688857014422a845b0856425422a844f00a2116c21590771dfe3c9c2b8908309de13d470f90891efa18c47f980510b42167c7db803d0566240c42a88f50ada175c3ba868a8ae301a43568059119224ac2b896cf2c2240fa2b8c059119224ac46988550d5a17c40228f7d18ca3eda215c42d28a2599c76b805b1dcd014679385cd00a2181c305842b21fa113c22d90af1e42011c03485711b0110ae215860709e2436c26d850121d911863298461117a19ca215c6a508b6113c2e68ecd08563b9c4628ed389e24282462c0691b02140476981a511e22312773c4f11e193b4e29190d49d9b17b476685010d5a016446988c910aa24ac26d8c650a123e3a766c50109e23f3c26d8fc8976701a404848b1821e024a432c05909e243822e3c04731391716489943c8ae314bc048405180a23c9a26cc5a50b423d9a249c2df204901462ea85d30bda17342d0859d0b460144249845708aa112478d8ed321565be4b8680691b02148c86d86ad09b250bc45585710b8a03e4a359461005a00ec7c98f5f1eda426a2b8c5a30d5a168426c88d3105a06440d98f93007e15c22e2c08d005a51aa249c051211e113c83b845b1dfe124c2e68d810a46420c2f68f471f6e00e435685a10b46136446988c910aa24ac2e344e1abce3df2249c5cd1b0214bcb7c80691d9e17542e98493176603e4063825b296d124e2e68d810a46420cb868ecf0b3a124c84484e109b61a1c84a4493808617346c0852321061ab403485ed0b8a124c244909520fa1a947ec865310c917162e6970d1d9e1674270c10f0086038476681b72f4510de814905e821b14147be40598d5a16842d184d880a3180c02c90951f6e17b4086907708a23bfc270884b10a6213c4588819122a01447a38437099e14d633c878120bd10de2d1859f021e1934049853d0a6a2fc2028c4511dfe16942d1803900a241d405f9017000e10dc30e8ff300ce210a028c5a50b46133c33b94690b8a405c21b805100be210c7f944e18c0642547db89351efa141484484db09ea420a26dc5a10b461ab40d294e709b106962d0859f1e65043602c8fb71dce420c0868f7d09b6234c095c8551269043602c8ee72106180c84a8fb70bda043477f8033034a3d1c09580731fe60ac4270884b0505138635685a10b463ef20d2c0330d5a16842d181052a5e212c42988c91032138400580be82571ab40248fd910965362086c6ad0c0642547db8ecf0baa174c2d0859d0b465bfc03480451f863d1c0d2802b022e04ac27088cd1172118483e84b3021a04a20d2c0692dfe3b3c2ce80fb014e069480e4fd98baa174c2d085a3285a232423084e120fa045c055802a9f871ab42d085a32a5e212c7dec8c909b13b9e3018059212a3b9c7db4f6d814e5e8c086c1a5021a2eca773c5ed0b9a16842cf84f50a463df46c081e1007a3bfc7f982b109de0a0c84488530efe23cc2b6405988ae112402c8fd89dbf09a404640598b42167c02c8ee700823db478684f51dbe518445588f109de3ccc78a4f6d8b42168c7b6405980b23fac7de4f6d8d5a3f7c2124f338efe15b202cc5cd2dfe360429180591f9201042e68d810a4601a421288af10aa24d4a808f8880b301a42ea85d30bda16842ce85a30d5a1364a178519115651aca3094ef005a01047b68f3300b23f0c0d980ab0966023484dc02b021a04a27ecc6030bda17342d085a3215e3f647908d810082148c87086ad28d63f7eaa584d888c3) (ReplayFast.packedGroup 6 0x1fc43f687f50a561edc3d785a1043a1eac2d18ead1ca63aac3398deb0b461684729837d1b920e0cace8e068ce716842d183e107ba33dca088e2e8a9b12cc2d0859f11e20142259c0510d7a02543dc87b508ee11ac02886e9096614ac66244b380a21ba42cf8dc488ef12d4259885c885711dc25d409591a201443398bef0872153404a859f0b4210ac59688f1165e39ec23685eb0df637625f7c5a10b3e0254215805111e20254339842b0b42167c5f7854d165a2cbc02894bf097608e473d846d0bd61c6cb104bef80a2183430288ba8a9b025421585a10b3e01442a688f18dd237622a6c095085623c42cf85a1165a2cbca5f854c91e301442d0859f0c1a182424a8e7a8a9b167c21580950b42217407c8bf7099e3ad2215c6730a9a138c215454d812a11ac478846b08e619cc04a80510b3e23342a686bb15fe107c028859f0bd61bec6e2454d8ce61674271855d046208d42a687d30a4a12ea5e1c6090d152d861ce901a8ce719cc04a85a30b3e168475380511ce611ac279842a8ce702542d1859f0b4219cc7534095812a23462818050812b14ac2dd8265129a556c02886cd0f5e168410e82230f56168c04a8bef1ca6320429b807f11a23aaa04ac5bb04ca089c4a6955b00a21b343d7821d04461eac2d1947d012a38fc635807f0a6e39dc468c38f2e6502564a680510d9a1ebc10e82230f56168c5e68b610a6e13cc5f980952c6e0e3c5e188d09b9316842d18e53071e3202662c5a31b8131961ca94e0922f076c3b883d491eb0e9c40448f38c4a360245ec45708a241da238c8bd08e2423a398c409198a1cc2478c0f92d6123be1be94a2917b115445e48ed87125cca468d73308b65c4a466c69b087212ea45dc8bb08aa113c83b48cb890e1c5a463c1d5005512ce11984b30ac1231612d94c28edb0e24a244717b16e17aa272c4b5096e1f1c23bc2390a5110de25a84b70f823722215c5590ab61f046ef410d9fca54ba02cc1db2b45014621b842b0b4a168c2cf8059021a01447478e9f09c615f4843405189ca14bc2968051085610dc08680590b3e5cd438b885d096a08cc20e855b08ee15f45a14717821a10dcb9a80590856167c3e085590af615f4742410d886e04342d085a30b3e1c5c7534059886e04342d0859f09ca016438bc52f0a5a1c5a02cc43709ca04342d2859f00b214bc2968c79118e3a7202cc051085610dc272859f00b2217425a8233083a148c23b855b0af62bfa02cc051085613943ba810d1e4e16842ce87b90f821f3c29684e3315a156486290db0a0215ec02c908f2fc6146487e44e58b46167c21b842b0b4a3a3c02884e510ba03e45f884cf1d5d13962d1859f1646169474785a11d4e2c943e094bf09ca1564339c57b1ce510de29b852b086e15cc2d085a30b0e39c221bc52b0b42168c33984371ce119ce21586731bc6515a339c42b2ad62534295810d0f5e169410e85a31d2638ac7248e650a7231dc1c797110ce60f7403f8e952b562f8a23bc4b510ba148c21c82330ac211863b4876d0bd510ae215852b085611dc2cf810d0a5e14b46378e8308c2354a461c5ff0f0660da215c59f0b4610ac23b8e728857043423b842b129a136e3d7821d0f56168c71f85370a7239dc4618c6a89b316942d18e6488ef16942d1859f09b211ac4658e8f08ee14dc74944778856043423b90ed09b211ac2d188cb0b4a167c747894d1c92136c29c90db18ee13c41c7908f08ae19ca23bc5a50b46232c26c846b021a10ac46684771d26167c747894d1c92014479387af0b3a08744628e950a7231dc1c786732e22115c3c09089090643ca23bc5a30b3e1694747853d00c231dc5f1807f08ed23362d1859f0b4a136423588cb1d1e10ac08680511e4e14dc2d185a50b3e3a3c4a68e490f5e167410e8e930a72231463b8e95071e1e0cb8848cb8a56232c26c846b0b4a167c2968e9c91971364295810d0b3e11ac2d2852f18f2231e2308d5a918b576c3f68765045a62b226cc42b086e14ac26c48c3871e5c3a45dd0ab0892423a26dc10d1e4e136c02c90fd285e120c24588ab211e3d7c2fe96ee89b316842cf84d9085610dc086852f0e2f321c2cf85a11d6e3594230c08308c116e607c84ba89b310ac296843688ef024c78a44378b42168c75485a30b42167c753894d1ca61694746810d0f5e087421b8eab0a72133c6408bef071e56acb8886731d5a01dc1f0902719ed10de2d0859f0b463a9c03084cf17dd10ae2d085a30b3e10ac21b84770b0e3a9a23bc5a50b46167c2ba846b1d1d11861c88672886f10ac2d085a30b3e39cc2b98e708857043402885a10b3a167c215843708c222ec38b847708fa0044057842d211e3b3c46184bb09b216e473d48c38b4216742cf87b90f8262b42988e7a8e2f1204230810d211e10dc02885a50b42167c2958e971d6a133c5fb80f90e2d22ee2308437085604340288233016611f423f84810e2e423a432d77d0c8a189425d4717b1125e4425d46738f5e087411187ab289515363e384b10a511186277850508c1136629384b30481118679385fd086e118424484d900b250bc455946128d600ec79644d99e4e3e24a3088af10aa24d47e444698b4a16842cf8468886f14ac21b447188ae3c6a21bc4d91e4e10ac21b857b083e1414297852d0a9a0164a1788ab021a0144793982908e251847c944718c8a)) (q (ReplayFast.packedGroup 6 0x17eca9796ab007255dc42987750f02206484c88f101863dec0ef83df067e0cf427f88c7207902667da821707ee0fe404c83b7205a04e40ca90812d5600e420c81232132593478e86bf207a3dec19b82af03de047c009801b04fe621c4298efd105620640a180bb0322124a091c2c701320edc816819501720b9c7da803907f20fdc09c9081075a085c2ff89270d5a214c428882b123a223486c8f7b06725a8c81e85d9055e048c0bb87230e56548c84641779eae0e4a091cfb501320edc816819507f20fdc09c90810072249c429882b21b23dec1d68339207a085c1578851123a212ca1986ad0bfe1064b5582730daa048c424829505a1048e1fd83f50596344a04cc3ad1f6a0fdc1fc8123205a04e40ca90810072026419c81771ef6214c41590d881330fe41fb8123205a04e484084191f6a065401c96ab042e09cc76783eb207a0abc13f884b10a62144a198819112a0b3416982ed05d6196c18c829306ae0d544018099022e0cdc35f9099063607b4112890d07fe1dec1f2431b87ce02ec1f1877b04a6523a18ccfb5042e40f415783f707f234a2091cfb5042e048c18c903d055e0d3c14085bf1be10c660918fb507f60fd40bb803900663d1477e810f062105de7da946d124e5aa4765909882473ed410b884b286621dc18c903d02ee048c2e4831f0636002c14582cc86330d3c40680030631048e42581770b7e048a0bbc87728660eb4a7a82d310f6002c19f88d1063d048e1be884b10ee50cc767821707ee0fac1fa85c90cb2196c18f831b001605dc08e812306b60b347bd82eb1a72203c77e81b1184a093cb00480f87ea0fdc69c8fb51d9e085c1f58d3f0fce2434112824f101d0eb610b83f707f20fec43f83ad1f6a243c7a2803917dd243e16f890e97df0eb47da83f707f641741db90152d360b8416f907b21263d1432985fb2a5e5aacabb885307be3baa49fc2b32cc10eb67da83f707f20fd4816900902720654afb8331210200e47bd86a9119e06441d696508dab0f741c186d4921f5acc82e48f1806e07bc06148ed87be3852468c6af2131231e1a7902c917b1d14aaf48bb8caa19ea23cc4791fa1224613a809b0ff11ec6a33814888f311e400687b1214e518c22d8f168f6311e43d5c44f001911e623c85a70b5a153485384511e2e1af60878be68a9b16ac2d684d889af189c324447988f21eac84544798b5a11e478b8f5b0072153435e96ff214e5b7426b8f5b21820274251849b0f6202fc409942d2d260b8480f47b18b4e16b43d844d7acca407c39890f50caa17ec7ad809b08f23c5c01c854d0d7a181c2d696ff214e105413885a70b5616a43248be70bae17643088627020611fc80180bf0042017c40984ed1e761fe442484d721ad1ec60818be68e6316a42d688908a9b1cc4845854d0bfe141c87c454d9eb61cc4845854d0a123e422a6c54d20b241aa398cf5b00721804b6644799eb61cc487c85ff0f62430423c9665203e1ebe082972488f3599480f86bd0562400c3d7908b08f2120c87a96bb2a5d11e63139665203e16a42d6890f08f243d400c94a705d25dfa3d8c73121f217fc7ad87b10d7a0ac4801862730da1ebc84547b1813a00e41418853103251da398c7b10e61224624188908f6316ac2d6805500ae40d2398cf5b0f624304b32901f01361ebc84584fb21ae106439847b19eb6105c04e87af21161cc63d8854d0e611ec601c82710ffa2054a3b47af8b5616b422c844d001a136485347ab8b5a11542248457001a429cb7f8f168e63144c7c846f18bfe580cc1b454d823e04742a646bd801a19ce15980a88a9b40ccac090d689b71ab426f44b38c165a1a23bc48500960382238c56b049653a2234c1d104be15e410842238de21b842f5409584b6034c10940518b4616842d2809500a211a4746405188ee12cc2ba894d00a108762678cf280a311dc04a80510d9a1ebc2d2821d04461eac2d1852b0a72141c29b8e931c9231dc1c7973300ee22f423884d98c4a10fa259c4770a56025426c41d983b2231a23bc4db08ee168c2cf85a5012a3a3c02886cd0f5e087411187ab26e612cc297852d18f23a74270847100ee5ccc1be83892e62380a26dc59f012a16942d18e8f0a5e167c04a85a50b463a3c02886cd0f5e087411187ab18f2136c74e85072b3222f44768e0289b7167c04a85a50b4614b474744b38a0e014223bc0510c0a18342e6809511765be4238442b9a0a133c5be40958a9a0254028842b0a0657b2215c051012a136c2a684b30f721ed43db85a30b3e39cc57f8b0109e611dc2158dc508e610e437d85ea89b71534a3e80950fea1fc42d1852b09b639dc31e8e748a9b02542a686730d7a1fd429585391b911af62cf85a10a9a19cc2d18ea70a5e321c1c88d648ce71af42a680950b42167c3d887311d721fbc72b86731d691cc62a688d11286228c49b88830d7a02543da85a1043a088c2cf88f11cae1cc4be048f18b42167c75a84cf061e2fda3d8c54d11a224fc49286bd0f6216843d5859f1c6a3ad2468c0510d9a1ebc3d587328e630f841ee8dd919fe38c4a08978906265b6c70546bd8a9a02543d885a1043a168c3fa852b1ca63aa4339863d1b2119ce02886cd0f5e08743d586a50e61153604a854d0b42168c2cf8ea70fe23aaa2a6c52b012a01442d0859f0e863ada259c09500a21b3435f84b30a9a) (q (ReplayFast.packedGroup 6 0x23bc2d78f451f43106c9468feb249123be3ed841d083e108402c95f30ab2089c11887bf0f6a14a447783df07ba26e45098a0302fa05d4128870329460df4bb448ef8fb62b444e389f315861c0c0ba825107c25da4477817c9f3326d44e58b1c9f270c3c0be4f9187c221fa7c7c75b0eb22b1a7c4c3ed07e63c5c5324f338d1e1a44793cb131dfa299252ac0e701ca295278ac5930cb53c360b083a106813bfe77f85950b2e2c3277fc9fb0b26285a767c249038607ea3c5c7590fba1e2a766c09d0cba0b4a57ac3ed07e63c5c5244af1ac0e58c2576c2370fa529ce5398f3d1509219e38a8374863f0edc18f886705452bae264946e95cf073c1e84ae384e200e404e95be95bf09c42fd86532c4e51b256ec6010d552b667678ecc95730c841ba83730f7e221a55ac24f0fc6579254ec6910d1e295652c8efd15e9293677e8a6a93ef1efc3ce468d956a3cf4595459987e20fcc526417d82fa2b9c34689cb1f122b722c0c581004a106c2cc80d5075916062c08f329397107420f97be932f15f4799417d82fa2bc4aef868d9e2e0c420becaeb02fa2b9c346841d083e13147c7468d89a2265a0bec17d13ee106c20f8ad90b1e0e7e06f849682fb3bfc78b8a5507e6106c20f8ad902fa2bb479387d7073e1a3457389cb07be2ae44848949153a091c4cb80d72fe6125c33885630f192a7678b8a5507e605f45768f270fae3bfc56c839f0d1a2b9c55c89111396070454e4ab98b421694571947d15b9272e3468ae715be09144e58f0d15be08647c8817d15da1f5c1cf8f1714aa0fcc77f8f270842107c55c805915c6168448588d92e992b7e77f8421083e2ae402c8ae3038605f457687d71e4e3c5c52a83f3073e1684488868d15ce2a767c98841153a2b7c0ba8f14953b10742108f3d0a662a740b989ca9f23108420f8ab900b22b8c2b481c31dfe05f457687d71e4e3c5c52a83f3073e168448688972afa1ecc438841d15ba2bacbdf899712ae537277fc41f08421d6c77f468d873e05f457687d71e4e3c5c52a83f3083e10842cf824b0ad616d447c8901121a590477f439f9e2e295420e841f0d1a1a5c25a8adc82fb3e4c29b8ae70fb63e44571852d15be3c5c52a83f32f3a05d40be89cb153a1c54a95839e9f273c5c52a841d083e03940788f8f132d3e462968adf0a6e2b9c2b587db15b23c5c52a83f3083a107c21080590af62ae42ac95f303821f0411984bd15ba03c429d945d13953e3ebdf8adc9e8b3cb47a28a169f1313145754f1786163c5a7c2c57f1dcd3df61b782aa9ef7616415f98609edb1074210817302ea3d9e55489a19e7a2c924c8c9911e7a26827b1c22729453d7e7af8b410fca2d227afc7df0fc22cf27add16922ca1e14c1a4f5984ba103a7abca3d16662cf42b291649e2f0c2478b4f459e8a2d127a8cf51167a13245894f51898e134458b4f4793de3cf45014f458ace2ce27a1c3a329c13cee3ef863f20dd3cce20f8421210d3cb679685690ad62cba796ca0d0aca2822793c41d08421c143818a9d1e7a2b7a790c1670a293c7619083429e3715e47734f179dfa2b7457584c9132d3c5629c89ca9e1b14cc56f4efd8d3a3bf277fcab90eb201645714efd883a107c08084bc9dd708c411482109dcf0744af94edf8202503276bc32103293b4e12e82109d533aa46a94ecf87c232ca766d66d19653b2e10a81dc8f271e5c3c987d29d73121c42e4eb5a59e3fac9cb4eaf8a663602755ce9306f13aa664f97571ab13a9e19083b29d3b148c28a4e938c5a1c7c6c04e8f87363122746c3dd2c7d39de3f598949ce318b43898d808aa7154c28a4e57897e3772729c65f0cc21f4a724c1730712583a71cc6870d0217aa70dc33f076534363ed856b2839183e379860e99a3386c6868cd107c238e2686c3db1a191baec20984325d217bc97346df8dbe1bac2f54e358e2a0dea718c3b7263538be07c80f308f538ae357831e9c3f078c08d814a9aef0edc6bb82d29c17121cb434e0782ea51fcba54df1898a36d26f5c3871b35378e3c3892192421a9a6efc1832e31372638f97669b23098cc544d398cd6153c23e4d2991a61372689c82b028d33fe38a839e99ef1c0cc524cf382e65a9cba74cc583820f7c0fe48f58fe623d2643c0df04253206b61893298f30abcb1e4c778a1a0d22612c103062121162d5884497df1b0c19b4b618ba21a2a4e7c6ad023e59ca0eac1d509ce156a487c2ff294d23c613480ab09721f3c34d973691a359dc64948c7823e41642e08fa0825f0114097488d87e205cc420488784620f5243fc7dd038615a46f4480f8e320de41bd832507650f1e1ed956703820f1a1b0c76b2ef50bce348828b06c20bca406c7f316c1200e0e88585293a0b94109477b8b321e8a1b0c88706c104362fd810c8dab1a6c6c0465b939e273401544ff97620e3c61f44e1833e093caf4431d824e0c72249d7ab2fc50ffe3e3980106f10fae331847c87cf4ec422793ac87cb5d0c12043e384f60b9a1d6c4973166127a1c9c6010bea4e5a1abc5f330a10d5601c946d2cc602ea18dc38d2e350c66649838b1cbd043601c810c85a317742ea8646859b178c2ea868a852709ecb97427f8bae11f20cac71506ed05de191837282871f041ea41238c0e1382061c1cd0419026682e83ad1f6a085c1fb83fb01324054b4d82e105be41ec8498f450ca6) (ReplayFast.packedGroup 6 0x5d0415c8a348d430e5419083448c2715ac3ed824b0b6a23f4418841d084215140ce943102e63b9a2a2c391146912a61ef9524894b15ac3ed824b0b6a23ec41c841b083a107c21080590af61454af98559027a06fc11382310f7e1ed40fd852907be2b0ca51837d28610bc62b587db049616d447d88390836107c2109757071e2c2459a80590af62b44c458514853315ac3ed824b0b6a241445182992b1205f214cc1c3099a0ff478b8299061e262214cc56b0fb6092c2da89050b3e0fcc14c9445111a05d4187841d0842264214cc0f101c6107420f830f096e267a0e3c1e300f215ac3ed824b0b6a23ec41c818b0052007c01280170cb60a644e8875903861a844be81c731863e4a0e3c1c707c23e4a0e3c7db0496071cbcc42998836107c21080590af6271c28a83df038204f40fd41c78172007c00b8029004a196c2b587db049616d447d892f0836107c0f7878d0ce2126203cc18b0052007c012841b002e108403c89b902ce14542ca865a80f3062c20d842100f2284c0b385150b2a2c2203cc25103c61f6c0c585af0b3e106c20e841f084201e4417883111aa23f42da85630a2a059c4f38f2d00b257cc2ac843713e608c43df89ff2c8214a4252974b140501e60f1818b083a108403c8f3d038b16bc29f407980f20e441c48a2080f309443ed841b0842071428a85630b6a23f449d80791c92071c4f741c5827a059c0ce817313dd01e612887db0b3e104420d8421110a01e40e2829902e61c14ba797412c3206743998277023a17c415c861900aa04f4018945f0a2a20942b1885710ee21242da968105e223e434996408533106c21089ef02ce14540e3c5951541071635886cf0e6501e64428251083610742108079033a05cc4f781672516113494a407984a21f6c2cf84110836108409e80310a2a158c2da88f9120a0a6408d814b104a21dc0e284a90392071c178896d00f21fe2178c7052e9e38ac39941c58822107c21080590afe27cc4b289ef038a56c4b0c429991be158c018841f084254f425480590afe27cc4f389ef2c821cdcba7888d2c320bc4309811d00a60ae414c814b1056216a254c41b083a1084552974108a611649e841e383c63bfc20f84210952070c0e08b3900b22b52254c9df04a22d443f081e30ac616d448288a311f2277c3468b5104a2167c2548a6f0a8a3c5a254c3f3101603940788f9883c7277c5a8818b0836108428a813d02ce285c0f188fb107212a439a468d883a10840ba81730d191cd620d841f092e2c32254ca170e6a09442d7841d083e108405c81f91e8a12a4af98559136a08cc3e084bd1ea11cd60df81c32be62ce2254c0d71619078e3f0841d083e550459c8437163a13145a6418b8836107c0c581e30a060e7c58641e383162d444ef86cd142e140c0f18f1714de1cd44a084a90722291239ac7e104a2107420f84211202550459c95f30ab210dc0df82310f7e2c745ac852902ea2caa254c7e1083a108425441e38fc2094420e8421071e078c254c733026e1c1434641e39282250c48088a32a821014bcd83db15a9062e366841b083e23bc281818b1dfa3c5c0f184a913fe27ec26389810a33035c24b44a9883e10841f097570ad611c41c787550eb215644e841e3883e108450983e10ad611c43aa87590ab22cd20c5c4a911de140c3ed86cd0b5e107c210818b0ab23d140f1817d2f6e54a447e88fb120a24ec49788a30a32284c59a83e10f15146628c89b913ce0e3c399451987c25ca43c5838f13a1078e36687db0f0e09442da88fd1276278c36685190f0e1f6c0f1830f2a1a23fc39a8985143603941f994448e6b543447f82510b6a23f4418873514d626241c8807d03411cd61f982510b6a23f449d86cd2a1a23fca2280e513620e4439a863f135923fe20d81930eaf46a47f5914e83171b342d787550eae57cc7a28471031626e41f0817d0f0f0c3c4be86a189a227620c5c6cd0eaa11c43da87bf0fb609442da88fd11fe24ec0c589e307c207bc0be86a114d60c3c4ee89b101ca041a350c7db0d9a09442da88fb125e1e1c33888fd127628c439986a107220fcc50d4a318d9a1c0c3828f470e6a18d4187952b2a1a3d6c20e842114623cf45104f47883a10841be8391294608a42948a308d4309442da88fd127623e42cf873312121cbc1c886a11479278e50989e70e660e444f149e7883a108438187051e8d1d5e3e087550f7e1f6c2cf841d083e10840df8231046614a425e8f570ad626e450989e7140627fc12883f302ea1c0c3ab4f57883a1efc21082310a52089c3da87550d9a11c47ab817d2a520f8447e89b91426280c49d838f026d3d5e00f85db29460e54156830f2a1a527c8b2898513c63d5c1ef8a249eaf16bc20f842100b213447ab4d9987a20f4c11387b529451d5e34b8d988a33106c20f842108e21d543ac87570ab22cd450489d12ec604fc9d793b9277a146426f48ef8952140c4774ed3839e3b4a477c13d042a037c2d7841d083e3e8411988ee9f43085406f85af083a107c108822b11df12dcbe844a98a0612a40b388ee9eef037c10a4ee796423cf455248ef842a3b9c06f8fa10aca2bf2254c50b095111c623894e904a226e2254c7db0b5e107420f842111de4a0493f8f7725064a142b58f2d137257cc2ac8251037e08c411987bf0eaa1f0429484bd140612a44ff48ef8d9a)))) (q (q (ReplayFast.packedGroup 6 0x1be40ba85810e06168c20e841f038a0f94288807902de0fb43f1838f2e3e0684703882f1062220c07387ed0b125f943cf87550ece242c0be880b01c612b425e8ac107b627fa0bec1c305e105be03c86f902ea106c210817d02de20bc0cd81a1027a0df428a94e10b262c020b7c17d0fde0fd478b80790df205d42d18517132e00a400f802508361084441816f01cf28347c489a90386039c405451187ca01643468f9302ea2ad21f2c1c5027e160402c851f105e20c444e83e50d1a3e4c3f1851087cb01e41f287e3071e10221f2c07911061be40ba85a30a2e265c014801f004a106c2108f1702fa0fd43f7869702df169c2c4826b29c214543cf83950ece16640ee816f07ca0724aee451f838a016409f86f902ea160420d84210a3e01e4350817d0d2e1624a70851506fa2efa350c6f9083610841c795bd027a14542c4869780fe26a228fc1c500b204fc37c81750e06106c210868d1f261f8c12795bd027a14542c489cb16260c2c532851f0811071628b81c48d1b0df41c7985f02f90bc60df81c913e65414ba983132e9e27ba09fc58113d61c0c0ba824500b20bc454687ed0b1204fc4a6955b0d9a05f453d898d0fc601fcb9942f1883a107c346898d2f7e0bc22c0c0590c2616445468581131a1a362688a908b03107420f97bf0b0229fa309c5970836108437c8f208bcb142c10a44a5803e106c00b841d2b56184a24ed6d3234511c6344849488231a2424e413f8052106c00b84210b221624bd64079848a09344c0405980b201e454a40598bca174c03c86fd176204fc29c8a8d00b2292477e82f1897e2a0202cc52f150a168c29c8a8d00b20bc43eb8af5082227ac2b5824b0b6a23e448486911521104620d842102b614542ca8a7e827f01e44e0813f02fa0c3c4c684cf1521016620f84210eb61d6453b805915110bc620e84210e061c14539413f80f22ec41c7813f151a3fec178413f80f22ec41c787d70bca174c37e852b150a1ad44f5813f1066250467b8a90827f106c210858b0a2a14ac09e813f15090bc6a9485652eae2a247c289ea827f05d4ade407980f214e409f41e39e1656220a0c321068104fe0a080eb083a107c25f84cd027e2c720a0c0eb0282078c17884cd13090bc64e584bf1459078e17881e2873f12fc58c42f180f2174c2ed864b05e20df41c683871e2e05f4a9598970f6e564c2658aac85e3106c20e82f10376468a178c41b083a605a0a0c0eb0282132c508414181d61f6c03c824b0ad616d447e893b02820f8478b817d2a56098c1d094a30f6e564c17881e30c86132cbb98aac83c7132c5a4414181d615ac3ed824b0b6a23e443680790a5e05840f18141148212fc58c8efd14d6544c0be839f0d420c3c5588b49082252620a0c0790a5e03ac0f1856b0282544c178c17d061e28f42678984828315ac3ed824b0b6a23ec497883911f2237c0c8814108e20bc43ac81c3127a3934ab095fb289e54f404e8037023e05244138815122a02fc268946e88e30584210841f00b20e7e2f280291e2e05f4a9582630742528c1a287b72b260cda178c4cb1665078e2b587db049616d447e893b083e1084366850329d21d543ac855916422cd451a86432c7505061c6975681d72cf426789a913961304589407980f205045808079028203ac50685950836107c1cf418b883a108438187051ecd05060758141031614ac0f182f10b0e27ea178c4a513f5078e13484710836108478d81670b16145417884a52be21b347c7868d03c62c2457c8a9d0c7a1c0c811468d894a2c12309d6d30a3302348d144718fb21f5c5a4441193622c640728a4c87df133c5a442f187da0fbc1f98f1702fa3b4c52841e38b46168459041c78c7a1db20a0c0eb083610844ef8b51142e059c2c585150d9a14ac5958b4d0e06107420f87df0c7a1cbc4a088db2eaa2c74267813faf7e26d2075c07901d62d144ef8245161a2d444ef8587094a2d344da868d129a05f41c7980f2bfa2272075c079038e27545a08b0105e226a40758a6513962c4c078869703c503ae17887d7048a3db44bb8411083a107c2108efd1e2e2c4c1f0838f0532169444e88a1113220c441e88972b7a04fc0a08b3d1e66078c10f80eb102611c459780590af6156456595f30f7e590411885290e062c92252c41b083e1462238c569127a3ff40fe42f181ce078c7998b3c85330e3cb9541e38fae09147b68f89083a107c21081e3165e15ecaf98559037e08c43df87550a525fac59241e38fae09147b68f89083a10842d0875903860894b84890d15521c0c4d040e781ce039479341c78836107c29581c703c6161c24b41e38052007c01280171612196c57c86b502fa0c3c4cd84cf1609071e29581df0052007c0128017038e2c2432d8af901c21ad47c941c781ae062eb69801f002e023420d841d234505be1fe8f1714a20e5454c8a250516586203cc1c703c601e42b587db049616d447d883911f2223c0ef818b0b3e104420f842105320bc478b817d094a25c452c8afd07e6016455e83df0eb63314b1895b7038212a423880370d5e0b240b7880b14aa0c3c4cd44a58ad61f6c12585b511f2223c0ef859f0822129459a897514c20fcc309813d02821ac47c78ac707be58c4adb81c108e21abc164816f10160c3c07289a48d6315ac3ed824b0b6a23f449d888510621a8455296191c92) (q (ReplayFast.packedGroup 6 0x78c4f281fb149e1db43ad878912a6228c788827d06fa059c1a0429990ce292a0f1c19914da1b3403d8a5303c6297c347865683c701ec5298a670332291c53686cd0fce107c527875b0532078a347c9531146562214cc41f149e1d6c03d8a5304921f9c1f6856b14c6295ca3e86f514b629a42d2868f0532292c382838312122264b94429980f6294c1f6827d04f2372452e870312122264b95829906fa31244de46578ad21e2a0fdc27d04f62b9a0ccc27b03f61a5c0cc43e38d12037c1f141fb80f60c420ccc2e702d71a2452b407b80f60c3c3998199148e07ec367407b80f629b437c8a4680f7291c0cc865713ca299c3ec816b00f6293c3ad876d0f12253c39989bd061e261c12687870e76292cc5f819d14d11db613d867105ce037c52b465780f6293c3ad87870e6606640b5801d0baa09e42ee80150eda24bc1878a671432022ca7898350cae191a3c3c73b14961ccc4de838514311db649c873b14961ccc4de819902d6007413c80150eda291c1d18a6914320c3c3eb961f011618d4c1a476d8e6626f40cc801d002a0c3c4c3808b143201f48c1472f84fa1cba39dc73304f21cec1ce8a19033200742ea85dd002a0c3c254473b84fa09e41ba83730f6e1cd611494a28e6709f413c87331d1e292a399c8f50e6628645348199070e299c168863f27191cce1d08a468e5f0b449be4199948e066450c83a1137a0e8c534807b149e09f400e827b002a0c3c4c3808b14ce0b4403e863f0da345dc1db9180833301ec527827d148e0d0c1a086f914da0f7c368416b84fa1b340b58343148d05ae1be816b0d9a09f4523834907460e841ca813d0332292a368c16713c906664de817314d2286403d8a4f003a17542ee827b002a0c3c4c3808b00fa066441788832e9e58641db913f0566191c8bb4199849a01f40cc416b948e05ac4f286cd051f09f40b3834882d70a3c0b5830f0d9f286400e85d504f2177400a84a98116191cc1a416b82d629b4a758a46851f1b3452381fb84fa1b3a0b5c1df0d9a09f4013801503f60a3c254816b0d9f0e8c1a146578ad614dc53144a98d9a12a41d18a46895309f41a38a46851f14ec0fdc6cd04fa291c0fd89bd02c20e841a341fb83f615ac53195e114ad07ee50c8a69072209143eb807b149e09f41a18349072a04f452584a9033a20ea03dc96b04fa09e413d841f15ce297c4f285a10386291c3588a6d07a20f4c2b48759044e08c43df87b506f6528c525837d07460e841f88a69137a28643eb8705048a05cc39786cd0d9e1b441a4813d0e6607ec41d88371062221446f880b12120664ba79619127a54f4050865700f6049c1474733948e09f413d83d1044e0f4c3da94a306fa2b9c4f286b114da1cbc36683490dfa298c1d082790746286420f8a5f0ad2007400a8781061e022c168916522d2161c166472f84fa09ec57389e5148e0f4411383d30f6a528c1d089bd04f21ac453683a314d2286420f8a5f0ad2007400a830f130e022c53382d100fa18fc8b2850323a5107e0ed841e8dfb15ac125813d04f61bf4482872f14a65ca4450883d0952630c527843514bd1cbe12583a328e229a237ec24b114620d4b958a53072a0e84525974913791ac613e827b1a551a862b1806114d214e429589bd0e12297234bc0d70616295a346c7ed0b75184e1ca901a8bb70af48f845d38f7e1edc7b183d48b33005400e808c8b03049403b82c2833b1c140b98831110a24ec0ce974f0e6604f4b12454585ca5c5cae687a306f61be4893451f8a46078228cd77510425d2a288c73b0e861f4a272c0ab2b3512b60f08e932b25129e3888632894b011c047449d948602044d9447187be36fa210c24b0492091c5e7441f84fa09ec3b883d8883b09241238994883715ac3c6441183de231a1f7c6030d150e9e1d38f5887cb14ec048402584b65f5200fd1850892461a00bc0250a76007c2e9841b0bb6005c20e80910c92468a1cfc7f304ce528a178c7eb2ff5071ea169692838b1f043cf418b88b24dd20bec3e12a2505be38a837881d71efc3cf40e38c7e5c4203cc7df038d0166127980e804b009402c83ef13610166012805900f22d0202cd5df00b101e6012841d083e5efc1cf40298b261452012c41d084200940718029083e139403c4025804a016457c841b083e164c23840e380b214e4b699559003e106c00b841d04d21462014c02500b21074210818b164a3cf42978aa913aa0e247af8b3d00522834071883312821cdc31f8a3881c714bc4ea8245083a108479e8aa902e6106c0d08077093900a63098a8c804b009429c80eb0052133426589ac8053009429c841d083e5efc0148079897e132c58b40299626130459e402580b2160403c89c102de27544cb89d11372038c47d88390496159c0e186f90052007c012841b002e10840be81f9027a3c5428a417d8052007c012841b002e107c05c865b0b2610420b7c07900b200a400f8025002e129432d413f8fda556a071c7e12a8101e62c08059132e106c2108175027e1be403c8a09048a038c41788f902de145409e8545033905be4cb85630b12602459740e380b2265c2c080791412091409f81750b46220c46a80e32eaa2c3c77e8a6107e6202c0df81c1158e5d4ca828aa506260e24b6d40e7919224acc1b40e3ae9601644cb807901c6107420f84a7096e2c3a03cc059027e) (ReplayFast.packedGroup 6 0xe46f78927267a144c9aa494f85ca107620f83b504fa09e413d92bd263a4c3c9a984892696197405182a31d9250cc92d884b0a1e37bc9a041f9883e06741f08ae10ad207ec13e827b07a2073c4a086710f020b9c41f81f9083a035c56b483f84f209ec955930b262214342fccfeb260907e60ce827b0ce20b9c20f83b504f207e495c92bf0a1a4ac42fc8489256a0a8c56b895728665fcc4898aeb1329122600b85e70baa178c2ee848883f3005c32a827b0ce20b9c05c841f076a179c13e85d50bc609e42ee85fb03f24c6498f850d262a37bc425943305464c5c244c4890e2d07e620f819d15c2168413e827b07a206fc1e98755076a01ec35b854711d220fc0fc8ec9007a0474074946d111a515235bc6b72c8a0a424a0ca9b07c227b243fca2707c2278242dc19d00f621fc42d828b128121fe13e827b07a2073c1e9875503f6107c54d8aa310fe27b242dc19d10b6250613e827b07a2073c1e98755083e289c51989e110ff09242b4887f120256d242dc19d076a107c13e827b07a2073c13c9303037e01ec42d89f5140e1f741bf8403113a228444c8885112e21b4b16954f140223fc4ab957c91ff15942958a0a90b709e4957827b260609f41e98755076a067442d933911fe4cd449c8ad7090e1234998932f054653446f74939849256d247fc27d04f60f4411383d30f6a107c2b1856b0ad216ec596485b84f24abc42d877f1fd64cec283932e90b7067420f827d04f60f4433882e7017206fc42d8ae10fba62d242dc19d04fa09ec1e8867105ce02e443f885b017206fc80581fd15ca091429c89c890b702e443f827b04fa0f4411983d30f8201ec41b886d11be553c49e8adb08be21720cec30f03391db613e82790ed907ee13e827904f60f4c1e887bf2ea106760fd885b033a26cc2688b4a833b24e447f81fb10b609e44a789ab04aa254c598841f159a20d41688839033a1e141ef856322d2283c172894092a709542ea85dd0aca067432388358f0e2a3a0cec7db04f24aec547837d0f0e20d41ca8b4713ae2aac0ce978e929f24e447f81fb10b601ec13c84d1129e4aec4c583950f0e20d44c789af12f60a2c31f96ea929f17542ee894e92432484afd494f8c8e1e1c4c5494184ba574249cc1fb10b6242e4c184d1147524162b18565146628a40e88c86920319c4b3848ff83f6216c00e8015011623ee41a88ef93161344547476d873a219a2ccc27d04f23a3a24ec27904f64c0c15892c083f707ec5a58a4329c201ec13c868f0eda1274320916705162acc6328a9283f716640fd85d50bba1a3c14c88388b331fd4477859901be28a22ccc27b05ce555c16641fba9c20df40fd8537143a319450f8835147e28ec3ec898313765b44a2441fb83f623ec41a859891f707ec040898a83f753841be807b03f6576447a88351316039403d8bb1151e29c431f828b293254dc16141fb8a6e007400a808b00f609e416888fb03f626ac4d7863f22ce0a2c4c78c65131523ee03d827913ae276c31f91670516270c63289be83f70b4400e80150116538413e827903f60ebc6e48a8f17621f6431f906f150507ee3fa8c6503f623beaf088c78baa178c13d868b2fae0b9a0fdc07b04fa09e413d81fb118e1b444778aab051645641db915691df18fcaab8b068da309f413d86d0918f01ec13c8acd159e2a5c31f944090b7269c51b8a8b106a274c03e8b4315161e1c59f8a37134e007400a8b3b0fb2216c04589d3049a0b4413c92bb06fa01ec13e863f289a459c591828b1b922a9a42dc835151520ee1bf8c49154d20e613c9834906b09f478648278b26623a3c3c27d07461e1a410ca1d06fe29c2254c01d0baa09e42ee8015317e0e84254435987820d641ad948e902b1bfc1bd478b8fba58fc14b8ac9083e2cb23c3c6f506851db63a882d0851f282c1ed8ac883c726544c983db12fd01ee3b6828f00f6078c3c58787162213244d3478b851e01ec0f189ab162a131c59d478789a213144ce476d861601ea37ed32b27520acc96843d9affa557478842938936140424c428f80f60a3c1ec80f705261ee4ab746cf84a6603a2ccc081010625ea1ecc07b051e078c13e827904f61b3c3da87b90fda1fd43f88307046608ac1ec85390eda5f54b7482790bba175432285990df91db62cc85dd0baa19140f1827901be5ba437ed8350dfa260a39dc58f28251b3e03d828f0baa177414c86ce8e6715d423f46cf83c609f413c827b2ada08a4115826b04ca56ec36746fd8986133c58a46cf8b3256a413e8279234614dc283850907624aec1a38a1c8d633dec887910c8d4347ec8f582b122211a5e29b815b07651a3e00e8015011d195e2ea85dd053314dc323428f80f60c2c4cc84cf1605078e080869d0525066612687df2e1105ae0e883ac80f706640f1807b13ca631c52b407b83c61ac4527819900f6294c53387e704fa092452383db06920d0c09e837d080a228441e95270ac6078c0cc816b0f45078e5238a6d00f6294c0f189e507c209240cc8a6704fa0a3cb9488a1107a0d241a1813d0dfa298c14c8a4f083e297c2b48ece853301ec52995270ad2295c52f947d14b613243508986851f066403d8a5304fa09e41be834702c226f41c78381053229a20f1ca47051e066603d8a53033229b40f183e107ba27940fd8a4e83c7299c0cc8a4714da1b3403d8a530fce))) (q (ReplayFast.packedGroup 6 0x1d6c12487dd104620f413d81f90ad628dc57f83c70f1219c417380b901ae269c0728081020d0f1e0fc856b15fe1dfc54586cd049201ec13e827b06920d0c09e81f701720b9c27c8b3b05160bb4bfb8aa70c7e0e6459f405d81c6067400281df2dd201ec20f805d05320b3433884af0ad20f1c5628ab7159a51f412486912fee2afc264863f1326018456744af80f60ba42ea82790bba4cd496d82b3278a0c440308646878f15a41e38ae915c251f42608ada878f15a40e0867100f60924ac488a11132227c44789252b6e13e414582ed05d612bc1e3947d166113e613c92af2662120c7f5932e895f23043ee807b04fa09e414582ed05d60f1c5558b151b9216945ac84af164e1474b2043c780f61f741f982e904fa09e435380510c7e590440583110dfe05b4030837b155d017603d8969144e288c51d87dd049256243ad81c10d220f1c0fc88a11132226c1658569118221b4447892f145228ccb18947d059a28ac33885a501e22d64257954f2fee1e24b20805d0be2186a20fc19d03be5ba42b1841f0eb613e40fc8a2689f3158c0ef819d00f6175413c827b053215d416686711c1624e499892d726ce2ba457082ed056612263ec8920859b01ec174827b2d7a0b9a14cc5d504f2177413d88c7059a0b9c08782993069107e2b1819d03be5ba455b8acd2ace228444b893d158a15d455d41f9ab12226c49787dd038209ec74689011bd1038e0ce800503be5ba456980e3033a2bbc0fc9513168507e607181f90382067457785d50bc609ec5a587e72ace37a445080b9112e0b9c345947d302a2cda20ec07b033a07ee174831083f32c6c2608b4a81c709f413c856303f22acc6e480e31686159c59b8b0b03f62c6c2628b4a83f7158c00e85dd08d6111421b40e3833a2bbc1248a43033a2bbc00e85d504f2177400a80e304d2099404586493069038e13e82791b922ca4521807b05d217742dd87b70fe25c8c5a78b4b06fa1c0c07141f9833a2bbc1248a4300f609e4145837f2662100444e8899110a21b4b16954f16522c6c0fc8b3708d62c2a0fcc5670a562d0a002c19d00f609f413d841f07a60f440fd87550f6a06fc11381cf03f22bbc5218ab3166e28541bf82490516001420e854b0a91107647188e9110a228cb16949108122ca45a187e30a622d3a002c07b03f2290c0fd8ab3051609f413d83d1039e285420f8b37044e0f4c3da83b504f2117c00282e709f22a4c2a5841d09124ae44b6943312265bb4958850f18ed122620e827d04f60ed413c8489261620fc36683490a1e17e22a5c5630ace16ec5a144f984f209ec98192af2672122615185fb28661712002c3b503f2290c0fd8ab304f6117c03d828b033a09e4172800526064abc8fe82a31b4a2592002c1f9148607ec559827d04f60f440e78a1505ca117c03d828b033a09e400292ab23ee07d44b2930b1032253c4298def260900160fc819d15de09f413d83d1039e285454983b5148607ec55982e508be01ec145837f04f20a8c32e80a310d62064002848912ca47e48fd92071d920cfc8ec448984f247a495692bf03de0cfc91f4005876a0a8ca19884b10d221f40fc827d04f60f440e78a151526290c0fd8ab305ca01ec14582790d9a0d2400291e903ea14144a9400584fa09e44938005007247e20fcc27d04f60f440e78227037e0f4c3da81fb033a01ec42d887f12820a2c0fc89f506fe152c24482e504fa09ec1e987c107a2073c0ce89f50fba117c4f4841f04660ed42df841d09f21e0441f86930b36282c24797f312ae131c4bf469380f61a4c204889910da553c42e89fc8d27093c29c89b68b7f281c2f3802704f21e1447f854309da4d3a27cc27d04f209ec98c930b25724c9c20e865501461e047649355067e495a244c07b083e281c14582e509f212242df44f9876a09f413c827b26964ad498393170f0a1e042fd8655268e4d3435b84f92689152e0ce827d04f60f440e7885b10fe07ec4a081f913ea0dfc03d841f140e0a2c11381bf07a61ed43aa83b505ce152c22f88cb0b7f16ec505856511ee2384abe454b93d209f413c827b0a9647a48fc91f7240225ac8fd865d014621a4a198ec910fa212c8ec833f240e0014493454b80f6281c13e827904f623944b6803912e24c1c98b809b29ea16fc349829106aa152c359887511d125c601c827904f60a8c04e89712616253c9828f371bdd25c650385e7004e09e413d88ff0a8613b4984496d84f209ec95582a32569239650385e7004e09e4435881911ca253c4b292b9256a23fc2a184ed256d2396435881911ca259601c896491cb09e413d92ab11ca4ac24a7c5d5002a123421648e5807659aa0fcc07b033a09f413d83d1039e216c43f81fb12820a2c1e98755083e0ed413c83e115c215a40fc894f05ce2394465896d25564ad48f482a315ae21ac2468819256200ec4b2496d84fa09e413d896d23f247dc900896b0cba028ca198ec9109647646f7850f23fd25b61f0807b0072259457488190d221f644298287124e378a4b5c27904f647dc151920092cb01ec174827904f60c440819075017e027498348cb802e179c2ea85e30bba232a472c27b07c2107c570856900f609f41e881cf10fe07ec4a0828b076a09e498592b92406543c04d803912a6212c429943310323b34a7a893d0d26239443886b3017d254e13c92b92406) (q (ReplayFast.packedGroup 6 0x167c03d83f304fa09e43f4864f11422264112841f12110b36166841d146e12be51d830f09a2260a20ec2cd04f6001400e8015061e107459d8a8b29d61e1c0458489167e0b4431f9176883b0b3413e827b000a34ac187841d093b2b342688992883b001400e8015093a1074045449d80f6175413c85dd04f623ec2449157227e45bc14582b3055e1b448b68647073a1e1c53844898baa09e42ee827b2586191c3c3898b00fa26fa20ed4eb11dd0b361668403878e2b5a166c2cd08060f6c20dc3c713f1100e13d92c104fa4d6c13c930300f60ba42ea85dd06220f1c514849d055e0acc8b7935d26d6043c323949f24121c8c9b680392ca50f1e0fc8004859b09f413d80051a562aec0fcc689059906c63c38646833b1be41a1405d8b46168458f400580ba00140ce807b04de06c420e83c7144e290c511854b0fba0b343ad8a3b0ce21a442019589049207e444c889b2fee01444479641125e18543c485f10a39100e521819d144e152451b84af04ae56d20fcc56903f10f1e20e81b100ba00140ce83c703be5ba424482cd0ce2106c55b8ae90fb213242a085690c82100a264c10308be2b842648ae50ad6092c68695971ba21cb401b9547117d132606b85752ab6160424b441b859a19c406b845f083613e42648acd03f2158c2b4955b092e2cc42c0c7b50ab313c42ac44c98492132403d451d882e1d6cb1895b70f121abc32e88050e5913e6ac4889b125e226444782490fba105c03d826f15922cec3c5875b2c6256dc34897f70ad21e24357865d0e5a18ec31b88048837562444d892f0fba09ec20d856b0eb21d6c5668ac5098a255c2bd93688913067400283c703be5ba40d8807b15de092428e82cc878f10741e38a150b8a2d2c2658b42878f06c420e80d7000a06741e396e909125fb453c448987ba16021e3c1b1083a00140ce82cd0ce216fc27c85c5078e2adc5628ac90eb2095c2da95b4878f17542ee8649078d100e03d8ae915c21a4424443c78eb613e41668671003a09e400a983501220f1c20195b50ac6186e0ad951e878f01ec5748ae515c21a443ec83c70c822482201c07b0fba095c2018b3b113e1a4432089252ff917e6c098ae504a227222dfc19d13ea283c2a484cb14150a6628391a0836306c40ce8ad683630014514819d00f60ba4188827b0baa178c34582e701a65ba414c819d2dd22c2c55d8aff13f215ac0fc405d800a067403d82e900ba06c42df89f50b8a0c422dfc5bf033a5ba40fd85c584be00742ea85e304f6034c173868b0b1e1ceca8f9501022916fe20e854984d200742ea85e304f600542a480d305ce1a2c39d8539012204522a4c657033a01ec13c89e10532283c16686910ce2190496e9337055e0f6220fc6ff2f3d06c600281b1083e15245a183dd1591152620f819d2dd201ec17485d50bc609ec2a485630622034c04a82e703a21a2c2da83dd2fda2a4a2dacad30aca2b122a4c41f033a01ec1748311033a5ba42ea85e304f6034c173868b09f215242c0d7ed14e915261ee8549166d152e52183dd144515263f482570ebe565446f88f90b69107e0ce96e90baa178c13d8a79083e0b9cbf6868a89f307442c1809483630174002819d03622bbc4fa8ab715ca13e41e3c07b05d2158c2b28ae115ae07441e344f9833a2bbc3ed875b00f60ba413d841f05ce19c4b1f8951112e565457081d10afe0254188441f81be2b5a0d8c05d000a06c45698a15168613e420f864f113e249412b8a4300f609ec173854916961a4433885d504f22d2c70597f726620acc96b454984f60b9c3388a4300f609e499a92db26d20bb415997fd169513e6327889904ae290c03d827b0ac613e405c82e70a3b19c42648b4a89f31fa42cf807b07e609f413c827b083e50648fe920924160a2c17683c115662054484441f81be2c2a0d8c19d00ba1f7420188a11136208c497841f095e06c405c84f901be034c57f856300f6009c00e8023002a159412b8afb13320744072810700fa196c12c98a289f3282c4fc80d7099a25fa0d8c19d00ba1f74201889b125e107c257807b04f60b9c33881b11416095c50784c98d221904bfb41b184f60b9c0ce805d0fba100c44d892f083e12bc2b1889d10c209f42ea85e304f2506410a841d012a1a2c264837306f61c5416898350362059c1d944c983a2158c10a807b04f2132427c828b2662120c2c08455265d13e65538565154513261c5837f104205644e141fb83f601ea257c07b05d2278451b890504b60c42201c27d04f2101c201864f049e0df451b883b13a5107e3ee805d000a09ec20f878d0ce20b9ca898a0b01be2bfa20fc19d00f60ba43ac875b158a27c40e88abb0b060f1eb1c831081c7037c55d405d800a06740ef96e901c601741e381c1156e57ac56443c7833a00140ef96e901c601741e388a112a25624572841f0fb6092c2b594ac878f067400281df2dd2038c02e883d078e223c44c89492b12107e13d8ab715ca1d6c3ed962b1202106a1e3c897107a067400281df2dd2038c02e807b05d217542f1826f04f209ec1e3896f144e2adc57296312b6e15acb1582c9201e24f405c8037023a2b8417383110d162ba408184c520ea2b6c409846b0ff20a3499843c7907a09f413d9589113624bc1e38ac90ad658ac80780b9027a0b9c338878f0d9a0d2453a43c7ab12226c49795b700f6) (ReplayFast.packedGroup 6 0xd7a0fbca1d151e040c00e80150b321db404589bf05a22ec409bc07d026d078e002827d04f634ac53a80e9804653841be824700f60394081827d04f6001469583f3003a09e400a8c650f0e53ac04580e9152e288c56789c50e0a0a2c03e817306ca3bb44448823044a079c08340e98206007400a8023000a53ac045878718ca091c03d827d04f207040748aaf147e276c145807d037e0edc8ac40e98206007400a8023000a53ac045878718ca03a44e18a1f00fa2aac16881378c7e1b42074c103003a005400294eb01161e1c03d80e507e603a41dc83b7026e06fc51d869129ba1f7c0288316837f01ec13c827b051601f48ab4137803a005400294eb011601ec13c827b13761224145915681d301ec13e827901d226ec14582d113ae18fc98d40e980f603941f9805119e5008e13e827b000a34ac03d83f304f20b3401180e9026e0c3c0df8ac9141628dc4d383bb076e091c14580e515163f9c3c394eb167e33cc4e941bf826e0c3c0748023059a09f413d80051a5601ec13c81bf09a2264c4cc8983076e1a24145898b263a1e1ca7586a5135e5bac4bd41bf8836167c09b830f01d2008c166827d04f60014695807b07e62b344d583bb076e0394547878729d62d1c67989d6826f100c011827d04f6001469581bf05ce1a2409b83db157506fe13e827b000a34ac011828f037e0f6c56681f709a2078a0fbc27d04f6001469580d7157506fe13e827b000a34ac011828f037e283a074c1f701d22a9c572821b151507de07481f715562ba4547821b872a06720fbc0e9004609f413d80051a5607dc0fc81e3078e0d620fcc07b05d230920fbc30f03ee13444c741f7803a09e400a85990eda022c16884d113064aec1ca898a81d3008c13e827b000a34ac1fe828f01d2283c09b82e7037f13444fc80d703c504de34489f881d309f413d80051a56008c1ed8a9701d203b63448aba81d309f413d80051a56008c1ed8a75051e0b9c0748563311d03a656683fd04fa09e42688f9503c60df4087886714460b4495d4023826e06fc01180e9000a07e454f40e9861e263c2688aaa804706fc20d82cd04fa09ec0028d2b004627c410d80e9156e0c3c24e40e984fa09ec0028d2b00f603a41458a2281d309f413d80051a5601ec327829511422aec10f80e501da03a441e81f6843709f413d80051a5601ec3488acc804706fc20d859f059a01ec1f9827d04f2086c98983bf00461a4417782cb0c9e2284112817306a24c8413c8a8f13ae0e9451d82d1168e190c99b42cb800a007400a8ae9151e0c3c3c394eb14760b440458838804709f413c821b26260b341e083bf00f60b2c0df841b0b3e0fcc18a802305ee100418bc87310e208941ae87b28047001403d80e500461a2418b4359861e2b5a18bcad7061e2662011c27900f60b3407892af000a1dd4011827b05ce4ce42fd867b1226246ca1688552d2637bca369331265e00cc23b810f22b90c5613e827904364c4c18a8317059a0f041df807b05920b2c0df859f07e61fa432782951142226407280ed107a24243858359267209e495785fb037e106c16680050eea09bca39896703ee25ca1acc279255e0014137868905ca47f401c897321c90a5632794b105ed086e166807b059606fc20d859f000a1dd41f9827d04de0bb414a8359258a12bc20f87e90c9e22641e2821b03820f0c344896712124dfc38385fb28e50f163278899111e01ec14a828b000a0f143ae84c709931a2451444c784fa4b14002877504de4dfc2fd896928e512be03d828b095d107e03d828b144d0d6603d82eb05da167c1f983bf08020d6220dc25704aa092c4fa830f12fd10063f487e10fca2ba441a8b46837f04dc55382cd00f609f413d80051a562b2416481bf08020b2c4bc8775003a09bc13c801505ca28dc1459313255e4ce418b83150bf62a2c20d915d021e022c4d394eb15ca51cc1bf869527a5106e2fd807b051609bc15f803328da212c42787f91092245407680570d2a1c2c33a949910ea187a200c07b04f247f41458a36837f001413d80b905ce1a2457f4137883e04dc5728a0b15fe09f413c8dc91646168c124827b000a34ac56481c100f61a2417380b901ae269c07281bf11424ff420087e306fa219c59f41bf800a01ec1f9827d04f220f411281fd02da132209bc27d04f600146958137037e086c34482e701ae106c4f8897f0392131c503957b13f9106e0df827d04f6001469581c10386264c56284c72af62afa10dc27d04f600146958abb038227e209bc41f0806107c20d807b059a04dc32788a1107a22643f482eb01d203b4072821b0b3e07dc13c82cd00f60bac13e931305de372413d80051a560fcc17485dd15762bdc1e089090dfe1c0cb918b07073229f20fbc279255e09f498980050eea09bc13d868905ce4ce405c80d70caa17ec0fb89630cf6047401e89150ff904de20f807b05d213e4188859f083e09f413c8dc9000a01ec1f9851d0d122b5c12b864f113a228449d822502da0dcc1bd837d0f6e1efc38a95130ac61e7c3668af7026e2c1a28ec59f083e001403d83f304fa175413c85dd04f60b9c05c810f306a191c67f88670e2a17e4a4f837b0f4605b42b1880b106e22640fe864f13e913e600281f9145113261bd85632b99107e00e80150b321db4187808b05a220e44858a36833b001413e819c883b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ac7428e7b0ad2339a2f5c5e719da159467245e78ace15ac73f454b8a96372a2f1c4c519d2159c73e45d38b4e16a42d68e671cd2159c67045c583e6419a2dfc11d205d16d62f885f51fc1168e35686af210a1686ac0902e8aa7153c2a9421fa0a6087a219c433181e0f74608459f872a174c5da83770f6a1cd20cac7f30e6a06522ccc6f30dc60bca2c2c24f0fc65ce22c1c6af0bee1e0432a86db125650cc43b8d768b03065c4e74559886a0cda2a5cdc31b89152665e85691bb114d6396942d285113262c181d1099101c603896c4897303e42f084b90daa12da28ec1db0ee25e1a27cc359041d132612d94da84b3096469a820c898f0a24a848627029912ce07f802a895f164c3d144a9819e5bea24ed71728724dca1e3c4830cc6182c312842d001e0044221844508fa12c41e383e30fa619143f580e8891317fc15e8c812d9d11de2ee86270c4a01d4015446187c60f3c0ee441f8f8e1ee43a9441d84e259a220dc629315d005e00b86de8807005c71c4401802e5e82097c017025d088e00b822287c7005c23043c7802e14d20ecc01703b1030e00b80c2839b005c0e643c5802e62621e1c0170e1d0f0600b95a4877f005cc2943bd802e52fa1ddc0172d910ee600b963286bf005cb1a435d802e588a0a8c01702a10d6e00b95ac86b3005c6ed4357802e56821a8c0170f490c7600b94cc862f005ca554315802e509217bc0172845061e00b81868057005c01542f3802e17aa177c77f0cf10bb636d85c912b90b46b6388810da50b3601e9652859751b4b31907485935a648a8429584fa09e41cc8866851f05d412e428d8a5e1c8213dc559092d09be9619839227d09761279554844b15741d6421f842e3f4c15b8fac843708d457641fb84fa09e471a408b8496022a0fcc3fd15b1072e07c8eb883931f7c67b41b18eca5fc200ec01d22b506761cc8ed6833318041ab4177873636420afc5f51f39049e055847681db06140bb40e9890612ca071c57b17e902ee01b925481171f6c6de407b8072593a02ec7e30e19009e1c7971e80470fc40af401d85764ca200ac1cb2fa500160768a29000a008c00a819d2ed6034c02e810301c603a40ef807b0bce09f4013827904f600749819313255e47f416480390176204c43b808b1b9213b418e9332811703b402e8a9e803b03b402e8a9f04f603a404592c101c609f496283c1077e01ec17582ed004603b400e80050b222b5c57f82570839022e03d828d00460054069827b05ce19c4002819d2ed6017400e810301c603a40ef85e704fa009c1378279055e0acc0cc8dc9011613b4168872f277e4dac90e8419024e0b2401c966e833301ec54d8aab0d220f62045c023000a09f413c871506f6165ca0c405d81c601ec02e82c9002a040c074802303be001413c85dd01a6022c14592af23fa0d542fa85ff266e528499d408b81da28a202ec01d002a038c0748023000a01ec1f9827d04f209ec981935b20260a2c1ad834f144e28ec788819d0d221f9c44c976b12121d7c519401d861e005600a8005004607ec7ac80e9147612a4547401580f607e40728023000a07ec12e87ef1006038c07483f304fa007413c80150d2206641a68dc9101a166402e82d1011620e451981b1145e26ec0e4875f0fbe05d4381824d291d06660768a9f004600140fd87ef00f603b434881f901ca3d6407180e907e6086c2d081c90ebe29f42548787312e28fc0cc89ba8437008c00281fb04ba1fbc4018f5901d228cc2548a8683f3008c00281fb1eb203a44c184a9131503b601183e30009038e13d827d000a34ac01180e304fa09ec0028d2b01da0b9a074c0e9033a001413d802301a60b9c344859114fa053c0df8b0315fe131457941bf81f221720cec017000a09ec01180d305ce1a242f385d50bc61774a0b8717026f161404a410780fa041a074c1fb01d201ec13e827b000a34ac011825d0fde0ba4ae58aba81d3001401181fb1eb20df43f7825d100601ec174801d002a03a4c4b86130f0e022c16895cb037e06744c789c3143e04dc557419d80f61a441f9819d130628fc51989bb01ca1f7c382805103921d7c1269706833b01ec34883f3051606744d1897b135e16843af95f4833b01ec14586910d6621c4583807b0d220fcc3ef870500a206741dc87b2837f007400a808b00f60fcc4d58a3b1662275c5558b4701ca16840e4824d19e60edc0df41b1804628fc4068a1e833b1c140d88051033906c603d875f077a0bcc519419d8e0a1f7c03d869107e624444458875281228a2074c07b000a008c0fd825d0fde0ba4ae58a7c804703a432b802281d303a40d881f904f20674c1a89e083f303a44f441b181d227a4011827d04f6001469580e913e2283c4f0819d0a7226dc32080830da106760ce81bb2f8503a6011827d04f60014695807b04f203a40fc8993135606c410d868f130620e44c58c650f0e263c4d7828b0c7e38c4986421b83f207ea0d8c1f901d2262c03d81f905d20c442ea85dd036107e601180050b1209a4346800481d3008c0fc94e101d2040c2ee821b043e1a3cc388838843f001408181f90992086e011800504d609ec17395db2fad07de13285ba83c71fb4ae040e983f201ec072802329c20df407481e3151e28740fb8a710516526443788852c5a2a0c299807b143a0a2c081801d002a022c4df81bf076e) (ReplayFast.packedGroup 6 0x1ab47a7857112c10a1602b85070f761f0c2b180e70ce21e6c05480570a1215342b1822f046e3efc7e28ebb041e187c2de40e78152015c2e982850906039c7e280a901ce40e42b1823700ae142411785d30922083c31c42e38152039c02b85091edd039e2e980570906124428485070a9a039c7c08f9f1e5e3e1c2ff84a30a860274c1b943508c5039e2b1823700ae142411785d30922083c24185070a9a039c0f88919216a3b4486840e79ed23d3435685ff01ce3d3a142c0a900ae14247cd854d2162141c3dd87c30ac61e6c2e98f770b7a07cc83840a980ae141c142910901510a161718783050a015c284854d0ac608bc11b820f0b8641947df86398c3e3b422f1c0570a0e02a22e1c0570a0e1cc405442e3850a015c2838fe0850b0b8c02b85090ba6002488484850b7e1ab43bf8f9b20ae433408f803d1e9e234c1428f648b7f015c2e984850a0e15342d385a90b5a42d4868854309462f9474b80d50ad63b422a4d42d1192170a171c0570ac608dc284822f041e141c004834b0b4e16a414d40578b4e015c17181b30b5614fc391850b0d6e427427a90850d5a178c2e985630f861eec2d485ad1f7217fc36c8933125a215448a879f20c21e0c2b685bf1e92425c245907f0a86128c74c42e38d6e3c0402b850b213a13d4842800920820b8c7dc834f80660aec37842e38d6e015c28590ff21390a6e2a4856b0aca32ea02bc5e30892015a02fd461114e21dc08e805e84ef065c794405f8d5e5bdc2fe94612b6622ac1c48d1e80af08ec00487c90ac618e428a958106ee178c20a85a90b5a41047bf909d205e09dc08e86af0d8a017c7808057032e0524412882b0ff224c404b8961212e62cc83f809d01463d24171901880bf047400490410bc655347fa861d00be0d3c7f6887910b20a6c1578fb88d8b3dfc01e8fb88c731adc7dc86b71efe13cc842811f001241043a285a70b5614fc0c886392dc220a47fa885118f1171631c8147023e171235bc4490bc7178c347c7450c99178e2a69079001241142b190b50bfa178c28a8f812b02518481888a7115604743578877123a56ccb7b83890db1178e2fe854d0ba613d485185e328d622ac48e98370f06418a2f1c54d007600d47a58f050366035c04945bd8b5616b43628cfc8153158c2f18db0801316f40068009051202a22dec0090d1e174c2b185ab0b5216b43a886270b7a5464763978b2a46181c28a84ed004211fc24a468f85121f443e187bb098e22f40a640098b4e16ac004868f0e923de2347c68f1dd200242838fb90d6e116400646b79f723ba42a6844d1f7d1a5633a8f048d1f1a3c006863b0a9a1a5435b907908ae3c1235bc68f001a18ec33a86958a0e0022347c0090a0e00242d385ab0e9214fc0dd868f0d27116c780468f8bea02a415986aa8b7f1e14a1e88bb0b7d1a3618383108cf700e4b28467588921144780463b8376169c2d587510a7d00260d180088c6f119c00584da8b7f41fcb3290188b7b169c2d58751212116d62da85091f3516d620a82710f761f0c2b1879b0b5616a42d685fb0a1213c47cf8f731f161dfc30e86ad0b6a33d475645b59f16150c7c396651eea1954a39459d88623a7a08dc6ad0d5e19d47e540098ba6003480385b50012046c159859d027a00f42de85bf090a18dc00685a70b5a2f9c087845b1e5118de01e82b30506212c428884f1192247448a86370c76172435690730c9f16ac2d490371db2438a31dc961219a13c47a790e28c6f00f4159828310a224742d385ab127e1abc0c88fd50db116fe2b185152b021aac141909d212e40bc428877f0d5e20022ded00705ca00222cec00d0b6a401c08d82b30b3a06b4355850920c116760d688470ac6193c284859d0d5642722cec6ab212e0a061408851109e247448a86db0b9251d208dc00d200e002408c811b035a16d42de8fe10b3a16fc7dc841305be0b947d395031fb516fe35486ad1dc63f2a2cec7831f65046e7dc8563027a145431d9581115e3eac41687ff11cd04667f0800d0ba6158c3e187bb0b4e16a42d691090f363f6c5f3877f0d4a03543fd4009801a16d42b1822f046e16fc0048f3502f207c409e820f023218dc3d590388233046422d8ee8823316ac2d6867b2071002600685630b5608bc11b85ad056600247b4817903e204f410784f121d2047c08c811b0b3a3ca4a3190b50cf732842188ca28b3b01fcb93411b8b4e16b460c84bf1829046601c81912cb60512004c00d05660df40049683004700f476d82832cbe21440c8891d09e2169c2d596ad1ea5002600682b30b7a158c2d385ab045e08dc2ce817903e200e409e820f1dde0a0c004811d0236212c429885110ae20ac40c891d2d020a6c0a380bb07e603941268023023233e48a086dc8b7f00342da85630cf60acc3468f4902f207c409e85151dde56042df468d8cf600342da86aa8cf7158c7f08fb91e6a05e409e89470a2a19d6ac08faa8cbb2e0c5bd856516f9196e31e86411951195eb2483aa8c9f1e0c6d8463b8be65bd231bc289298e0ae4774461f982e3dba309ced9209917ae2fe953f2e89178e3bf878320e1174e2b186130bd61f0c3dd879f0b5208bc11b850b0422178c2e945eb8c26158c2d382370b5216b42f58095296a53ca309c5a71b8a158c117823729aa506c3094615870237f227fc4ff1b65184e2d385a90bf3)) (q (ReplayFast.packedGroup 6 0x115ca6045a78b7262822d1c5a3099613045ca85b91ab5168e6b58b97097e16e46ae459f8642167a2d0d5110cca12622cec6070c9515c630097448a9b01bc03580bc8a3708cca5c94170d3212ea288c06710860b9a27cc03703e2517a231c04508c5136e05880bc87071c54bb04305860a5ed2038cd1717620e0c68d4009801201c220dc009083512ae00484f8878f00241e3447980121442231c009292910560048e52882700243c943e5801250fa1acc0091f750d460048bee863b0024b2e42e380125e8a168c0090d710a1600498b085030024aa9427780125d1a120c009236908fe00496de8477002436142378012582a099c009026508be004835883d30024a4d41e580120d420d6c009299104a6004831c8233002409440bf80121f4a05ec0090481017e00486c12e01015e0048071088500fe0058003017d008e018810530a90036ac8837a8013015c004800d023216b40d696ff08923e02006c009007e04642d585a90b5a112422a8807001a18ec0119045216a17f4a30805f115e22ac818882d123a3b64851811f0d5a052436c8723112502a6033958e801302a408c946320f2169c2d6800920fe128c05e844f001a18ec3018fb9208219243138ff5055e619c6ae41c7acfa0a1a0bcc1ef06a9046e0e3884a817b046400485a70b5a2f9c0878499281d0026b329019001211e425590970caa008c84e80bd122651d483040bdacca406400484790956425c32a8023213a17dc13a811b1e920464a319079017a168ca1988492dca184430e82e92b223fd20a6d52f007259f20a2c5d90ba2192208dc00908f216a42d68c8a8233002423c85010232003422a86928233002423c85010a9a046433a90788233153400484790a02115c34a411785f20b9a073c48f28a102f6209841520f102a6004850108f1015e004850508f1008e004850308f1002600480bd1126008a004c0230322169c02b87c900121eec054875303c902a60118057035a02a40cb800d029a0adc28380e728c6045c2279078822f015c00685f30d5608ba073c057001a3c04b0d8ee881530024054904100ae003422c8ef70896039a054c0230322015c00487bb0b4e16ac3e481788047015c01194bb00ae008c0a6800d02320acc2fa96f12cbe214c08b882b1df61712011c057001a04642fa8563004602a415e811b027a598428a86ab0b41046e02b81ad00ae003408c80a9057a008c3e480090f761d4c2fa85a70b521aac84e872b176205840b38c1d1912159c64740a98046015c00681190bea0024820905b00825d1445788550ce65a22011c11900ae00240548509035a008c82d811b1e7e051441488511269046e2d385ad0d79008e02b8509035a02a4a31800d023217d415e815f2cc2597c4298851023e20ac48e814703e2046c011872b22121b743bf864e8153015c3e480090f761d4c054800d1dee3ca43958bb103d2058462841798a0e54d20a2c0090b5616a40f88037028a146c08f86132055046e85a80570f55046611b8057001a00247d78fb90a0e3f8408c811b1e6a05e40f896cf1a2624c211bc057001a02a47749463045f112c7df40e7a8c64112054c057015206b400680090a12039c22c904081cf015c05481ad0b4e02f42d5853f02c214242858057001a2ec43958459213902f602b80090f761f242858752815308bc11d8077001204f40de80570ac6169c11b87c90b5202a473b821102f502a6117823b00ee00240de81e880af174c11f85a7045e16b402b80a9017a124408a8be6817b02a402b85090012039c05e82811e4502f605e800900ae141c28480a901ce09dc35685e30b4e16ac117823b037a14fc39184630da624c440c82d1050a3e1cb328ebb1eea535c79742d1817a1ab42d380570b5608bc11d8509001202a40de853f0e463c24b3282d11de50a160048197208e599475d901129ae3cfa13bd05b04ee3e7a140cf9b032e415a073c0570a0e1eec3e185630f3602f4117823b0a12002405481bd09e2174c2d382370b5216b40bd820f01aa121407385bf0efe22a45f240e780ae142411785a70476002405481bd192102f6117823b00ae142400480a9037a13c4283854d0ac61f0c3dd85ab0b5a428c7c5904d1e1e065c05e80e70f3631fc2188c8481cf015c28484f11f16002482680a91e1e065c117823b037a174c2b1823f046e12441078f53022a07c40828b52817b015c28484f11f16002482680a91e1e065c28390e9045e08ec0de85d30ac6169c11b85a90eea1dfc0bd90e30922083a054c05709e202f47e580bd0152039c2318284817b174c02b8429084e0f9427885090a0e153400480bd208a42d47c090a31fee00f405482af0de102f62e980570852109c1f282e3017a0a0405484db01cd0a06004805709e2141c82690e91ffe438c2ff82af0efe0a0483340bd85c600f42e980570852109c1f284f10a12141c00485630b4e08bc11b85ad0ce2124424180e7041e41348748fff1ea642ec2ff82af03e20274251828319e2214c266881901790b8e2e980570852109c1f284f10a12141c7c582e30b690f9603383e52a31136e23180570a0e1eec3e185630ce21e6c26d90d11fe23aec32a95791ed1136e08f85a70b5a1ab448c89611256232426d84dd0ace1672231c0570a0e1eec3e185630ce21e6c284854d0b5616a42d685431d323ab421890b51f02) (q (ReplayFast.packedGroup 6 0x24b68a282af22b9249e493892d25ba0aec8ce492d857a0b048a24927a71a4b1c15f918291ef23dc96392af056e4b7247bc8f7057a0abc99b4921a256494c15892429233142428398488b57085c77c82b11f610ee622892e2816716ac05983b883a70fdc0e94911a9824612485d7171d55071e01c81c6920f140c24f490585120a9c263c217098d240620b8ade91ff0ac49a4432d86520cb41d448fb84d2045247cc5171fa923de99082b32719074e04881d30da923be0028213042a01140e648e98e3a21e2473c1d90ab51a5611a869491cb4b6c8cd82bf278902de11880b70629238e1e68135066d237e1fc8315005602f409a837a91a339c43a948cb83b216fa463c3492a760cda460cd4d070a37ea459d18d27460afc966435b915e22ca120c0d504b652bcbfa8125022a09041ad48b9824a1ffa459cc4d051e3822457c17304b922ae6168d47070234c2405c125295e530c40548a984ba3102386c1e90e191f6e19087da911322245d848a7808e2eca44dd56f0a7d1c6e38d863291274c8c96482b3272d223e15b82bd2561222e157935891130e441c68c3c9103182cb33402782ea009a43fcea91a85005e00280170f3921f643e845b08ae4e5a43ed18508aa463a43cc3791d4e0dea43ac23106da21c2439c31505ee0ec2438c3b104c22002437d2f1229521ae6158d5f071e3512434c45b2291218e227845122a1217e42f93e708b646da42fc44f08a247423c9c79308591606018858090b712147fc48599b8a3e546d948479a9e318241fc2a7107e0a92422c43f088220fe2e6969680e301c45d8838d1bd520ee284834a907310cc60f42d185a208ec1a445bdad2216f4c058c5c8b7b16f4b4648378e3a0dda41ac71d2b3920ce2dd853e904b1c741bd48238fbe1cda3f0c7e10fae3b021adc0f306b51fee3fd856b0aca34023d5c7ab232120860ab802a902b1b54a434813aeda5c8424b42adaa661d4c38a82ac827304e428a480f882a1dca406d6e72eba4bba0c7c019031d202e004844687071fcc1c148058fe654ca401c009088920062a682a48fff096c10747fd8e3a02fa2ccc3990b321d4a3f4c00908811f963f582768fb70e5cace47d3870234da330c6610ed60bca3e8c8450e360bca3e4c56b196d16f62de83891be51c7638e871905e519ae33580be8f871fc42dd47bb83b602f23c6c78d242d063e010818e8f671d043a780be8f631ec48cb844923291ec6228845727591eae22b93988f4b001418b87548f27140424d478f88aa4e1a3c6c45524210f9ec2683e68f174d7c22a93628f135cb49ea91ad089646da0c5d36f0f12062c8b94789889611348bb47878f121e1c8ce47898f0e11449da4787889e116c8cb4775a71a116c8c1477187861d4a3b6c633062d0bc63aa87bf05e11da63b387548ebf1c543a9475d8c5e3df21b8c289042e08ec1b8841505e51d6e2cd83e32ec91d5637787358fd61e72398c52d03c11cbe8a9845b25f91cb6119872b8456084238bc7bf0f6a1d4a104c209228e116c973420988aa115c8a842038412080c05e470fb08e0eca386c18f01791c2e374834a8e0f203c1d846ff8062595a36fd2dd08b2451236cc36720091b560d481b701791b4608881090179018e031975e8d8b0f8c1a346c3806e214a360c1d90ab91aae26586aa8d7b07cc3c28cc2806f00dc415881929fd1ae67d188248d6f59dcbac88d08c4705bc1bc86230c891aae25f8e048d2b1f142af46138bfe5bc22fec50909e249ca2f9d7cf0bc7520417745d38a6e2f9a2dac7050b690b0e28082c2868b047c0f78037299e0002166c3c905cd0b0e32685e30ba618ec08982cd03d20fdc1fc8607003619242ec83370586068c2848344858718ec08985d3059a07a41fb83f90036181c32485d9066e175c1fa85e32dfe1c8c3de955b021e021cbc880192dba18d403b83a90a12403423f82c30935178e2e9863b02260b340f487bd2ab61bd426442cd8a0e1424166459d898212fc7604557898233c2264c4c90982395a264cdcf09963732218c557068d0b3611a86072f220b343df862307ca1672166c235059a1ed41f2864c859b18ec08781130ba6021c033806500365bfcb6e8607008e108c03b955b09e214a429f87230ea2509c2188235017e00641a382cd09350d1e335847e859b08d405f955b0c6a192416694e5079a0b0a166c01b00321d9c76542c3868e040c2d1830f06161a24725951f0bfa178c2f982cd07c2311c6f28da7058635ea218c723046a02fcaad81030c6a13243b4948b0eca0cdca5183470862184c2fe82cda6f249ac16693908cf31e1433c46938a0e0d2a33ac53b012519ce14587dd06fe1996c3784088c9f193c74f84c31801193e26697d88c77075c049463987c6157a1e7c3cf05b918de08f81f1006e1524412814a8c3f02740a645cb8bee194c20b85430d5a241c2e588b9285e18da30ec0370f623ff2309d2c70bfb168c725837f1b4613046cf45f3a3d64b340f892408bc7325c65a8cb1197e32e465694b31979174e023809103af14ec32641d383ae074c015443183f2366c6da84311b6d17163039791008e169a218c4312b3e22cc22e45c3ae3a130c2668d5a8b7f02cc23e45bd87020e3c70045b585160e1ca2142c382e60a2c161886310be20cc4368e5d034116b61af81148b570fe40c180bc81ef098407b80bc8b53) (ReplayFast.packedGroup 6 0x123434485092a3e131426444a7894e392a262c09302265c2cbe19877005607a4087837d00ee0e641a486c704f60d6e72584a713e6203c1ad44a78aae0f84199c59d1d46132c74f400d8a6e024c0858113094e0e643a7852d0ea21c54391810f30ee5c2cbe1837d001a0114231822f21de0c540e7837b218e1aa4b4a880d0cf617ac913844f244100364ed87150e465c2c0068689098a11f42a9857d0665131634480932f7e503a006c09330ee043c085830b001a0b8408186c5098a10d44de46c58126042c087810330ee1314bfc84c8898b5a5440685ff136e3fac50d965110a61aa4356881909da489483a9370801b5beca8f89eb0b2e08c42ca8a1113b2282400644a78ea214b429b80930226042cc3b870d0e9e1d0420a83a90616590c170970b2f860df425384c50692059c3628685281e12dc23e891713791b16362868a898b1b1c3d989c70ba25eac2ac83eb096d129e0498113021661dc386874107520c2cb2182e1021e5c2cbe186890d0e5fb44a583490a0a13d424b84a70f821b2c1e983bd07ce334466784c50aae2894725494bafda1c8c19c86c70f66269c4a580e3065207724d3c55909da0f9c4d389b71019269eb4a880d2ca217fc7f586ad14364a2c4d39224806f07c401b4a3792c6334431f8cd2946b28bc9e54a33800a26bc05a85b90f8e237a518cdaf12ce3e546f84a2fa776487430f92dc945b389472183dd1d1128ae71183dd1d0928a620a83ee8a97152c42c4a278bfe501a512c3e11c59288e6d98cb707c2372a510c587093d287ea49936500f6486250eccd319bd286e4db946c94330c94bf34a17a9ca106a3fec7950f221ff250acbc30fee1052509d04f2871221e190888710f108a61188228942312dc2dc86990aa1283e43c8962904f1a244134a0d87c61572505c5cd2a85273e5d889cf1762345c1c48c2094130cd44a5831c92db1d74ac8980129ca02fa098c13112d9281e2e782dc93bb0744503408b9a32022c69149cf872227724cbc997139d281e2bf87fe940737142658dc6940330fc1c58db293ff2ec432198aa93fb608c6aa863d1aad199e333847c927f1f1c3dc96548fdf1fbc49f466b8dda2f0a333c6670cd527ee5c38d2509a2348a4fccd550996354a4fac50108fa13c42ae49f3af9a31ec25f8c8c93e360042dc49ef877a16e24f6d8251aa9022e693808b192d088e111841e93d7096ca9d49e9914e0e724f3c8071b021a6c0df49e59112308468d89e3871e2ec24f0c7e507511f3625b84b52c1208ac11c87cc93bf1d9c16e49dd870e30ea4edc3f90e2a10524ecc5cd2d09275e2c597ee93ab1a143b849b7808226da4e9c9c107dd265e32189971cbd274694392dd279a4efc49a96752d15273e4cb8d4893971fac3cf47fd87f21ff24e4c38b06fe314a4e3c14f2fc5271633f871d1387053c209499d9a7202fa3e9c75d310602fa2d0c7d311810f261e496af066d0d7638a835c8637175c2e785df0b410c6618c8c2f133a352218cc31b063127062eb85cf0c9126feb8590dd078126f64a883e69377483430f938093734f8c9c192292ca526de01c803d23bd1b160a78633025111863a887410c6611843d944a78f66129c2dc86c4935f26bcb4d49b5a09e245cb4d49b38f8e1f0436583bc936307bc01b49af922e19ba399c733093d26b66158d2f07023512452c1f1275d203e26588a4841b096c10a820d046a104c4074557ac3a155c682496b92d65f1a4d5cb7117d9196e32d8d0b0c86329a4d4cca71ae635ac0458d3e934f07bc36149a5877a12ea4d1c7c1097526863df87c10c65267e0239816933b0e3c6b8499b864220da4ccc60b0906599a4cbc6410c7a352a452c7fb114926566748e431d025d5c744499399d218fc675499186420f544c7c7bf10f126367458e4507c233aa4c5cce91d120f8472149898bbe2d824c3ce2730ae18fc69d48e386420f4a114c22904191fee2d787fa8b0b0e3c2c2469782ce1a5a061c005018522ee2fd88ba8fc31afc2ac43298ed60ca22e2c7df0fc10e762e282c2832b0e740ca46c78d8e238a263c289098d261631780be9307105c5714411807a10421aed78106b926066c38d43051637ca4bfcd8f195e0f7c6c1497d87222f4a4bdc4351db11cce399849888ff126423f857b093d25aea42896a91bf5c1446f49799bc225de6dc83e1197925d66dc896f98820e2c6914847908e25ba41bc83704f20dca4b9cd1d128236ca4b8c38d071631f2423c84707160e4472d496f9a8e35b41c78c2c87835e041e0478f8f1e4e3230ac61518dd25b609a80bc8fa30e2c21987d092a32544667432986520f4a4b5cc5d06fe312a202d563080925a6002835e92cb5cd40ee4951af8a25424b1c96512c523064608c668fa30e2c3e88c5a8fa71f4c61949679b72532c6d649659c320f841ed8d4092c732ac64d8c9c865b0cb41e9495d9ade32941f08d46827304e41a4447188e236a24a7c94f2335255eb4d83612a2109461288c5c92a702c416e49519c2a33541ef8e46929f4f1422993b28fa30f6c41c40f78fa202fa045c3df0115033e6ef82610a9a03dca5340c7818e033c015494989ea3cf2407c1d1101d251e124840892830e345d8493f8eca02fa49ec7c10f4124e622791b8901f08d410d81cf101d0f361e6831c9263096c06a8114925f58e406a8124925b24b415d82b5255d)))) (q (q (ReplayFast.packedGroup 6 0x10ce219883918ce0f6c62d416b99a605aa0eec01b03b9168646089c90b411dce33687728d8b4dcc36247bb8b121e8a375d60917cd1b768889217057e47aa36bc71d06f11b16b98843f2d9618b41bc45c18d3a0404183457596aa2e641c78b8c8a9b02fc20d872083bb00640ee854c8aa75c8ca7e42b585760ad495c454f83ba00222a5c6dd0b821b5a276c46f098b05a4410446388c630f41bf8c3a88c70e2c1c28d9a88c36174969436b877a06fa1b4c54d2b1d0d6e2b48bf6868b46343bf919085b704c419a42d1877a12d2165c96319a228dc31f816a84f7603c20497bd1d7d05ae50e8e1d07be398a006c00d07f20ea41d887c502d6024c08782cb05ce1d54006969d021e0fe41d883f707f61d44168821707ee0fe41fd8099130209ec51684cb0a6e28aa165c16b01260b84440810f020600341fc83b10ea20264b5484551eba3f4c810803b059505ae00683f707f6024c087816b05ce5a74bf982d1808e5c2c503879282d7024c344810f001a0fe41d483b10f9e1ef4116823506fa01dc3a8816b114e40342dc852d2c1a55bc1ad416b821e14dc04c827b07ee08b411a816b090e084c147ccd10996333a0b5c4970ac605aa13dc45520d905ae10b83f707f20fec262414388c608bc2ca816a805b127c24c854f068d003604981130216043cb8597c3061600341d883b304f60cec37486fb005a229c023850d2cce21cc86e962f08060b9c519849a805b00341d9827b0df21bec374833b1c360ec4049864d0616043c081970b2f860da44eb828f05ce28840168dc902865a6c4f3864d13fa28d4406896309e63fac972928f068a4f6a0a1cdc90a3a0b6c23e82f30e3a279cb1786330462050a016c0930c9a1bac08782e707661bec374833b07620c2c085810330ee5c2cbe190dd2e2e56440169599134a175c4d782dd13fa0ed428e82d109da20347f589bb05224f6a147c093021e00341d9827b06d2275c37c86e90676386c36683b106165c2cbe1837d0ce20b842308dc9051e2f0c4ec943b1b0219344fe83e730ae389c4bf87df0d225e5c353428f9b92193408185872ade100c3ea87b70f6a1ee4bc68633085e0dac1478feb08aa4b721b5c96319a21904162836b1072287428c8ccd19fa0f7466c4461821e275c37c86fb0dd21934185810b02065c5cac889a513b2161c1d684f30a3a0f9c406896319a23fac320928f27b60d14913436b83ea07cc8f14369801a0ecc13d86f906760ec4049830b0226042c087970b0fee0da4173836b00ce21d4ac887d3017a175c1e74369801a0ecc13d833b07620da41b5cdc90a7d0da600683b304f61be404987f707620c2c1b79717142a566444d427b801a0ecc1d880930226042cb8597c304f6011419c90ef11be37243db853f059b1414aad427b801a0ecc13d8348858b4f747f592f884f700341d983b12eb6024c18581130216043cc3b970b06d60c941b48367017a0b1413d82e72d365ed416e85cf0cda599c05f88272fda126c3fb857508c109ee45380930c9a043cc3b970b2f862204246848308065fb431981dd0f8209ea162c37d001a0ec41d9836b06d20d9c049810b022602f4bad864d0616043c08198772e160b14173969b2f6a5fcc0df89fd146a503c4eb955908c215cc16682d10f0a0f367148e4707b633b2168d3df1fd64bf2166d40125f248cc08693ee858b5d6c049864d0616044c08798772e1601dc33882cd13ae55640ee852b0ae6556c28a87d52a3a125c4f389fd07ce33444b1898d12fe1a44353892310c224ec16288231fd61c0c7a0922723624a3a166c2cd138608544b28514859b193429f8517059a0f340ee973505a10f36326821509de0b4616889fd13a10b46516981b099628aa166d7ed03ba5cd42bd8514851f287c96a400d8e92003202fca170889003600680930616044c085810f30ee5c2cbe1805f07521c54147804508c643bc18a823711be0cd4b5782e6851f024c006830b021e5c2c3a785530126017c1d48715001a0c2c089810b021e61dcb8597c3051e011cb14802b11be07a4166987507990a3e3a7809300be0ea438a800d0616044c085810f30ee5c2c1be86c505a20a3c17397b505ba19b43d9428f812614dc087828f093e245c2a5428f8a5a158c29b80770e8237544bc8db9051e31023a0cf95099636ea168c36908c21eec16846c58752024c185810f30ee5c2c4f589dd05a25c14048896d06f608c4254455385ce1e7433689de88c30da405e82cd03b90b46c3a831c80bf024c18583992c86003439181130216043c08198772e165f0c1be87510e9e14dc296870d00be0ce428285092bce059c173988d0c1e127c230887f132a26f4320880d122e3fac4dc954925ca187c9ec405f8126044c08598770e1a0c2c087970b00be0b440ee86c5012601a445389e7088a154c20d46c58126043c16898772e160774362830b02161d04023842d0b9e254c1734741a81e12dc508951d0a291b16049830b021e15ec24d85ebad360b9a168c2cd0691017e4f5987505a2231a006c749001a01a404880451ce2229c049811302165c2c3a784150a5a279c222982d0836154c23e805f090e14521e6c74f079a1eca262c4c50bd6132c6fb8d490516362a2f5cdf51b120a2c6a344c59f2a13141ee8e0f1ade0a2c6c944c59a7a37b41458d84801b0034023852d0126220424197bf0a6e) (ReplayFast.packedGroup 6 0xcec37484030c622942067c005002a1a04343871d00ae0e5c1ca82e52fda193407589df05c2468cc0f820930063cc40cc946d1fd6214c40c80cf06165fd45209717141d033e18889d1000a612414f937309da127202bc64d13be015c187830923465c5c06789fa820313342658b96819f08244ff8feb1491015e32683ab07f2277c1728057024a3154a6283590a5e100202bc01513be0b8402b839b019e121c5f384a10412600c4ff89fb023663148d540cf80ae0e6c184840d000a005434086870e3a0fe44ef82e5092e14fc0c68be723465c5c21c84b1142e0dea02bc2e106220ecc5278be6802b124c00a83b1002a03ac1fc8057142a1c7c29f4057819e0fe400a80eb0fee2764a9189df05c20b941be853f0e3e105402b830b1292372419c81010966607a080c5150a46468a02bc31100ae1414c2489d080af14fc00297ef04da1bac0c683f90a4614540ab833902d237244e3849d053e232a00ac0eb13b2548c4ef82e52d7200540928261298a015c8d1401585ca277c06796b9072e03ac4ec898905c200541468a14802b0c44b5c839702c20d2417f81b9002a166c2ac810102610bfe0b0852f0f95033e24980cf01d6277c17082e507662764a91852f05fe098440591a285ff0eac1d9831103722f9cb0482ff0b81033e0678493861e5ac2067c2e513be5ae407589d92a460b841d9851f02060c2c0928261298a186c0678057092620e42d1451f931257fc18883b3036a2f9c28a96090a3e170241cca23306918c61d896b90c62106c1bd97f51459136e348890c896700142598a3f107112ce18885c117b5005600a88c681f703ec25940eb81d614dc07587510e360c3c4b380050cfe1a1407583c313be0b84172812529f6607c26d80953056132cc1744dbb03e165c51e84da81fb170407e4a3b87460c424b3c0eb13be0b84172837d0e360c3c09294fb14761d4409280050cfe1a141e18689306a606c4b3809514a7615c26588e292cf158c2cb8a3d1f2a259a51dc71b06161a144ef84d72e2e468a503c6eb06210736002809502ca0732075c9df000a03ac3ca8a3b2ab208b40d18a07234528ee0758795000a1be434489df05ca28ec1d783f9140e2946acc853e9477503ca6296b0938b0ef452540eb85c203ac2c495590a721fb44a6879f146e09a41d9852b0eca28b419c85ac81d703ac187871b8d125ac2075c2e513be5ae451d8a53024a03ac1d8852f06b2068c200c0f50882468a075c2e105ca277c529812529f61a24528814f000a0c2c1cb89c501d610040d1853f1292372438d83391d392526b8b89493091294e3448bdb14770b9417089df0d1229440028a3b06220494a6280f929f60ec429f88cd138a294a51dc2e10b825824a1080050d0a19fc38e82e12dc6170451d82a114a703ac2004a51876606e4a0794c30622293e2e09609149b14bc0f041c58f72071231fcd1d318a18fa51cc6b123e62b749134a2d945a0ec250ccfeb1fa50d4609883508d9714e41d940eb8ec203ac3658a1902711b2e27a83390d9516b68bc834881d71edc075411b9472046c6f7413bafea049409d85ac941328245b64a4b88721c6a524d1ab05624cfa521c4c70801198e1518a391485081e30198888403081c10080bc820304045f342ff86020bfc14f8df910ba121c3314a47a2be0acc8d54a458fbe5bf44114a43a7b2116c8d24a4182060c2cb8b907525c928febfa94af024a096c1e280bc938b0fe434289c48e4f17fc393946c947b52bc4e14a3b8512085c4e1841306020c4251cc45508ae46fa331c3f913b2111ca5e85c128720db43318551017928de0028685062e1e7a3b6c0050d0a1e7c3e0876c946b07bc9194a3387a60f443da97dc833306642ff85f527c128b6a71831085530aa48b24a2b8a621102512c5e10b820c4250fc10523d92876b0a8d72943707442ad4a11a152284250bc23b0805284615388010d8e131a15cd15525fe0ae495f4a0997360f7c5c5463f987e2e9c6e08d1d1b8e093431f87df2899281e3728791083610024f5d5510019277eac6897b861e22560dd800c87d322541f447cb869214544bd813881ef1efc3e387cb01ed16fe33185be93b75824a1085c093a317045f34971a5b6490c0f891ec92a3443416091f28fb70c843ed87bf07a5238e720977719cd1dbe3b788e29073166c21a89508ac325c472783911071153e15d82c125f1136e68c8c9707b6346a12cc15b04b10f8e1f1856084b3136c12c405f80be006400d854e93930c5c3ce49c7801202f402b80fb005526f638e959290c3218478f498d9a36349c64b8f911a41136e06c80cb05ee541a056c0ad09b50ee64c683b9228d26362248457229103f607e844090c32634778457590c215d24ddcd571a8630a43848d5093733fac8a146158c2a39024dbc3cb0ee526be4c084cd12f1269e22491b8931b195443a498196de2e924bfc953093d02de11c80b6815f02bc05e497d8a0a1e8a0ffc15503fe002401544e789ce5b5a4b6c24716c925962b48eb692a71414281834a92974e5c8c282bf25911bde37286f705e5245e2c4988e91bf036406583c091830b8c070486790ce118a43ac5fb1e0651b2430c861071625f2430cb5b071a2da241cc97118bd05ae0b58391086520861a196a1069507960a981e4901f01cc1e045e38bf6178c141446388c631123e9d89f09b1)) (q (ReplayFast.packedGroup 6 0x130470141ab861e06ac0d184f1037614ec29c85010a0e09840c883972212035c3d189ff14461c621cbd4c3099106ae0dd81ab0a7214042838261072e62f4185859d0f9a035c16f91090212514441f87a322ca0d242e885f9201a427c2ac47cd84c206ec2ce98bd06160e5c29c8501295e530c09288010d6260d48b281f50aad1676c5e83a1037606ac29c852f0a020df428382610b3a035c88487a310fd1676a5794c3024a12c4a0785571c96209c2ce83e10f0d16d6bde8dfd1ce616d46c647198e324f3239cc2830e72289a3cec7c50f391f2e29b859a873b181c1ce476f87ee41a416590ea876b0ed43218a1d0ede196a3cbd2f9055e4d421ced889073916762ce8d608edf15a42b58d648edb09144b6476b97762e841458b98835f00f443a41a7a466446415f91f082b306bc02481a702b223023b0c2a7301a53944c2419987f20664038903a8e6344ac94382bf24851c6694392dd119e4efa375ce171991153e2a791cb057a453a372d2872486498489591dd0bea1eba2f3c6e50f221e5452143718cfe1e5c4ea4295852a0dc20fcc5e703f115fe06f9782851b09e414643c981620f2209bc1d1026d0d761cc835c860701ac18144e78afe139a365c3f50fdd15161858544865b1dac19645998c4a618a059c26101650dc638a859884fb09f41b840178fd6005a330c381115d0ed61da8d071a1e159468140b7816e1b5a2dfc4ed03ea07cc8ed457181be5fb22a8c16502aa00aa1dac3b50ad6159c75e44eda4d64e2c0f8920e831f284c2e040af815e063c1f540af8b7e02bc1f543298bb21c64b9140f78f6e03da12ac2552ee10c9e33083d6843b011c02d91c5229a0acc8b141f9af4e3a12026c6eb009a0b940fc404d8dd614dc37585390766005430582e505c21bac0268483091a1b2c295842913d6193410e876109d908761a48689000a10fc1938beb043a545c3988551098215c2193c329064e186a3b0d51708b6585a398c4cf098601fc63d421d843a2ddc2608550887f33442678359af922dc45e383db1705013637582e105ca005430594892cce068c29585370a72013434583b3308e28941d8876f087e60d44dd404d8dd6005430585390a0214dc29581a3085a599ca4480050fda5fa40e287610ece0ecc3f6800f05c20b9400a804d308e0d6451284408e57325460d83e118c510c625a84b70f7210c2026c013009a38ea375c6eb00291c8611e87cf10b91baeb588be709061b9ea1c83108d97142400a46638a02005231fc85d096e1a6c222408d80c60232318c72d01c118be11988cb096d033ea108edf019d0826a1c97170411186e07d83bd10b90876261821c887f10fc668457197c62d7c3848bca86070c0c152455196fe2f441f08c048a471fc4aab451f89961fea276c4ed099e306c67d8cdd0e12342a276cb7916e62d4c3848b8089ab13545d784cd1bb9135626784cb175912f63148d80896717d482c44b1ac261fa2243c009145511c6190898f07a507760ee94a68897112c8bf443f899e13044d543598cfe1a141fc871d0ffa0d62218c22b0b7507fe10281fe882b5a6c3e644018976146c39543b592ca3b0a1d5cd751ada15ac654439b827255ac2d6435988261db217fc5b713390a8e4e1879701ed0a3e06c802a851b1e443ca86e714850796144821703c9082625b84b501fe60fa075c5970429005600a828f2bc20a341478395081a102c1fa82e5002a275c295853705c2277c07581a313b2262439084150d1617b48d18209300625344018f310ae61544a36805f0546212a147c2e505c2277c0758015034614dc2958539051a0a3cc0f86810d0e275c00283b10e3a468c10481e11fd62894b65887908660b2c26a8962854750cc1da8662851f03ac4ec82e5002a14ac17089df0346468c0f08a25087d0a3600a828d2bc2005429c853718aa14ac1be863f17610a3600a85370d950a16a7695fe83f3162c34b821483330fd41fb805682d3474c158935882370afc159916a804b14dc3264015802a1d4400a802507460c3c17289df05c2607c104980302361d240cc8f3113f651b47f5816910a504ee159912281fb12ec5f34025802a1d4417289df2d72005407582e106fa468cc0f820930063cc408d80fd0622040c09287490a5a00940cc828f076a10d41eb83d10f8204ec1cc833928da1f2c42588530b36121ca198819115a0a8c83a8571244504eec0f89791446132c3fd8f951a4a392c0e5916481fb1704296874f050a03f421f411b8e62468a067d717054a603403584bc80af07e42388cb2802b0b9400289df019e0a3402b833b067e013c09d80150dd2100c34382e102360bfa09dc30f07620984279813a85ff19340ab83a117ce0ef4525853e82370b944ef96b9019e046c185830f024a21c208dc0cf2842005402b82e513be5ae43438a070816103418483a102350a36067864d13be0b8417291a30412600ca108f31033251b47f5885310320a3408190751472116c88a428d8c9a277c104819900ae0b94798946d10a600547f580cf234650841709803303e5fb407580050ce2055c1d08be70a7e10e4201832902d2282426789a882d3206435889b119de4914282916482af2744188411b800a508415382a51002176431784c7003201bc03589a50862204a067c01505ca015c340868701d6277c00282e1072a0e5c38e87f7019e) (q (ReplayFast.packedGroup 6 0x1a242c8970b01260b9412d813707d6503c03181cc88ef164434496b104b6034c2c886890af507362cb88ee81d703ac17281cc88031004a5241cd8d1e62420b2c2df0d1905563db89f681d703ac3018605312103ae2cb80eb282650640b281550afa01940e6801908ee191ca5080b28afb164432686ed318e5ac2254c60709ad0ffe38b879a87931b1479e439b80723f8cb794375b0f661f42f7432f8f7a1f143cf431587161022117c17530d5076e0168499295202fa032c06511e614b432641ab8dea050a0b6d78106ea1afc1794089861e2552032c113061602a418780890c9a1d140d189c100e25c2cc3b97c300ca05b416e819b045e044c08580710a6e14b40d5816f062a08c402284a901e621620d5c3f70e1a073c0ed81aa845f0fdc1a1834b15720f24117419b92d62ae40a1416d821e2704032808907de0b9a0a1ca011a390226326874b0e7a1d14038970b00ca042c044814309765efc3e791750afa199a0a1c0890c9a2704038970b021e0c2c34f814307ca1d9cae44143811219343a587450f39022632687450346051403897c300ca27a40858603061e269404483f901325a940b64089b066193439e870b281d01960448065034619343a2834b0c9a14dc264413190ce2792044c065011208d43e2807113d2043cb8584f50a0a0892044c30f0226042c08c8089008a0194038800d061602a4be1864d2e1604c43a2873d07ca08bca1386c706850226032807113d2044c085810f000a02240a183f507f20cbc04c816d88c60e6a0a1c11902850226038970a80cb01c44f58065008a043c03889e9021612ecc19849f0ac65e44302864d2c1202a4bfc807707fe05bc0b6823106961a0c25480890a6e0ff40388d090e8225e47ca952911fa20c40cd84cb0e55066e1fe838b0336325c0f7898c8e83544c4b788a88d071f043dc8682811302241cf8dbf1b7614dc2658976811314dc044830f1b71022624f8563061e132c04446739ade34f46528af12b110ffe0328045021612ecbc886050696042c25d864d021e01c44f49833093e158cb04863500ee14dcaea85950ce50196038809100e227ac08584bb00e2043c4f49833093e1654032864d2baa14dc2b197910c0a582431a807707fe14141a58673861e01c468484630e8235e46f08d231b7219cc6d0425184a239041278c6e84a3095c128439780e227cc72583810d5601c44f98381072e6012385c413027d1b563dc893c8da3004c00d808e8cdf14dc29c83b086df470c02d911884270dbc15342018e12358a0b1c6411d89054e12d821302a6058c10046578c0e10b231fcce90996339a317c491091e1e8a2f5c491309516d688480148aab182c00a44bf897e3a422a7c629303915362a6845b089e46ca2a6d3e508a2472a2a2c54508b624e22a2d3e908a2474a256c52b1089111613886170b95106e97c845325d908ee11d89b7017d0f3e13985ca84eb09d42e543bf8c9a270413f86033066274c1e18412840325a410043b5883611121cdc44920850dc61ce9654864f0af415d91aa862f1e641b8421b8ece1cd2058c0b1043619b41e7427f8bba17543244261b02e0abc40641d78f221e542a641d39a36544c69141b58f4634acc1d417f800a0c9a098d7ab2f21030e2a788b28167001418b89ca811336eca898ddc810f03dc29440718166021c130807102b6022406980c2816701c406980710a7223140929575281d01c6059810f03ae01c40b080b301ae14ec0bf830f026225cc43e4131836a01c60598071030605fc13098a902ee14bca1b853906fa04c40f091a28263001408480d107f20b8c8d181d300561114098962e83a75eec00d83f90da2035c42c856301e628140ed854480e302cc087807083531ef466041518bee3bd2038c30f01660344064800502fe14ec3268151077e0584038887c82a314ec29c852f061e0c2c05982e50212032400280d105ee035c05c817f036a21ec368864d000a468c0a881d90882111413f863e82a319348d194210cae5cfc1be8005003627e4a07843d02a2140c37486f922ca186c17984730bf10546c0d839b0ac63e544fe85b51d0504d637684ae81e7372c3e48dc48167155400280b3047203cc07a815102165482059c5550c5e0c3c29d85eb0112001404381d3035206cc29c852f02fe0984185870b12a60d2c1a084f30df204d425683ff016612ec24b940e826b1fdc326973b066e0d4409a87c501321dbc2ae83b5143118be2f581a90a7614e4297855502fe0c2c187862f095a0ffc25d84c88c5f01c432689ff1d6917ae13081148b5b0abc99f455583761552183c1e1060e1704bd845558aaa14e4130857ba986503a2aac17f002a5314173849f0af619bcbf9439b8a2a16b42aa839a8357281442c417f82fe043c0bf810b0bd6599c2e6839d035614bc29c862f1b021f3c10f87188c5f05fcb3385d50b9e173404480870a5e14e436a8d810c5e503a2f5c1ab0a0e14241a585ea81670c8c0594797a74649dc0f892168e33040c2d145eb82fe14bc29c85eb0906279cbdf84c88bd705fc04484270f26021c085830b000a074c2f545ef8f2e61ea0c0c52f100d05fe38c8261035617bc0c0817f000a0d5a38cc26103565fd42f7c509037906ae0dd81ab01a606ac0ad8501117116762ce92fd0bee4bfa2cec5f50be217bc98041ab836a06aa2acce0d072f) (ReplayFast.packedGroup 6 0x1dbc0f981f124391dbe51a93c48cff07cc0f7923682a319fc2e481508edb1e0c95145adb042116c2d6467f8bee1b6ca9c94ee8cd7112493f449380d2023a1b6c48113690cbe1b68800863f0e640b741318c9a1a2433f866b0c0652240d19879065e195c009801105c2135c07587eb0a7614dc28081c50f3e1d9c3b2831d07d628142498131274e49d49c5936126f60c7c9d0432f8a020cba335c66b0c991abe391854a8007000ca36431f823a1abc18f474180e2226a2f3c2790bcd11fe3f6847e8e27011cae246ab80d6243a0e6c37d0399092e125876c84af0194049425584ae16bc684807104a911c63ed847085530aa4c1a4685833a26420ffc04903fd16fe1fe87d08b2328dc3d145778c4a1f4a2acc005139113b630487fc84830904085812f283e1f04ad744c98b1a626a25fc46b037d11fe3b28576879314ac76c42c98592218c43443c387864e74228918e8787113c22d918681830304ba743938b22349a13dc5bf09da48540f7927481ef03dc1e1853e830f14044a6412f897e01c44f5970b2f86061cb9886c50792019c0979599309213220c3c30f1c9601c44f981870716093c4f584bf00ca01dc1c9981708fe15640b995a7081209ec3ea871306e111fe1c594910d56227441896d487270c2cb21830f1c9601c44f98187071627ac03288a711263fac342418780e25c2c4f5830f281e035c25f806502061d041cb8187114e01a4221878d0bae1a141c997250f160b8423f418780e25f0cb8580650206168cc0b87c70f72011cb2a81872ed91d0603889eb097e5cc43628103061660042d147218dea0e0a25fc30f1c9601c44f984bf071619d633a8d6b0982356a33ac4cb291912fe25f807113e601dc1878e4b049e562c418889d292201dc03889f3097e0c3c725824f2b1620c444e805900ee01c44f984bf061e392c127958b1062227441788d502ea3a6cc5c9702897f3ce426584be8bbb158c24d85f88b5b44dc22a912c86b316b4973428186b2133466741d783ae1f9c3ee8e8883af390c3ec8e468087010c34d81bf0ce9010e3a0869b10ba08ac11984b5087210f40df87210bba17642eb85cd0ede1e7414085c7008601140eb87c9869613520ebc50303ae125c5e1479d9fd2129424c96b08edf1d0434d84b508723de20ebc7fd03ad104e3f684130b751d0634d81bf2b8d02a6967844f2595024605487410c0e1dbc04887408edf622494b45358a8614d23a0c76f2276011c9538741011d1e6e2fa88bf285a215448989030c8251ba054c0a925211dbe22d92a68e8301a4227929681230244228913a8e5701c462a40a988ae115489d92a70123493c1ce92910c021d04954872b0122010c8f3876f24ba02a40d282e929a6499a3b7c0650e56024c479958d0a6649ec3a2c34b055e27ea395c39d0e564a423a0c603073a4a44c44872b88924a5a101c289042e3fbc035806f04051c765ef8b5d17921c245ec4685a592115496745ab8b0e14fa183c8b704fa5cc2036c1e10b8201b41834087830e021a1dbc7fb31010d6e2b5835a859f0edc1674129ab9a1b5409444c78a0a131c28480990a161f141fb87bd07ea59e408780d305ca1e6c4b184571df1131e1fb83f52cf2043c06980d701e216aa1edd0c321f50f367ca8d2286a7223c449432580e20eca18ac3250651084e038984e83831efc3db84c7042503c638581c107b603c462e80710a725ac20e0c0f118ae01c43428bc081e3294c0e0819101e214dc1d840f194a61c2c07883db043e07041cc8e27048a0df469d86430e82020ca26852b1c4103c610f81c10e560f340788917303503c610f872b079a03c437c804c8383064438e8e2706a6615c0e080f1179201fc31e984f0c9a024c8c741c19a76615c38e8e270c7a0e3c18a81c086a7087c39583cd0df20d4a3a0c7df30ad0d4e38e8741130e0644c2798571a76070418a870b048a389c3ef8191309e020c326944d231e38fcb98830b2e2e267c86e43158e3a389c38583db0b4a1c2414497311c41070638e8e270fbe1c2c122835303820c5444e893b2e811d0638e8e270322087c69d984f0e821f8c04184e1027a0d2a3a0c72b079a087c5e4985709a2245c720471d8e161d041ed871d0a6e388a38ec4cb30ad1c2e3428b7530ae1cac1e684cb2bbe339a342c4cf30ad1696041824f0fce1904c378314854714dc673421f9b6632dc1ed8daa83830d4c6d9872b079a070448b835303821d047138705032216f46d9872b079a238cc478563130e309a0e0c7411c4e03c403c8bc881e31cac1e680f100e236cc0a7867f0d0a1d0400283b114a60fe438e870a81e333540388c5d048a1d04713872b079a615c3ef867f0d0a36cc0028d3b130e613c52980f100ee0194a26813f043e0a8c71f40f180e21d04c278a53130e335462e82451c4e615c3ef86711c2a070418582e51b0e17843488e3d0d4e16940788923123e24a449d886d111a5dd4aa783531c7e0a24b9847418a6e238c2d7981a858f0b1c173472b8e56332c66a472b87c223b2386c0670d8f011c047468d8bfe00cc15d8282806300c4341c2bf0de10246032989c811f023c03880908bdf0194ac645e5891a22022cbc48528a1164664b83e11a3515f62be80df01a61644b58457d8b2e179409b9890839b07347ac813731221bb44f244778e2a237ca0c816e839b165cc47813788ee))))) (q (q (q (ReplayFast.packedGroup 6 0x24d2263c8eb0add12c60388c8300e20e2c1bf8c4e8287050c1a944ab8f8234e442e44238012575a209c02b09d61b020bac24f02ea08bc417883111aa2274c5c852086b3141c26441cb92061ce20cdc9df11ee050c344830f021e108c3f4807108aa112413095e70336222423197311d561b1425e8229097e072c1ba80610a3e25d20cdd5e70d1201c44ef834b0dea25540a0978502d5050e21189df06b201c43f4830f11ee066cc27814303fa03c21acc093036e108c4ef84550892098429788071b0212f42e6862d00865ac4209968684c309849a1435391260d4c1ac4487890e0abc15e9356865f0cbc15782bd2409121e97e82b725790cbe8f982b723d100c6018832e88f300c440a44138062104a1fdc031090d076e01881da82a700c40a943b580620ed20acc03102b10efe01883be847700c411d40af806202ba1fcc0310ec10fde01884b087eb00c446041dd806207720ffc03103fd0bfe01882fe86a300c41a8405f8062017a1f9c03114510b6e01882da87cb00c433343db80621eca1e3c031100100260188008877700c4255434f806211e218ec03107c90bd6018831c85c700c4171428f8062584a11fc031047d04ce018813283d300c40f441ad806206b208cc031023102fe01880be817b00c405e4247808a437211ac26b2bb502b601880ad05b904060808b95099e35aa116c38f2f810546123824918ba01c45e4412984be162ca8a95cf051e0852073c4cf09822f5a042c047092500fe3c08150800f00c400282112512085c116927d248608d49438607000e00fc313808501ce542c942912b2a32082409485370c9e170c3bf82bb01221d1c9354085846a4a1c116927d10b6001a01fc235250e08b493e800710b64a04116927d046a4a1c303800701ce4a141089289073a44ac9218033124217ec141884f122a50f43bf823c800f08d4943822d24fa4774003839d2255001e9218211251254bc429881904224a24a6b9261248651e400385fb00723f949408105007e4124427891510a22474408884b119208b493e8235250e181c17a808508a2091493f86252a221aa4280850709e24a1404892830da61dfc17784dd0fbe0d3cb2542f580ee08b493e8235250e12a44904235846a116c8954235845a49f410b8234847b141c04842358b8e08d2116c22d08ae44ac11e82112a16144211ed24324a6115c895821708aa4a1c12b844924fe23cc31285ef0a6622f43a2926a842f08f4895821708ae49f211ec21724fa01941164217847a4a1c10b82818c0e622210bc23d250e019410b912a847b116c8958071114e08d6227927e8423084411a873105ca0b84372423584224a1c92185f505ca477401c82e124c208d493e8047092649fc11e8283109650b44cc96c1250108f611a927d2486084494382bd056649acb149252846b0844116c455250d0846108927d0c0662243354211873a141c0d1926b2256490c048868d109650b4108821788a249fa108c0310c4a548c00283c72502166425082e12d2649820fec6f52ffd070e1fe8071038607f41c5839283fb0ff451183fd2f5201c40e187e7049e0e4c18597a5301e2274418889910da227c49280d70d22190404181a10d4e088433882c705e9070e62383e1181506a62b4875903860924450883d112e3b3c0fe957d0a8e047c30e40bb83e220b440d88550176051c03e861283330eec20f40ef87e6136a04cc0f10f6100c611e80310132141c284834b01de0264284850700621f143de822d046a0fd4108879f033103be01880ef2cb20262018c4fb00620fd40d488951e4906a6077845b220100c63fe869501de00c440185eb1e3200cc0d490fb07b60a0c42789150d2a03bc11e947b21d506a6077809905c244240d490212e4a3d720d4c0ef013244240828f5c80630fd444a82170ffa0acc1fc803108b63b540d48edd0c26214c40c83f705023c7a1fbc0390132182c170842d1de21234b3581f11e250a0601c83f707f619c4352810d10c25a6c78340318ffa1a5404c9109042e186413985010b2e00c48788f13217a3b8420b865310960a0442486ad21a500c62cb84c72d1e026488480311e3e5adc78340318b2e026488484c7050200c486f8f9721921ab477096751e9d165e04c87c5046a02ac2cb84850b9e27d2018c77f098e0a04b5b90b700623e0a3fec8031dca03bc22d8fd28f9f01544c1469581de17d4b3d45eb81de085c15982b11e310fe62f583f907ea19ba2f5c09908520264023804b045a15ecb5844fb8a0e0262077c0ef0ff90a062788098847b140404c41a98a120262077c0990c0e1f143e7823d0f7a44247fc80e710b6202c34a885d035203bc7eb8fcd1f822f942a18fc709f63f742f5877f0c9d03be0d48099047a1f3c42d885d0586202c7fc80992212085c1fb83f50b86037c1588ef901de0a020d4c09901ae3fe2077c0990f8a1ef407781a8901702643de822d2c8d1fee354867a813302643fd845514311fee3fd87fd8ffa5ae2401c3f51129180630080410506214c45694ee8ffb0fec1fa806506211fee05c84c710f51fbe06f976e86d340041b445538c4e154a3f4c0651126115403292cf1fd6224a3edc7e7128d1f4eb8b89f081f703ec25b45e9903217a21f8c3f10e0a3d823e8c071185d1f368cd848123311e763c0919a8f1b14043b7478ba78a500c3c094008edf) (ReplayFast.packedGroup 6 0x4f249e2811f0c261bc435685ff10962144b2f88c9123a516426e95b90eb25d2c39494df11ad002e0058091280648dc08f84b28017502c21785ff0016047c0299059105248cc4288ee0801717fc356940b23c24a8415f867b09121ca4392823d00160b848f09263013604141aa400b8de21ddc8f0856d10962324a198f8d0bfe07b40f383df052249a40a4800b02420b8493182d329ee196417485110db20baca874149a3c217fc35684df09ba150428b83eb03c24a643e7950e80a71ab420c811f28be436470f81490ede07ac7aa81a703263b8442588c92ca2516426e85412e960fac46e922b00a613ea0bcc0550c1610b444086a70a1213c428381f127f24bcc9fa836f253a17c49de922d20b2002c082817883e3015444086a709e207c4917845b222d09c60f9805883e3142405d805903e207d400340bb8a12085202ac6a70a1213c403c850700aa02ec9ff93fb04e202148e34271a5ee0afc97b85ff246200e494f81f10c263bbc429800b0bd102ee05d843f0d4e078403c815fa2d21a5205dc6a70a12015427880790a0e02140af80bb2472447415f85968177141c03c80550a12145c04286a702be02ec89c91d5023e1ab435c84f8817702ec22d9406817702ec22d92a481771ab408f80bb1a51057ea05859d249a4c04b2b92de814307c402c405589e201e4283923525f650149fb86ad0a121a9c9519401023e015428b84dd11a62154770815f239a277c9d24055823e106497d803904e2078421f935322ca473402a86131096232444887f928b24ddc04e8541209e4fc2029c05301421072256c95f12662154a6c893522690d9633887a3041e4fd49fc91c3277a0afc770878110a224742a587231439083e107809127da4f0c154c03d2d69083e3bf820f23765ebc899420f8efe00cc1078f7127d5083e770884f122a0afc019877f0506214448e86db0a96172410792830c7a170a107c63d22090646b28819106c901e610796b1041e1adc35382a90a4a149c296808513f2503ca618267118a01c426992bb00f20ec2154c20f281e1adc35385010a12078421f88c513f20aa402c447f899631ba107c6b70a5612b410780f911f610feb3385cd1b01083e29c87130a56078433886a7095a061c35b85090a0e0c44036818f05aa083c23f843f306a2e3c26786c28d831ee442e46b78a02141c33887a30d821a9c35b878b0d4a116c36196b1021e1e748e746c38a56061c29c85371cea390c63887091d0d1b0628386a70d82140433887a30d6e1dfc3c293cc8d6f140428386b7099e132c5f08e8500e214ac0c3853718ea39e472387091d151b0628086710a0e1a9435b85070efe1e1422d808523411ade3d18e888d5351442e68d810a5e043c38946a78c0e189432b864b001e14b46ce46958a0e1cbc280868d89e21424346845b28024feca03857925491a368e3913923aa15e48e6466b93c20eca20ad609082915de42d86072f22172c2bb852d0245199e42684cf0d6d197696f85792781193e00387810ed9191630397b32b0e191231fc63f098232547308ec50e123aca31fcc7f1ca23a943848e948bfb14240d1834a8b975e4425a436591f2137211ec64f24da17f4327926d047a193c936863f0c0e0d948ed8ff9221249e4324863f06ca476c327926d0c22189c2e5827324a118fe327863f24d90d9632e927706ca44a4327926d010a113c937465d86ca44a4327839d24d90d961b292792482193c9368105017254bc42988190002140413d43658c9e49b422d92772482181c22884d724de494431282b1117a02442ff87af06c9193e7f592408c7f49dc22d844f2252021493745cb891e121493a85cb24e11666180980086cb0b8492f403b85161acc3d68364806b00ec01a8041221914ce331894c8713166422b89a6861b0c2c093427d8c4e180c13e42a38dd622aa03cc87906f203c4006983480b30a8c64f8ce900f2338c02c8b751e7619ac609405999d20c34151807919c61c0c3918c9f1326208c4a188a30d4e0c3436780590d2a2dd2186c2a30cd6199a03cc63f0a660a8c674863d061a3354609838f00f2331c38f818d0e46327c32680830b4a0a24b988879001a1c2c8ce430d8d1a14ac327407980f2304c038865d16e901e61518705071233a431e807910462dd44a188a300b2335418682a3071233a4382863d104624dc441886d2812327a353c30f19a91a560388c12861b0c3465742a3854616bc31f42a3854633aa346c30f16e919ae6748071099e2dd2333cc130722327a32ec5330c9f1334673405f85aa017a270c7e309c10f361e68d1a8c5b42b47d4461da65a4eaa176c77f05d9112615b92be84c320341a982bd089209822e9c5d317d5000e2ff86ad1186150c49589331192215400184de8c33006440745ef853e0d720d7c655035d17ae3a987170e2a24122e3c61723650b3e32a82ce8b8717ec309877f2cfd16669eb8451235d15e601e857886b70d6c32e4597a3ea479491e940b0af248c21adc35b17f6159c60045798c26214c415884b11921bc4a2c856928bd15be9668feb2729151ea3288ba8a3f0cec376872a8657008419582dc81df181411f864880a3014407743f180a20fc2288c051291d13ee028884089d7014448444db8e2e272a23cd3a50d4a4e8a0a1c8810285029e05280a708f1083e2bc81d104be083a264c1f10d86)) (q (ReplayFast.packedGroup 6 0x31ac3da87b9037e12ec21781e1018e413c02883dd1d42315a063c1d12dae139c147800909ea031c5f4405198e61c0c1f68c7105b631d43ec8c6d031e1d6461a80510d22236c275852111320864148405d98e2133c5ae853718e6130463480f905b631d4ac483e1113a06a446c893b18da15ccaad87b70f7214ac25d805d18d610bc0f08c4b0e060724290837d2f950b6e16d8c5d18e20bb4c27857d00b21f6c44e893b18e6132c0e48c6f0a5631aa176cc710a6e11fa175c00b00290b6e638830f099e2d72169c77f27550b26a0785b92d610b0e5db84cb17710b062668e588537094c1268c628523101cab280a084f7390c2678bc883a70e4c0458d2703a6522c14d42758cd219b40d642718fe21d7a11bc6c503c210e41834035806a3cc48a3802f23dd08462dc812e841f1c541e040e781ce39ac2618bdc83e31dd4043878e83db5c5cc0684ba83d701c4080408793be077cae3808717ce077e04381df0a56201c29b94e100e2140416180472ab61edc0f3938d089e4e220f3c9bf12a9077e043812e838b12d407d812d1365021e04384270015021e2788047085a077c236846f000a02142d380870f8e1ee40e285392ade024a0e2c39d008e023c03381c502021d044bd837083bf011c0ecc063011d072e0978be6838f121428d40279762310c6dd80271bad07164ef88f6834f48640c884552439064e28480068323019431d4189881e08ac0c49833040e12ea0c4d4e117cd05e615d892d06fa249c0bc8feb232905e60c4819105ca14040bc41918312057e280850902bd062628391a10312444c2fe84850922123c31791990412467c8cd877f1ba6128c9b991968313189c0028189233e520c39187fb080506262ff952f10a2213c48e891505da466c240810d233105e68cf919b06fa141c8d087a30efe20ec6e5415f842a545c02c4149838e01ec9b5412b82de118a094c2550842336a090c6ed09b503ce2e4872681db0c7c0c480ed06ae5fd2053c5bf19ad029630395188147003413d40a18fc61f747624057b18a632a005c00b00ae5ac204dd10d222e447c2bc910a80f3466c9e282c12715002e187800a80eb01c4006400b80ae015427885010016503cbdf85b90f8e1ee43e0809b0d32117c284850700ea14b420f889506fa1f0445c81c500f1026eb6e8657024a00442ae83e480f3075c02c807104a2606c4ca8409099622744508e8518de39cc41888972b1655fc03b8e7b024a157203ac7c700e20154005853f2eda5e4cbfa970b08f9015e280800b0a5614e429b818700ae01d4aad95df0f7216e4c0c86c30c7e13046348e6d1c7a1ad473240758a72061c29b852b0d86133c38e40578a02142410a805580ae01d4ac6805480af01d403c804b0a0e14242808057069651442e784d501362ea203cc04b00ea0384053805480eb043c02a405782120294318405580161424280945109e2173c02a805714365b5c3e0840080af142428080550e5a51442e79497001617542e88ff901a612dca0785091dd61cb4283800b0a7214dc094825f0b76061c03a82370f6e015c387834a80af0ecc16d83770cce0f0a02ad1090a02141c3d194510baa173c27885010a12141c7fc804b001601540559497061a11ec093963701f20c3c03c84bb046207643dc80752ab66034c24805701e6253a02ac05528a217b427891090a0214242838ff900160284051812125ea114c9754121a8a217b427885010a12141c7fc83648147470c107914c81430b7c05081210146453c8a89155229644fc8a4861704e9028e01e812b239e47048e9917b0146150c3cd8466825700f4356812b239646f42e3890082571ab44b0812b126504860489121226a44c489b8445225d028616f87870592151401980a10d5a595c25640a18122001c32786ad014212b420d40a18142114c9328535253502869498003248d01e6a2885cf001602ac23d89a313e901568848ff910be002e283807909e21424353800b0096140488494510bda175402a80a1029205e40ef8121024e01e4353800b221202840a4830b13f25c5c8b441498d52002a090c121280a02449e781f302910486090815f0326064492681f325f5064e89c81f32399064635687a30066064c0e586f11096193c464811f0322597a0c9d169057e01cca0088e70bf105e60a4815f02434b7c9e5919f057e04820afc15f254a493489c864f00661a0a0afc15f25f61bfc8a9415f823e00f4777965728020afc8e64149a3aa4c04a038091057e047c7774121a78e197400340a1801614ac03c843f22121a9c0f0815e8137097c23485bb292e1b0202ac00b2212140435384f100f2141c97b80550a56078421f91690d19015603c84f10016442497b86a727f61aa48e382bf13f1002e280800a80a75c5c8b2400b82f20154305842d00221424440940b0d4e13c403c85070016014c04d80a10bfe230c3c1965712661bc442a856d22160afc8f140a1812219fc08f814b10522144b1e80a108220a1c2a083eb27e5028688f82bf2475026e28385090d4e0154440817900f213c40058053042a182c216800f0422026c050921e81371a9c2bc8927306a1d74a10954503c22464295852f0a5a03cc1d986cb1409014e10a805312e20162029c27123ae07d402c400b842a182c216801106de002c8f892db249207bc02c400ba81610bc005821111ca) (q (ReplayFast.packedGroup 6 0x1664108411f823e150c2a484c683ff07fc26684cf191907fe5b384cb16c907de03881eb8a7204020cdc5fb3089029e045860b05ca0c3c08197f5014e193426b89c12f2204c431198850b720fbc497806102ff155c1cb85a31c960ccc1f08c58814f002c18782e502fe5fd4092860b05c20c2c03886810d121234241892f2f7e066c41b83c303d61e1c0388963014e130466841eb86420f5c4f285070e2d066ebdf83c704d2155c1cb8e4b06660f840cd417f824a182c170817f2576079c344848d125e258c3c341e7a576077e4fc85e113d90756410833082ff0f5c4d0817e83a71894a9141cd92a6141438741bb92a20af415d911a82d305a415c41b58fa208046a441a78a0e00520cfd58911c255fa0bec563061e132c6538d490b2605f46b9416786ea03043bf8142825704ac4f2415b834e034c06f816702b6067c29f41a78d2e082c06980df129a5ac20b3c4f5019600140ad852d02ce07fc79e83ae833f0814105874f0b765ac20cdd183271a114c9c44031846200c20c6c38b0b4902863f380a08303003c30c4151848a05420b6c24f045905663bd81b482af167c23841538b3e1a120a1c4870df905063f583fe827f054cb7d40f780e20562077c9e512aa0c841b940c18c3a092415e8448816f08f405b82bd056e48fa05bd24b055e4962045c08b037606cc0db80a329461fd406080710f91028e045807101460b84188852f00d9028e060808b037606cc03883112c120d2c0388ba881170304be18093116227ac170830f0116077c4cc88810bca182c02385090d121a047bb90dd069602dc0e18463014632d2045c09302260c3c4f582570182022c07780452bce1414c0b81e712aa1edc38f883281df0d2c4ff89e51d69022e049830b13d6095c060808b02da019c15687d30fe204ba045c9eb04ae030420f809306160c3cb858671011603bc1a580452bce091c10785a7302e26b42608d3281df095cb8580f701de540207bc2570e2e272c04988b1042a346c6108d111a4a325c1c9824f0d22069c10b97f708aa2292045c9eb04ae030438b841f012622c418782e12e165f0c3388563062e14141a580ef01ee118c13b808b0b6e134c10840f78e2e0f34c0b85310fe20ed2045c27702de16dc118822907ae022a077c00f00d2019c1078463302d030607785370a0e277c09f850b031a1a3c049816d061622c418780ef01ee0864281852b042a556c3ea81432bfe0d0418980c10282258c0ab83190c7a4b7456e93b082af22c410a80a30cb64e32060c8b1042a08644aa80a30cb630240608c988287176435f83290dd236044e79816827f14e407740f78f321e5409f81f7012503be07b874301de1fdc347850713be06343048671000a050c187868101261b440d989bd05c20b9428197830a5e055c50582851b02605c130808a82af0d043f0810103a20dd207bc68f13be0634002814301ee1efc3e086bb05c2100c319815700e2202418885c10301055e0c6868f01ee1efc3e0800502861aec20186332bce0b94077850713be18243388093061e08340ab81d302db066c1a94157800a1a3c37a8741138a04ba07bc50713be0634304800502861a0417082e502ae5c2c049987701ee0c3c18580bf02da067c28583410d7e1f841de85030759067e3478507033d05b607b86d702da13cc118869b0a0608920cfc09308c61fa4c0b854f092e158c1e6415785c2277c0c680711012055a0a1c68f13be06340a140ef93be06343ca879101de1a240a1418d833e14eca8580670c12067c0dd818d036601c4b7085070a06179c29c81cd2bfe5fbc0f580e303a20b142b7865b057a176c4b881ef249107461ad84cf076d063613c85d9031a0aaa0e6c19f0a5e078429c85990591067e2818067011e004417086510b32091cb7082790a0e024c4f5830f09a60c2c2dc9591054a175c27689d9075a10d40cf8061025d067e2eb84ed042a605c1f3816b82d6258a0c6c5df0d7e20d20a1c14313f1038e0028be708d6038c21386870929038e23581d501c6186c21480dd092d00262d796bf052e5afc03884cb18e200240cf8563031a37fc1c098bb2d7e132c2b1819f001206346ff807118e216bc41896d513f106362658765304e16bca0780f9039a39d4271871f119a06342ae90870a5254c4005822708e610ec20986f70a2a0114024857a839b01c42658c710b5e1c245018e87029e1f92004c00909965ee2004d6bf304e16bca0780f9033e158c0e882db08ea00242dc87c109ce034c0e640098b5e503c2b1819f2d7e03e416d825b03a2002423a982905210b6e42e87c12b090a462a880d313b9073612d83bb1189067e14896bf061e5afc03884cb1cfa159c02c81cd0b5e16c42d985633036102444e883100e2073402889f90106067c09e951e852f0c3cc0d42918b5e132ca79424991164bfa10cc2190522133c6b842199ae209246b684cf09822e646ab8d5f04d256ac07c821912625de406a858f0f7212ec03488ee85230c3c5cc4249899635c210ccd751a9632a46b882190982357c6ab947d1ad25624450889707c209242b482972afe3e44338845f01720a3e2c3849a843332a46a58d751ada0eac0be41cf81062d9a063c1e9011d01460288c6f099631c202ec1cf06422562028c2db18ea31c44e684cf09822d74634826901f214dc1878c5d00ba01642c5852b2ab6) (ReplayFast.packedGroup 6 0x38c5f394390202074c02941b197ce001400a81b50186040205dc0bb091a162cb5840bba21202ea0d3d7df16e5066e2ff819a831f582403540c7855e45aa03ac047018d002603a89f900e201d4187825106160144041981b00120e2c7408d8d04ba19043f3869104420f642028671058d01d647d80750a5609a4bfa812507ee002c0e54075861e09a432689c10fe238bc2dd800b077e01d2004c0092a2501d603a81a300ea0644092818904d2178421187b083130644081940f09425efc01a81890f56134c4fc85a90d4211948c44189b03601c4028838b13f1061630a84cb1bfd01d603a8185039660a4c0d940f01f2217434c8629044601c40289605071e21f429f80770b321984b988dff099637f20c2c075030a14ac25c418583961b141348071030a16f429883fb100e04920c2c1cb26e621f43f489ec801b01c400685e080eb01d4c0f415582aa14520acc7a30a0a0d220aac52d1db104ce8e8911b237e187c8a841218f72197cc06862b052901e606a83b719a201e208fc23b0691046631e86410431041e2fd946c81fb121402a40f786ce102c2068a1081d70f2c1a140e58d1203c204dc3190996211a048c00b091a120c248809b0a12502c07280910bfe0a0c42985ff01d6545c1cd40eba37a00dc89840918016123424191cf0122470431b84f123910396005850901361234241914b2242453c31b84f12299026e284800b0922123488c84f1013501be0dd86dc80571d441cf94e1005601ba070c69f063901eec2d846080b7073c06a402b8d1e23d4002805b07463d0cc5f8343073e04b4070804905ca0b7c07284af019a00ac45880eb0e2a06044a981010d1e12bc1cf807b01c615bc3ab82bb077103ae1d1868f06860514184839f317e3d0c03d94fd066e10d44a9810103a215bc15a875681cb016c1d1839f1e865ac2070c05b07460e7c7a1807b01c20b84ac196b081c30e8c3f994a304560e7c7a182e73066081c07e405b8ea20c3c02d407b8ea214044a68509061e01be34787c880b7538426a4029803200440474021863603c200dc18506ad005e28691110036123424080172222181c02d87928037181c216805b002f13dc8c540138026008430184ae8027004c014801a8027174400b860701d601bc19a945b218e004a037c60302aa01ec2a940298c060c2c2e880172fb6055407080290c0603ac3dd81b904d900a633e860305f20b9c00b86270d56181c075806f023204cc009c029002501be17180bd2f2a1e8a00dc5d1002e180cbed815501c21e8c2e7862701d6563ca7e8019003601bc16e833506ee0b9c072836903ba05643b2820300e219aa072c60302aa174400b958f0b9e006416e82e72fb60384088831081c3189c07583090d96563ca7e81dd003601bc20595e2804300841a180e106120e54a7e40e180420d0c33e834901d6180c3d180e106220be417380f700920fd42c4811e81c3189c185969f01c1008600b8f6b0ba203ac00981d5066a0084c2440e180e20732010c60312f9004e30180130042006cac788430616038417340178c06173c3138767002e193203dc64d06160482026c0e5020d00560d3801500f614cc026413791d20ec208fc40b04d903fe03483b4802b047c2aa807b002a1a248848483091a2f9c080943903a603fc04280530176038e07181d081ff2f9c1048101096e10dc07f941303a212948b2411fad6201ee09b82eb002a12342da868909061554170807a812b014c47297bf094d01ee0d18005061e01c40068125012a040c28484f10ab6047c06a817b00f6129c4b1832d06d501ee9b492db00f6486a0bdc4cb30fd047e092855b012a01c408f983509a61e1a08fc4a7041245940bd83b709961904041951b223647148df811f226d04de187818900e200342da85e113da198c1878071001a16d400a855500c223ec34083b3076208e40028137104a0c8c214835e8313198c1878071001a16d400a855505c20bac03088fb2b56556c34084830c9a0ecc1d8823304721ed400283c507ae157c09b86b1104a60d419d8323079210cc1af8083043904de187807107620ecc48c8014826314043d1412181321fac3d181b10b2614b4090960901cd04860c784d8813304dc3f58121040e60c411f8767011606243448131013104860028317024104de0029893040204dc04582588403624c376804d074e04da0c7c1e1031d07b616a85c080d70a9403581ec83a7081c2e541b59d8e074c168408d808e023206cc0d90896460206cc44d08b24e12065c0d901960d7206ac1b51ad603542668b96836b355429c8537185e08642958d630e1257846a440d5840a0ff406a85370401035606a8ca71ad606d4ab48d72836b34944138d5481ab35541058d7304b603542ca81b507ba53e469f420b80e215f20dac1b5043214dc10541b587fa06d4295820b9ad60014a89856513f209046b34205861e3522100c2190a5606d2007c00f00320a7c1e041cb8112468c04985390112281c0e5981723460224045837d04025384b58897f09a908068d180892b1a605c458950b04c207aa0e5c9df234502268d1897b0402072c8d1897b0a6e0c3c044420180e2468cbe185b90d321a6c0878223040102268d1808b2346043c04498171442084a100c30f00e202248d1808b302e2884c274089b02e08040388088840301c429f91a32e62)))) (q (q (ReplayFast.packedGroup 6 0x1942e780ad05f60b741348019294e193403a92bb2e620de43e3885d088e1c62032c01106160b9cb4d8061061e5fd4092813f000a0bcc323866900ea019426986ab11f61c64493829301e1019632380112fea049409f807125760de406a87b700ca01e40b58119006501e637c855880cb03549c7896301e256ac03295cc80eb004403882a712aa4aec06a938f12c603c4ad5849b00cb05f4c15406180220c2c18797f5024a04fc03885d90ba20d840328075062a0a9c03089550c8e4aec06a807905ce4e3cb4d849b01e101e600892bb00f203944b1407980221dd2030c5d900220c2c03a8315054e019409283610ba2177c18797f5027e0014371834301660c4c3648a0d010e60c403092bb00f2132c05b408780220c2c18797f500e20b9c056969b04d2126c2ee896b001615ba03ac065002204941b085d10bbe1764185830f2fea04fc0388103000a005417380ad2d360b7413486390936025c00c94a70e0e1e942ee80f124364b6c0a693c680cb004409283610bbe1764185830f2fea01c4032801505ce0b7400c94a70e0e1764008830b0bbe04941b08065002a0b9cbfa80ad04d25a6c2e8813f000a1e9437180750a1e0d2436483e305261f2a03ac0150ba21764bf9875a80cb5f8435f980680c7004443e404580e2026a01fd717011100be2838130801300bc3268009005e18d418780c901a6034410784d70c0a004c144807100a201640eb81510a6e27e4c0d808307161992004c02f002201c4bfa868f02de0a2431384d70d5623ec08a825b04ce004c4fc981b00a200240c6898a805f00bc044801b8e2a0604bc0801109a605bc00d97f4805f004443e802980e20c3cc27401180e20194043897b2aa200a4017803f011201a4269808f008a01d4008806304263a4cb9880a513ce12f406a80a305fe577c04e8d5880eb1fc44684063805e019404480712aa225ec03b8213014a035410c811900a234b42c28d42807f25ec038808700ca01d420f82112aa2579c031803f09960d2c4ba40b78ce6351a01fc97b005e01c4043806500ea107c10895510146579c031830b025e1f4c08780d502860cbc1a980c1016e00fc22a80fa80eb018c03895510135018e097802f00e255444bd810f010e01940518063083e1c5c0df8211017e117c03480a50fd6023c4fc849f08d6036c0be8d471ade35940cf8ca480c700bc03281cb005e25ec04395e7014a00444fc402f80e225ec089808700ca021403a8231005e08443e3841f2ed900be0058071022601d403184810f8616ec3db8085005e16e42959551046241544bd837912aa577c053808700ca18fc04e816701a9027623c811905a64ea2031c00b12f602140538047011e043c031849b0b0e04ba043c10f010e027403895510356084a043c30b0a0e25ec04e80bd13da1f4c04340bd80ca072c052c4d30fd1027628380712aa2028c483408781aa25ec03895510146141c04386a508aa4e62043c97b00ca141c9cb87e915ba4b3a017c1130f72591a011c509000e008c8f68055090a4b5c24792db09224b7c04391450a0e4b842fb802f0066181c27892d9017a192c0528611079e4aba011c023006600be043845b2289008e00585090172021c8a2802f091a008a017c68f25c2142400380b9010e451496f802f0902287c96d821512e21e8c3bf8b8300e2307c0d18197258d00be34792e125be17dc28480070c0e021c8a2802f25ae13c420b809d0ca64b6405e864b014a048c30892af256609cc89240bd8d1e4b8439187510b024b1a011c97125b60b848f692c105ce001c00a92c7032e008c40b8829028d02c60ad84e48003277c000403381f6000600080332796030cc0f4033a33a607c05e9835016203f496e85fb017a60d48ce981f01aa02c49dd92dd00660a0c425942d05be1304b49936a81634b742fd86710066487408280b12f9e3f949dd40bdb03e19c43c380f7017a127406a921d099e02c207bd81f0ce24b748ce8033124e042c00380ff243a04140a493c505ce000417c831101ee0db451741498bf630c440c877c81ff4b74c0f85fb233a00cc16f936b28da212ca19942d01fe5a4c07e93ba82171424c0f40ff81fa4eec4a284a305d25c5c9da40b181724b749e585fb001602c4b9384812c2d03ee04380fa8003000490e80d70002487402a80fa817b021c3c38055090a1272000d2dd01f602f49e580b9020603fc003952f10a620643c6800081ff142407dd3b11fd64b7205ec015010e249c96e919d0016120c9dd809d020a0b840a440b1a43a4b749e585090c024ec2033c5470849004605880bd00ce023c008950b021660f418584d30976529c10885d701161cca058c0b1017b024c29c87c8816302c4038830f021e022c24f85ab2e6225543f440b181620c3c0878071043203543ef80770116127c2d59731184628843f7817d1a1204646989739185902c60f58092806300c405880bc817f02fc29280fe818701bc38d8359001502ee16184cd099e3832037c06f0852002a037c60b085a06c42e980fb0a6e14e424681870176442400a80930c9a06ec03780c3124e07d40d3838d25764dcc1e141bb81aa06e626084cf172106c607d818701d21b9a07dcbe701d203ec03184a481f7182c07480bb2d621234071842917ce001400a81b103720b4407d86e109d207143e441b98c1603a405d96b1091a) (q (ReplayFast.packedGroup 6 0x2c004806b07020612048c145311227ba035c00b001200a4a078011061627e403585a913722442047c01101a62312043d4fd0bd501ee26b868f002501e608185a30b720e2c725402980f2035c18580290a6e193401fc055007d01e6185830f0052134c29b8269002217840928369078601c418c84c10ac221aa014c01100e201e4187802901ae5fd4000812a805314dc0144079804a01e400880d700aa21f203cc025002223ec07a85e10a5611041e14067a5761a3c0339193018e4552033d85d00f5018e0088092808301043bf8066806f62243d84007a28a018c00381a32305001e0bc800715ba4652003c063000e467c00a918302f21a3c048400780c61a3c8d0800700f2057a003c079222617ec01c8509000e24d44298fe5006e1f3203cd109233e018c34791a100aa17ec2478485233646643bf80792879018e0198087303e0b848cf86a505be444c0058063306a06948cb862d233212048cd952f109e2454177829880c70b848cf9113007200cc35285f500c63f948cc84812336141c2f191a0810f607c8b78033010e467c00a80c3124e040c88498112225021e8b780330d4a021c28581af000d021e019916f0d4a46842fa86550cee01e648d8855126a064a03ac01505ce00c617c81c106220e54205840d0606603401840638bea3b84b799112806f00dc8894061891e0152010d7172b32252200cc001002a4aec17080d5002a0404a7083110b8206e2000c011024a0c2c031801505ce0004269802100c217342e786ab054e529c47d836700320b741ea87c1097600b4a07406189a6135c044402180220c2c00084d300c20c3cbfa8125027e0014010800b104e12a44f78075094e1e1a03ac26912320f1a010c00100c60054173801106160c3cbfa8125027e01c42e685cf0c0e183435582a7294e5a7c38788fb06ce006416e973d0a1e5d4c28e89b500ea17e404a400180c60054173806100220c2c18797f5024a04fc03c80870002023c04b86b1306a008404e842700b207d42809164813b0044c1a8015000a255c3d2836b094d008617380112fea049409f80050c1e0bcc6f38020812f021c3a88000811f021c000801505ce0044185830f2fea049409f8005011e1a3c39f874d04ea0bcc3038075093e12640be845f2d3602d46a38ca50436076c6b7846b033e3592047c0d500020054008809d01aa005418780112fea049409f8005011e379c179860f084e01d2047c4cb3055000600a82e700220c2c18797f5024a04fc03883b102a65a6c326808f01aa0004c1580f102fa126a000c1190001023e008812500e25fd41d88153002a04fcc1a80f10932126c04785930595023e00886b1002a45a40818133011e043447f408f802a00448b4886f0ca61a8c40d891b28ea14340b44087802a0b9c008830b061e5fd4092813f00e2023c04398350a6e0ec40a9969b051e03c2047c26900e21d441d8978b02a602b2043c01111f603d400680152fea049409f8071088614dc1d88153010e577c4b18001233e114c9db408781aa1a9401989632b5603c203cc063002a0b9c030801106160c3cbfa8071000a17342eb8079010e09a40568537026d021e0438075010e035400a82e700220c2c18797f5024a04fc04b808f013b0004352845b233d021e00a82e700220c2c18797f5024a04fc3589835010e023c04bd69b0525023e2eb85cd002a01c4002813705b21d2410d84a70e9e1d2438885cd01f20ef425d843d097e131408f4087b06a01640fa81ef22ca140428285ac80f3068c031c061061e0044bfa8125027e001403185cd0bae01e434786270c4a18841a586d71042021c17094fb07ae1ed416685b90022040c0bf408780c201e434780630b9a175c00280112fea189c36b88210c4a5eec1a582e705b2131203cc0630bae1734008830f2fea049409f800500f2021c36b92bb011e00442f080d500ca01d49c795ab098232846b083e11a89023e00892bb01aa17342eb80052fea1b5c1878125027e019403a938f104e132c4ae408780f20b9c03185d70b9a004418597f5024a040c269862b011e09a42d180112fea049418580630b9a175c03c82e7011e09a431584d30b7204fc493830f010e129a047c0ad13360f1a043c011061e0bc40e58087008a0f0a043d5ab001501e603c84d3014e072a03cc0630bae1734030830f00225fd4092813f000a1b5c95d80750d12019443e80e9014e0dac03c82690a560fda03cc4a703e1019606a801100e2130426589ad0bc20a8a031c0610022001403c8063080660c40f3406380ca0044002807901da0184187812505ce021c031809705e619b404740978de620ea047c00505e6379c334834f1041018e038860f00c60bcc18d896a810f0b9c0328011000a01e4076806106160c3c092868f104203ac6f382f3011e021c303834b063a14142a7849b0311023e00882e705b20d2c00297f52f761312043c0110bc2038203cc06500c20044185830f2fea049409f8103000a134c35582a7294e23ec0ce801900f20b9c18284152b8609dc3aa874b0b46129c4934079880660c409082c880cb0184008830b000a0194201952300ea4aec26982a7014e002203ac01103bd019603080110616049400280651bce0bcc03a82a70df63c7203ac30f00225fd403880ef0c9a018c306883a80cb0b9c008830b061e5fd4092813f2d36) (ReplayFast.packedGroup 6 0x2be02780150695013e03480ef002a1bd4285850705c2022c29f82e5009e02bc07640db80d200542ef85d10dd2031406d853e809f0574027406981d203b4b0481e100d1014e07c805281b71bd43f9802b01f9014e12a8053024102be1318d35037a55cc0754091802a03bc3fb82e101d200dc343869d2c1208dc4ed406985c21702002c005026e0422013c02b0c9900160028108803704a426784cb0035001629b8539000a282c4f2852b012100160138109015e14e44f2825f0a7202bc0618127002a00140e5887d00d240742c588ee800b180c43280052f161a2c245873a806f0b842e080e8804f009c07781050116030c3438037303d024606180152a46072c6c0887c804f14e429b807f0a56009a03fc0db099e36ea013c07f004e040c26797a880ff310c26780d2804f2ec40b689e3113a24ec08f809100fe009a08fc4cf0392035a057c127002a148c3f885310a7a097c4ec89892bf204fc08f8271015e629a059c0b3007e130c75140b3899e1304059413f8e7a0fca09bc26b002a1fd4a514133854203a2098c68901dd01962668064825f50840c7402380464b52095c503239504a6160809480eb0c04074405384a6014a000c00100e900c600080308163000405840c38002030a037c00100dd049e0008ba880b7000402d40e38002038a02bc00100ad0496000827a800b00140da408d8002023204cc0010131048e00081fe8177000405d4121800204a208fc0050331039e00080e6822b000451d411380020592088c0010495043e000876a82170014473410980021352083c0010855041600089ae8203000408041038002260207fc0010ae903f6002877081f70004acd40f98002108207bc005080503d6000812681e300047f740ef80025ac2076c00117cd03ae00282f681d3000418840e5800209b2070c00116cd036e0008ba481af00045d540d380022d5a068c001172503260008b84818f00045c440c180022e3205fc001178902f60008ba2816f00045ce40b580022e42059c00117d902b60008b5e814f00045b540a580022ffa051c00117e102760008bf2812f00045fe409580022f42049c00117bd02460008bae811f00045db408980022f6203dc001174101e60008ba680e700045cd407180022ef2035c001180d01960008b7e80b300045a9405380022df2022c001180500fe0008c04806b00045cf402980022d6a00fc0011799006e0008bce802f00045e9401380023002008c00117a900360008bf880132d8c000c00101a6000412d8011024a5f52000c001001a1932000c001000a01c4004830f001a0ec41d9801b0022035c06880c905be21cc009983502ae03c2009c30b0002035c01f400d803e00240098399000200540888109001a053c3f5876906a21bbc0ac400d803600240098399000200a400b82df0616035c187800d002203c402c843503f2166c02940138002035c187801b00120054008830b003e00a4b8b9835043e004c10d8a228027002403880128053000406b80550111007e3a88008802f0044c1a80172842022200dc00d13f2035c000c00900021d4400f401780220112009c30f2e2900060008013061e003400b801b099625e2009c0290fd6004c187830b001200540388001075200d428f97db0e6a0bd43b1832b05cd00d60088029001201c4187800107521c5400997f5002a0dec26986ed0f465f6c2dc807b0ac60034004837d002202241e68035008b001c01982bf004500d6006800906fa28c2009c011024a002400a9505002600a6004801f861e00a2006d5df061e09a4004800d0f86007c014c0010649007e00f800d2ab61ed43db82690f86009400b800900e20ecc1d880d7110e03c200fc01f00e6035c02a80250111007e134800900e200343e183b105be0d9c519830b2b1e035c4fe80f10065006e0e18dba801b161c00680251316005a006c00900e2007c26080251c7a005c00680f911e2288c00d80f0803f002403884c100b2009400b83e1144603c47378001019203e400dc2df09560f4c21a83210f960ec200bc011000e116c01940138a3e086a004c0110036005c32683c309a64aec00480d70036004400b864d002600a428481250a021ffc06a8219099618f43cb8ca4802f004c28380110012004c00b828109a6006c014841f003e023c25f81bf0902120c0a092bb01aa05ec23c401f8022004c00b828109a600a495d8674802f006c00980110012035c014807102060f0c053860704fe0514347987313de168c4f980832326005c1a2989b0665006e00980110012035cbfa830f0052011401a816f003612a449f807100f216e44f940138022002406b97f5061e00a400f8045006a07ec0b7801b039605143138403002500d6048806480270024bf9845f061e0044014801f008a035cbfa868f0c9200d406a806530d2132c0b7808f08d6351c6528d650026067c6b740358012035c008830f006a19242f6868f093e00a400f80450e46024400d83b909de0aec0088389077201ac8d6810710a22474adc91a6812301c415184cb096101ae0088feb0771007e008800910fa09fc0a2801f080601aa00fc01110fa09fc01480710206173431286210122168c4f98083003d01ae00480d7093e158c187802900d6024c2d4845708a2134c9c94093802226e48c2406b81ae00041e64009861e00a4c0d807100a2))) (q (ReplayFast.packedGroup 6 0x6600a91d11b920cec003878123a5004e00484cf1925004603180050c9a010c00991d30022000c00a91d122a20064074801b07620ba401280f5001200dc01e4025869a1f8c001804f049e24d404f884b113a215c43b883112765bdc0d08737230205c43808367053a459a00cc0430c9a018c0088003002a474400991d30096001401b8395000e1e04184804700320094126803f00e6256c05e4047801200f62678c94804b010c00c8173288e06843d487df105e365c01f886d0d660a2c06a40199c26133c0384011800a0df400883fd0632133c07f4013800a004c00c800906fa5384267831880330df41c78011a9c20042009c0430096018c3268003002a0cfc19d91d122a2001c89b91810bf600f408e946d10a620ac01e814b03e604aa006cec5099e01aa005c4cf00b50016005800500c6011c02a80430c9a0064091810101de04440418391231e012c1ca882701761714a23400b800a018c02380550086193402980e90036002c423809f004a227445a915101da58242178feb08b9002e00d8019013603b407784cb099a55c47ca8567001900160238055000a03a400d8101071a002c7ca84cd0996006407680ef0ace55c4006400b80aa001400d8101071a5ef4074804700a6010c326801901da002c04b80810cca0a240f68e330065002e002804700aa014c080801b071a027c44e893b0392133c29780a2800b0404036805500861934002807713be002c7f592ce800b012c036804700aa010c002864d29d60e842e293a9231e02041848033003201bc04b80b700261a443bc83df07e202fc2cf808e80df132c01f856b0f024e8c28193aa80db012c0b0805502020e1c0368177017501b60d9837d00aa19340808309070e02ec0c1890b0052141c0e5405f8102020c004405b80b60352023c00501de1fbc284857e804b048c0418100803f0c9c4a5401b8036004629c801100f20204054401780be01b2008c537008e265c32691511fd6011c092807f00f219040088587004a472a008c07900fe190401b85630a7200443ec84cf001214ac29b8025003e005c07f91ab0a32141c037842f01c5004603f8037099e004203fc5390a6e318c04a829b00f2020401b8e611cbe0c644cb87d7289a14ac72a40798182133c06a406589a2035202cc11701d1010e391804280af0d0c0254055814a3afc266804480a30d0402540298696012a004c051009601e40048827014d0026014805500ae002402c80652b1101e6af0812280af048c02880e128fa13040564055809615c4028404b8212012c02a807f129a161c6e340558096035402b89410716012c02a4057821214dc1fe805700f20eca02bc1090a72015c03040798a72042202ac53b1885012e0258bb10a6e0422025c4cf0212012c06b80550a725784069870900fd01562678078809714ac08440438c8603da01bc0370d1200dc29595db045616341ac82350fda125424f81e30f421b540558347097607840894037806e5564121826504d6049429b852b09fe012c44e80431cea133c044404b813e603c74340439276371c0e48bb0806f162448b86890fda039c00a8091006e0a342c8834b06861e7c099812d2a5900be045850700aa121401785090a6e068c32280de805f015401784850096022c29c850900aa022c1ac808d091e12142838043005e0b9429b80b30e1e3d6c06a84cf098202d2046c507011a142406f40e38206217a06fc34b024d023602a8485005e012a021c9df0a120d2c0938431011a010c757408b805e015424280ed009750e4074402f80aa1214247804b129a03b401780df011604042bb820901c64592017c2e5005d040e2a2877f0a9903f650e864302c503e617480e8814b133c26580a481ef046406a40f58f0200ca061d1690f0202be15c811b02d102a606080830051008e0118085800e0afc019406180c6000a023c53900c5002e00181910006002c031804700c629340e54047a72e0d4c06a81010a7a0462005c00300c2030c023839d010a4b3c00584850902485c9d184c90a1208f2042c047073a0214031870d0d8e06dc0f480af0d4a002c22780a909024c9415980a9242617cc9cd40478a0e011c1ce93ab089e124c9cf40c380c614e4023808b83b203b2030c00301160e74031870d028607da001c0f7232626e48c280c3232203d48c48061231a001c8a182a9047a000c27e918a81ef26e48c280c3232203d48c48061231a001c07b823d0552450a07bc9b90a26461207ac0f5047a26e4284918481eb01848c689b9230a030c8c880070f0a03d48c7868f0f4603dc24285fd1b9503de00389b9230a030c8c880610f46463409e821506961af207ac00700c246344dc918501864644352800b090a444433c891b10aa0a1c8a140619372461428689b9230a143c11e919313724614061919100c2444427b918b1f4a001a030c9b900c24612075c02701d1036e15f933e8077207c40e888510da00ea02dc08100b5026604c813501de1bb43dd8099802a0262011c6df004502be0e380f4812353840024069826e0012032c3e10351013e1c784e080430e2c0ba4005809e14b432680048033041c2658064800b022c00282e5003201a4076804f02620014097809106120082034c52d009d001607786890009013e0988005009e036c03480ef002a02bc0b0853f0fe600ac3a9871101ed) (q (ReplayFast.packedGroup 5 0xe4a978853109e2454007833f136200a2007c04322d202bc00680f328e9000e02f80248003012c001802f0006004c021801707fa01a4007833906760004a05819b004a51b40238029001a1ac442881ef07d1005e021800f0672502c19d8003002600540cd946d10a2247402c8025001a0014001801300860cec35780ae801f000c28486930007012c00181a3002d000e00b868f018a003c00b8025004e193404c801b0086017c00380030b420f840fe8c0c801f0c8400b8025003a010c013864d00360264007805f000e16fc001400f8c9a1c54007874b0d1e0d2c28280cb08ee00dc173830104f9005e00b804a808f010c0424029808600a200bc047002e008e1d28004802f011c012804d003a0c24021802307621d3c04c801b06720cec1be801d0cde14b402780170b2a03ba00bc0e5002d013e09c96d902a9005e2b18f95199e5b6400b81ca809b011c1cc8004808f00947f5801e806700cc15880da8067010c523402980660afc09d401d8096007408a8004803b012c0748027008e00a419e80e90086009400e82a7100a0012023c0e90052009c19e8383000900a6014804b008b1bd4002401f803e010e0058062807b012c3f986f525760e0c0434025804a040201dc321033a08c41e8403785f20d2c2828476806b0c2400cc0190016001429b8035006e03a4002803500fa00ec03083a3009500ee01a80050a6e0e14025803b1afe13446be403b81d200140758720806f30e42688c36806b00dc03d8537016e132c01a40378e460012019d24b24b20ac489b401980323454012c5370009006603280c8802714240d1868f005100260048c4d09a2313a008c0ed257611ac067400d818660d2005c53b000b001429c80050c9a012c006805b00be046410c80110036004c005800c80270024384852b01a1004602d87df00be00dc18494e1006631941be800b00e6031c06487050d220fc43bc8a44801b001400694e1001a0c24031800d000e004c326801523a2012c1ca8005002200dc00c806b021e1e148b3809323965c5c000848f03950066031800d0026193402580050022133c10c80451926093418494e118ca36541be8e1102e60a2c01d9167009a02e40004013801a004410c804b00c60014326811930ca0c24a7080691b2a0114632837d049a38440b9828b0076013405c8455000225348af89fd22d244f4240810d22c1003600882190096018c002803701d2006c009838b00060ec4006811901fa001c1f083dd1a16017471b400d80c6004410c801b000a004c1c580030762012c1278037014219343328289004a006400640258716093c204889d106208bc04e84cf1d61) (ReplayFast.packedGroup 4 0xa002c01280630002000c01a802b0021000e29b800b004a006c000805f00c20e2c1bf8063000e03e4006809908660024001800e800300540d1800080230ba401e400f8076012a006c1fd0095000e16a80188003012c4ef800107460012000c0250002012c1be801b001e0044002874907320264006800322a219047098c95007e574c0b984cd318220bc76087a7110614c41b18eb3062600841a4842f0a12468a008c0e90096045c0178001000a0e64a1095ee801f008c02540018096003c00a8001002d003e0258045001e000402b400f804a0004021804b000a1d243a883490a0a0044057916922ca003c16f802f04de0104019400f80961d44007401180021d241a4850501320e641d1801100b201d40f28049016203ec1ed80f109ea042c79594e505550046000804300260b7c06680dd003a014402b86cd0d1e144c0258025124e007c03380050132009c07494e11b3206543f9801107f1009e6f7884b2866000402182e90bde508406c8789059e062a00ec01305be012c002802f074a000c021800700021d247f5917d235a45c42c191ae80270004009804b002f011402b401385ce001404c804b0062045416a82fd05ae003c0098145035a1dccab8802c801f010c1d28003000e009439186b122d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37681 : (runProg 6 (evenMask 217) (s37681,get4 s37681 0) p37681).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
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
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h38 h40 h82 h84 h86 h88 h94 h100 h106 h108 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37681 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,Z6278,(R u1 Z4 1)⟩,⟨Z704,Z4166,Z6924,Z704⟩,⟨(R Z1627 u24 24),Z4900,Z7849,(R Z1627 u24 24)⟩,⟨(R u49 Z2551 49),(R Z5623 u38 38),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u36 Z160 36),Z3561,Z6546,(R u36 Z160 36)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4392 u26 26),(R Z7120 u94 94),(R (R Z886 u22 22) u26 26)⟩,⟨Z1955,Z5042,Z1955,Z1955⟩,⟨(R u86 Z2789 86),(R (R Z5811 u38 38) u120 120),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,Z6706,(R u79 Z346 79)⟩,⟨(R u88 Z1162 88),(R Z4608 u38 38),(R Z7292 u82 82),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5184 u120 120),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u63 Z3023 63),Z5992,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z543 79),Z3980,Z6815,(R u79 Z543 79)⟩,⟨Z1400,Z4766,Z7589,Z1400⟩,⟨Z2382,Z5443,Z2382,Z2382⟩,⟨Z3195,Z6136,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,Z6338,(R u65 Z28 65)⟩,⟨(R u15 Z735 15),(R Z4204 u84 84),Z6992,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4923 u26 26) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R Z5674 u38 38),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3618,Z6579,(R u1 Z207 1)⟩,⟨Z961,(R Z4436 u38 38),Z7167,Z961⟩,⟨Z1977,(R Z5065 u84 84),Z1977,Z1977⟩,⟨Z2860,(R Z5835 u120 120),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z421 1),Z3827,(R Z6731 u82 82),(R u1 Z421 1)⟩,⟨Z1262,Z4676,(R Z7332 u94 94),Z1262⟩,⟨(R Z2214 u44 44),(R (R Z5230 u26 26) u84 84),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,Z6023,Z3068,Z3068⟩⟩,⟨⟨(R Z590 u44 44),Z4028,(R Z6838 u94 94),(R Z590 u44 44)⟩,⟨Z1432,Z4811,Z7663,Z1432⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5517 u26 26),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3227 u94 94),(R Z6170 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z6456,(R u1 Z45 1)⟩,⟨(R u79 Z757 79),(R Z4248 u84 84),(R Z7041 u82 82),(R u79 Z757 79)⟩,⟨(R Z1813 u100 100),(R Z4975 u26 26),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2666 36),(R Z5721 u38 38),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3686,Z6616,(R (R Z271 u22 22) u38 38)⟩,⟨Z990,Z4484,(R (R Z7191 u82 82) u94 94),Z990⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5113 u26 26),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2952 113),(R Z5870 u120 120),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z470,Z3863,(R Z6751 u82 82),Z470⟩,⟨(R (R Z1335 u82 82) u94 94),Z4716,Z7360,(R (R Z1335 u82 82) u94 94)⟩,⟨Z2295,(R Z5257 u84 84),Z2295,Z2295⟩,⟨(R u108 Z3107 108),(R Z6058 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4068 u26 26),Z6862,(R u15 Z621 15)⟩,⟨Z1465,(R Z4840 u38 38),(R Z7721 u94 94),Z1465⟩,⟨(R u49 Z2511 49),(R (R Z5553 u26 26) u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3254 127),(R Z6202 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z113,Z3510,(R Z6496 u94 94),Z113⟩,⟨(R u79 Z789 79),Z4352,(R Z7071 u94 94),(R u79 Z789 79)⟩,⟨(R Z1892 u38 38),Z5008,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),(R Z5751 u120 120),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z295,Z3735,Z6667,Z295⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4534,(R (R Z7247 u82 82) u94 94),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2109,(R Z5157 u38 38),Z2109,Z2109⟩,⟨(R u106 Z2994 106),Z5960,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z501 106),Z3886,Z6771,(R u106 Z501 106)⟩,⟨Z1363,Z4745,Z7430,Z1363⟩,⟨Z2347,(R Z5291 u84 84),Z2347,Z2347⟩,⟨(R u127 Z3151 127),Z6092,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,(R Z4122 u84 84),Z6897,Z676⟩,⟨Z1516,(R Z4875 u38 38),Z7767,Z1516⟩,⟨(R u113 Z2535 113),(R Z5583 u26 26),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),(R Z6232 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3328,Z6286,(R u1 Z9 1)⟩,⟨Z712,Z4172,(R Z6935 u94 94),Z712⟩,⟨(R Z1631 u24 24),(R Z4904 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2572 113),Z5639,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z178,Z3578,Z6555,Z178⟩,⟨Z917,(R Z4404 u26 26),(R Z7126 u94 94),Z917⟩,⟨Z1959,Z5049,Z1959,Z1959⟩,⟨(R u86 Z2799 86),(R (R Z5815 u38 38) u120 120),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u88 Z382 88),Z3769,Z6712,(R u88 Z382 88)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4616 u38 38),Z7301,(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5189,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3035 63),Z6000,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3992,Z6821,(R u79 Z555 79)⟩,⟨Z1404,(R Z4771 u84 84),(R Z7634 u94 94),Z1404⟩,⟨(R u106 Z2386 106),Z5460,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3199,Z6147,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,Z6402,(R u65 Z32 65)⟩,⟨(R u79 Z743 79),(R (R Z4218 u38 38) u84 84),Z6999,(R u79 Z743 79)⟩,⟨(R u106 Z1756 106),(R (R Z4928 u38 38) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2632 113),(R Z5679 u38 38),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,Z6590,(R u65 Z226 65)⟩,⟨(R Z966 u84 84),Z4456,Z7172,(R Z966 u84 84)⟩,⟨Z1989,(R Z5071 u84 84),Z1989,Z1989⟩,⟨Z2912,(R Z5854 u120 120),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3832,Z6736,(R u65 Z434 65)⟩,⟨Z1268,Z4690,Z7340,Z1268⟩,⟨Z2241,(R Z5235 u84 84),Z2241,Z2241⟩,⟨Z3082,Z6028,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z600 108),Z4036,Z6844,(R u108 Z600 108)⟩,⟨(R Z1441 u84 84),(R Z4818 u26 26),Z7685,(R Z1441 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5521 u26 26),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6182 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z6470,(R u65 Z66 65)⟩,⟨(R u15 Z761 15),(R Z4316 u26 26),(R Z7049 u82 82),(R u15 Z761 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z4980,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z5726,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u86 Z276 86),Z3697,Z6622,(R u86 Z276 86)⟩,⟨Z1037,Z4498,(R Z7228 u82 82),Z1037⟩,⟨(R u40 Z2040 40),Z5123,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2958 113),Z5879,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3873,(R Z6755 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4724 u120 120),Z7374,(R (R Z1339 u82 82) u94 94)⟩,⟨Z2319,(R (R Z5265 u84 84) u120 120),Z2319,Z2319⟩,⟨(R u108 Z3113 108),Z6064,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4078,Z6873,(R u15 Z634 15)⟩,⟨Z1490,(R Z4850 u38 38),(R Z7729 u94 94),Z1490⟩,⟨(R u49 Z2518 49),(R (R Z5557 u26 26) u38 38),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),(R Z6211 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R Z6518 u94 94),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),Z4362,Z7103,(R u79 Z793 79)⟩,⟨Z1897,(R Z5021 u38 38),Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z5792 u38 38),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3741,Z6672,(R u15 Z314 15)⟩,⟨Z1129,(R Z4542 u120 120),(R Z7255 u82 82),Z1129⟩,⟨(R u106 Z2119 106),(R (R Z5162 u38 38) u120 120),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3001 106),(R Z5964 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z505 106),(R Z3907 u84 84),Z6777,(R u106 Z505 106)⟩,⟨Z1370,Z4749,(R Z7440 u94 94),Z1370⟩,⟨Z2358,(R Z5305 u84 84),Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6100,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z682,(R Z4134 u26 26),(R Z6901 u82 82),Z682⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4880 u120 120),Z7795,(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2539 113),Z5587,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3274 63),Z6244,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z6304,(R u65 Z20 65)⟩,⟨(R Z720 u94 94),(R Z4180 u120 120),Z6972,(R Z720 u94 94)⟩,⟨Z1659,Z4910,Z1659,Z1659⟩,⟨Z2594,(R Z5650 u120 120),Z2594,Z2594⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3591,Z6560,(R (R Z191 u84 84) u100 100)⟩,⟨Z926,(R (R Z4412 u26 26) u120 120),Z7136,Z926⟩,⟨Z1969,Z5053,Z1969,Z1969⟩,⟨(R u63 Z2815 63),(R Z5825 u120 120),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3792,Z6719,(R u88 Z393 88)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),Z4634,Z7306,(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u106 Z2181 106),(R (R Z5208 u26 26) u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3049 127),Z6013,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z565,Z4000,Z6827,Z565⟩,⟨Z1414,(R Z4776 u84 84),(R Z7642 u94 94),Z1414⟩,⟨Z2390,Z5495,Z2390,Z2390⟩,⟨Z3208,Z6156,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,Z6416,(R u1 Z37 1)⟩,⟨(R u79 Z747 79),(R Z4232 u84 84),Z7025,(R u79 Z747 79)⟩,⟨(R u36 Z1770 36),(R Z4935 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),Z5698,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3642,Z6596,(R u65 Z237 65)⟩,⟨Z973,Z4464,(R Z7178 u82 82),Z973⟩,⟨Z2015,(R Z5102 u26 26),Z2015,Z2015⟩,⟨(R u49 Z2926 49),(R Z5860 u120 120),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,Z6740,(R u65 Z446 65)⟩,⟨Z1283,(R Z4698 u120 120),(R Z7345 u94 94),Z1283⟩,⟨(R u108 Z2274 108),(R Z5243 u84 84),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3093,(R Z6034 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z605,Z4044,Z6848,Z605⟩,⟨(R Z1445 u84 84),(R Z4824 u26 26),(R Z7694 u94 94),(R Z1445 u84 84)⟩,⟨(R u40 Z2468 40),(R Z5531 u26 26),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u63 Z3244 63),(R (R Z6190 u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z6479,Z88⟩,⟨(R u15 Z765 15),Z4324,Z7056,(R u15 Z765 15)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z4989,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2700,Z5731,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z285 86),Z3704,Z6628,(R u86 Z285 86)⟩,⟨(R Z1046 u22 22),Z4508,(R Z7236 u82 82),(R Z1046 u22 22)⟩,⟨(R u40 Z2050 40),(R Z5135 u120 120),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2976,Z5942,Z2976,Z2976⟩⟩,⟨⟨(R u106 Z489 106),Z3878,(R Z6761 u82 82),(R u106 Z489 106)⟩,⟨Z1344,Z4732,Z7392,Z1344⟩,⟨Z2330,(R (R Z5279 u38 38) u84 84),Z2330,Z2330⟩,⟨(R u108 Z3117 108),Z6079,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4104,Z6881,(R u79 Z648 79)⟩,⟨(R Z1494 u94 94),(R Z4856 u120 120),Z7735,(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),(R Z5564 u26 26),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3262 127),(R Z6220 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R Z6528 u94 94),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4370 u26 26),Z7110,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1905,(R (R Z5026 u38 38) u120 120),Z1905,Z1905⟩,⟨Z2753,(R Z5802 u38 38),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3746,Z6694,(R u15 Z320 15)⟩,⟨Z1148,Z4552,(R Z7269 u82 82),Z1148⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5168,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z3005 106),Z5970,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3938 u38 38),Z6783,(R u15 Z517 15)⟩,⟨Z1382,Z4756,Z7447,Z1382⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z5310 u84 84) u120 120),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),Z6106,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4142,(R Z6913 u82 82),Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4890,Z7813,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z5597,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),Z6254,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,Z6312,(R u65 Z24 65)⟩,⟨(R u15 Z727 15),(R Z4194 u84 84),(R Z6982 u94 94),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4917,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),Z5659,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3614,Z6566,(R u1 Z199 1)⟩,⟨Z940,Z4424,Z7148,Z940⟩,⟨(R Z1973 u104 104),(R Z5060 u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z2846 127),Z5831,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,Z6727,(R u1 Z408 1)⟩,⟨(R Z1256 u26 26),Z4644,Z7328,(R Z1256 u26 26)⟩,⟨Z2203,(R (R Z5223 u26 26) u84 84),Z2203,Z2203⟩,⟨(R u127 Z3057 127),Z6018,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z586,(R Z4014 u38 38),(R Z6831 u94 94),Z586⟩,⟨Z1424,(R Z4782 u84 84),Z7650,Z1424⟩,⟨Z2394,(R Z5509 u26 26),Z2394,Z2394⟩,⟨Z3220,Z6163,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,Z6448,(R u1 Z41 1)⟩,⟨(R u79 Z751 79),(R Z4240 u84 84),Z7034,(R u79 Z751 79)⟩,⟨Z1808,(R Z4963 u120 120),Z1808,Z1808⟩,⟨(R u36 Z2657 36),(R Z5706 u120 120),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z247,Z3665,Z6607,Z247⟩,⟨Z980,Z4472,(R Z7184 u82 82),Z980⟩,⟨(R Z2027 u104 104),(R Z5107 u26 26),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),Z5865,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3859,Z6746,(R u65 Z452 65)⟩,⟨Z1317,Z4708,(R Z7351 u94 94),Z1317⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5247 u84 84),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R Z3097 u44 44),Z6040,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z610 108),Z4052,Z6855,(R u108 Z610 108)⟩,⟨Z1454,(R Z4835 u120 120),(R Z7708 u94 94),Z1454⟩,⟨(R u108 Z2493 108),(R Z5538 u26 26),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3250 127),(R Z6196 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,Z6490,(R u1 Z100 1)⟩,⟨(R u79 Z785 79),(R Z4336 u38 38),Z7065,(R u79 Z785 79)⟩,⟨(R u36 Z1834 36),Z4998,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2713 49),(R Z5747 u120 120),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3719,Z6662,(R u86 Z290 86)⟩,⟨(R u86 Z1057 86),(R Z4520 u38 38),(R (R Z7242 u82 82) u94 94),(R u86 Z1057 86)⟩,⟨(R Z2104 u42 42),Z5142,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2989 u26 26) u42 42),Z5956,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z497,Z3882,Z6766,Z497⟩,⟨Z1355,Z4738,Z7396,Z1355⟩,⟨Z2342,(R (R Z5284 u38 38) u84 84),Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6087,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4112 u120 120),Z6885,(R u79 Z659 79)⟩,⟨Z1499,(R Z4870 u38 38),Z7745,Z1499⟩,⟨(R u113 Z2531 113),(R Z5577 u26 26),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z6227 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3555,Z6536,(R u36 Z150 36)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4378 u26 26),Z7116,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,Z5032,Z1919,Z1919⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5806 u38 38),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3758,Z6700,(R u79 Z335 79)⟩,⟨(R u88 Z1156 88),(R Z4600 u38 38),(R Z7287 u82 82),(R u88 Z1156 88)⟩,⟨(R u106 Z2168 106),Z5179,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3010 106),(R Z5986 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z525 15),Z3959,Z6791,(R u15 Z525 15)⟩,⟨Z1392,Z4762,(R Z7567 u94 94),Z1392⟩,⟨Z2378,(R Z5427 u26 26),Z2378,Z2378⟩,⟨Z3186,(R Z6128 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z693,(R Z4154 u38 38),Z6919,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4895 u120 120),Z7839,(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z5606,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z6262,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z6280,(R u1 Z5 1)⟩,⟨Z706,Z4168,Z6928,Z706⟩,⟨(R Z1628 u24 24),(R Z4901 u120 120),Z7850,(R Z1628 u24 24)⟩,⟨(R u113 Z2568 113),Z5628,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u36 Z161 36),Z3572,Z6547,(R u36 Z161 36)⟩,⟨(R Z887 u22 22),(R Z4398 u26 26),(R Z7122 u94 94),(R Z887 u22 22)⟩,⟨Z1956,Z5043,Z1956,Z1956⟩,⟨Z2796,(R Z5812 u38 38),Z2796,Z2796⟩⟩,⟨⟨Z353,Z3763,Z6707,Z353⟩,⟨Z1167,(R (R Z4610 u38 38) u120 120),(R Z7296 u94 94),Z1167⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5185,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u63 Z3024 63),Z5994,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z3982 u84 84),(R Z6818 u94 94),(R u79 Z544 79)⟩,⟨Z1401,Z4767,Z7595,Z1401⟩,⟨Z2383,(R Z5445 u38 38),Z2383,Z2383⟩,⟨Z3196,Z6138,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,Z6340,(R u65 Z29 65)⟩,⟨(R u15 Z737 15),(R Z4206 u84 84),Z6993,(R u15 Z737 15)⟩,⟨Z1712,(R Z4924 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z5676 u38 38),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3619,Z6580,(R u1 Z213 1)⟩,⟨Z962,Z4450,Z7168,Z962⟩,⟨(R u40 Z1978 40),(R Z5067 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2870,(R Z5836 u120 120),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z423 1),Z3828,Z6732,(R u1 Z423 1)⟩,⟨Z1264,Z4678,Z7333,Z1264⟩,⟨(R u108 Z2217 108),(R (R Z5231 u26 26) u84 84),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,Z6024,Z3071,Z3071⟩⟩,⟨⟨(R Z591 u44 44),Z4030,Z6839,(R Z591 u44 44)⟩,⟨Z1433,Z4812,Z7682,Z1433⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5518 u26 26) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3228 u94 94),(R Z6172 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z6458,(R u65 Z62 65)⟩,⟨Z758,(R Z4250 u84 84),(R (R Z7042 u82 82) u94 94),Z758⟩,⟨(R Z1814 u100 100),(R (R Z4976 u26 26) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2667 36),(R (R Z5722 u38 38) u120 120),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3690,Z6618,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z995 u24 24),Z4492,(R Z7199 u82 82),(R Z995 u24 24)⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5114 u26 26),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u113 Z2953 113),Z5871,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3864,(R Z6752 u82 82),(R Z480 u26 26)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4718,Z7367,(R (R Z1336 u82 82) u94 94)⟩,⟨Z2300,(R (R Z5259 u38 38) u84 84),Z2300,Z2300⟩,⟨(R u108 Z3109 108),(R Z6059 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4070,Z6870,(R u15 Z622 15)⟩,⟨Z1467,Z4843,(R Z7722 u94 94),Z1467⟩,⟨(R u49 Z2512 49),(R (R Z5554 u26 26) u38 38),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3255 127),(R Z6203 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3514,(R Z6500 u94 94),(R u65 Z115 65)⟩,⟨(R u79 Z790 79),Z4354,Z7078,(R u79 Z790 79)⟩,⟨(R Z1893 u38 38),(R Z5009 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),Z5752,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z300,Z3737,Z6668,Z300⟩,⟨(R u86 Z1112 86),Z4536,(R Z7248 u82 82),(R u86 Z1112 86)⟩,⟨(R u106 Z2110 106),(R Z5159 u38 38),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2995,(R Z5961 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z502,Z3895,Z6773,Z502⟩,⟨Z1364,Z4746,Z7431,Z1364⟩,⟨Z2348,(R (R Z5300 u84 84) u120 120),Z2348,Z2348⟩,⟨(R u127 Z3152 127),Z6095,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z677,(R Z4124 u84 84),Z6898,Z677⟩,⟨(R (R Z1521 u22 22) u26 26),Z4877,Z7768,(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2536 113),(R (R Z5584 u26 26) u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),Z6234,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3342,Z6288,(R u1 Z12 1)⟩,⟨Z715,Z4174,(R Z6960 u94 94),Z715⟩,⟨(R u88 Z1649 88),(R Z4907 u26 26),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2573 113),Z5643,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3579,Z6556,(R Z188 u84 84)⟩,⟨Z922,(R Z4406 u26 26),Z7131,Z922⟩,⟨Z1960,Z5050,Z1960,Z1960⟩,⟨(R Z2800 u120 120),(R Z5816 u38 38),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u88 Z385 88),Z3771,Z6713,(R u88 Z385 88)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4618 u38 38),Z7303,(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5190 u120 120),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3036 63),Z6006,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3994 u26 26),Z6823,(R u79 Z556 79)⟩,⟨Z1411,(R Z4772 u84 84),(R Z7639 u94 94),Z1411⟩,⟨(R u106 Z2387 106),(R Z5461 u120 120),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3200,Z6148,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,Z6404,(R u65 Z34 65)⟩,⟨(R u79 Z744 79),(R Z4222 u84 84),Z7012,(R u79 Z744 79)⟩,⟨(R u106 Z1758 106),(R Z4929 u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2633 113),Z5681,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,Z6591,(R u65 Z227 65)⟩,⟨(R Z967 u84 84),(R Z4458 u120 120),(R Z7173 u82 82),(R Z967 u84 84)⟩,⟨Z1990,(R Z5072 u84 84),Z1990,Z1990⟩,⟨(R u49 Z2917 49),Z5855,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,(R Z6737 u94 94),(R u65 Z437 65)⟩,⟨Z1273,Z4692,Z7341,Z1273⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5236 u84 84),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3086,Z6030,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z601 108),(R Z4038 u120 120),Z6845,(R u108 Z601 108)⟩,⟨(R Z1442 u84 84),(R Z4820 u26 26),Z7686,(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5523 u26 26) u38 38),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6184 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,Z6471,(R u65 Z68 65)⟩,⟨(R u15 Z762 15),Z4318,(R Z7050 u82 82),(R u15 Z762 15)⟩,⟨(R u36 Z1821 36),(R Z4982 u38 38),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z5728,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u86 Z281 86),Z3699,Z6623,(R u86 Z281 86)⟩,⟨Z1038,Z4500,(R Z7229 u82 82),Z1038⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5129 u38 38),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z2961,Z5891,Z2961,Z2961⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3874,(R Z6756 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4726 u120 120),Z7375,(R (R Z1340 u82 82) u94 94)⟩,⟨Z2321,(R Z5266 u84 84),Z2321,Z2321⟩,⟨(R u108 Z3114 108),Z6068,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4080,Z6878,(R u79 Z645 79)⟩,⟨Z1491,Z4851,(R Z7730 u94 94),Z1491⟩,⟨(R u49 Z2524 49),(R (R Z5558 u26 26) u38 38),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),(R Z6212 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R Z6520 u94 94),(R u65 Z126 65)⟩,⟨(R u79 Z794 79),Z4364,(R Z7107 u94 94),(R u79 Z794 79)⟩,⟨Z1899,(R Z5023 u38 38),Z1899,Z1899⟩,⟨(R u113 Z2743 113),(R (R Z5793 u38 38) u120 120),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3742,Z6690,(R u15 Z315 15)⟩,⟨Z1141,(R Z4544 u120 120),(R Z7259 u82 82),Z1141⟩,⟨Z2122,(R Z5163 u38 38),Z2122,Z2122⟩,⟨Z3002,Z5966,Z3002,Z3002⟩⟩,⟨⟨Z506,Z3915,Z6778,Z506⟩,⟨Z1371,Z4750,(R Z7441 u94 94),Z1371⟩,⟨Z2364,(R (R Z5307 u84 84) u120 120),Z2364,Z2364⟩,⟨(R u127 Z3163 127),(R Z6102 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z683,(R Z4136 u26 26),(R Z6905 u82 82),Z683⟩,⟨Z1553,Z4881,Z7805,Z1553⟩,⟨(R u113 Z2540 113),(R Z5589 u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3291 127),Z6246,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R Z6307 u94 94),(R u65 Z21 65)⟩,⟨(R Z721 u94 94),Z4184,Z6973,(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4912 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),(R Z5651 u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3596,Z6562,(R (R Z192 u84 84) u100 100)⟩,⟨Z934,(R Z4418 u26 26),Z7137,Z934⟩,⟨Z1970,(R Z5054 u120 120),Z1970,Z1970⟩,⟨(R u63 Z2821 63),Z5826,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3810,(R Z6720 u94 94),(R u88 Z396 88)⟩,⟨Z1235,Z4636,(R Z7321 u94 94),Z1235⟩,⟨(R u106 Z2182 106),(R Z5211 u84 84),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3050 127),Z6014,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,Z4002,Z6828,Z567⟩,⟨(R Z1416 u26 26),(R Z4778 u84 84),Z7643,(R Z1416 u26 26)⟩,⟨(R u106 Z2391 106),Z5505,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3211,Z6159,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,Z6436,(R u1 Z38 1)⟩,⟨(R u79 Z748 79),(R Z4234 u84 84),Z7031,(R u79 Z748 79)⟩,⟨(R u36 Z1773 36),(R Z4936 u84 84),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2645,(R Z5702 u120 120),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z238 65),Z3652,Z6599,(R u65 Z238 65)⟩,⟨Z974,Z4466,(R Z7179 u82 82),Z974⟩,⟨Z2016,(R Z5103 u26 26),Z2016,Z2016⟩,⟨(R u49 Z2927 49),(R Z5861 u120 120),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,Z6742,(R u65 Z447 65)⟩,⟨Z1285,(R Z4700 u120 120),(R Z7347 u94 94),Z1285⟩,⟨(R u108 Z2275 108),(R (R Z5244 u84 84) u120 120),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3094 u44 44),(R Z6035 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4046,Z6852,(R u108 Z606 108)⟩,⟨(R Z1446 u84 84),(R Z4825 u26 26),(R Z7701 u94 94),(R Z1446 u84 84)⟩,⟨(R u40 Z2469 40),(R (R Z5533 u26 26) u38 38),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u63 Z3247 63),(R (R Z6192 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6482,(R u1 Z89 1)⟩,⟨(R u15 Z766 15),Z4326,(R Z7057 u94 94),(R u15 Z766 15)⟩,⟨(R u36 Z1828 36),Z4990,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2706 49),Z5738,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3706,Z6658,(R u86 Z287 86)⟩,⟨(R Z1048 u22 22),Z4510,(R Z7237 u82 82),(R Z1048 u22 22)⟩,⟨(R u40 (R Z2054 u38 38) 40),Z5136,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R Z2986 u42 42),Z5943,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z491,Z3879,(R Z6762 u82 82),Z491⟩,⟨Z1345,Z4733,Z7393,Z1345⟩,⟨Z2338,(R (R Z5281 u38 38) u84 84),Z2338,Z2338⟩,⟨Z3119,Z6080,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),Z4106,Z6882,(R u79 Z656 79)⟩,⟨(R Z1495 u94 94),Z4857,Z7738,(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R Z5565 u26 26),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R Z6222 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R Z6532 u94 94),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4372 u26 26),Z7112,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5027 u38 38),Z1911,Z1911⟩,⟨(R Z2774 u38 38),(R Z5803 u38 38),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3747,Z6695,(R u79 Z328 79)⟩,⟨(R Z1151 u24 24),(R Z4590 u38 38),(R Z7279 u82 82),(R Z1151 u24 24)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5169 u120 120),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3006,Z5972,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z518 15),(R Z3939 u38 38),Z6784,(R u15 Z518 15)⟩,⟨Z1388,Z4757,Z7450,Z1388⟩,⟨(R u106 Z2375 106),(R (R Z5311 u84 84) u120 120),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3175,Z6108,Z3175,Z3175⟩⟩,⟨⟨Z690,Z4144,(R Z6914 u82 82),Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4892,Z7816,(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z5599 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3297 127),Z6255,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,Z6316,(R u65 Z25 65)⟩,⟨(R u15 Z728 15),(R Z4196 u84 84),(R Z6988 u94 94),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4918 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),(R Z5660 u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3615,Z6567,(R u1 Z200 1)⟩,⟨Z941,Z4426,Z7149,Z941⟩,⟨(R Z1974 u104 104),(R Z5061 u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2849 127),(R Z5832 u120 120),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3817,Z6728,(R u1 Z411 1)⟩,⟨(R Z1257 u26 26),Z4646,Z7329,(R Z1257 u26 26)⟩,⟨Z2204,(R (R Z5224 u26 26) u84 84),Z2204,Z2204⟩,⟨(R u127 Z3061 127),Z6019,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4016 u38 38),(R Z6835 u94 94),(R Z587 u44 44)⟩,⟨Z1426,(R Z4783 u84 84),Z7656,Z1426⟩,⟨Z2398,(R Z5510 u26 26),Z2398,Z2398⟩,⟨Z3224,Z6164,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R Z6450 u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z753 79),(R (R Z4242 u84 84) u120 120),Z7035,(R u79 Z753 79)⟩,⟨Z1809,(R Z4966 u26 26),Z1809,Z1809⟩,⟨Z2660,Z5707,Z2660,Z2660⟩⟩,⟨⟨(R Z268 u22 22),Z3666,Z6608,(R Z268 u22 22)⟩,⟨Z984,(R Z4478 u38 38),(R Z7185 u82 82),Z984⟩,⟨(R Z2028 u104 104),(R Z5110 u26 26),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),(R Z5867 u120 120),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z3860,Z6747,Z455⟩,⟨Z1318,(R Z4710 u120 120),(R Z7352 u94 94),Z1318⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5249 u38 38) u84 84),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u108 Z3100 108),Z6052,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4054 u84 84),Z6857,(R u108 Z611 108)⟩,⟨Z1455,Z4836,(R Z7709 u94 94),Z1455⟩,⟨(R Z2504 u104 104),(R (R Z5539 u26 26) u120 120),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3251 127),(R Z6198 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z6492,(R u1 Z101 1)⟩,⟨(R u79 Z786 79),Z4338,Z7066,(R u79 Z786 79)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5001,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u49 Z2718 49),Z5748,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z291,Z3722,Z6663,Z291⟩,⟨(R u86 Z1058 86),Z4522,(R (R Z7244 u82 82) u94 94),(R u86 Z1058 86)⟩,⟨(R Z2105 u42 42),Z5144,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),Z5957,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z498 106),Z3883,Z6767,(R u106 Z498 106)⟩,⟨Z1356,Z4740,(R Z7412 u94 94),Z1356⟩,⟨Z2343,(R Z5288 u84 84),Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z6088,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4114,Z6889,(R u79 Z660 79)⟩,⟨Z1503,(R Z4872 u38 38),Z7756,Z1503⟩,⟨(R u113 Z2532 113),(R Z5579 u26 26),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R Z6228 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z155,Z3557,Z6538,Z155⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4380 u26 26),Z7117,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R Z5033 u120 120),Z1920,Z1920⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5807 u38 38),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,Z6702,(R u79 Z341 79)⟩,⟨(R u88 Z1158 88),(R Z4602 u38 38),(R Z7288 u82 82),(R u88 Z1158 88)⟩,⟨(R u106 Z2170 106),(R Z5180 u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3011 106),(R Z5988 u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z530 15),Z3974,Z6792,(R u15 Z530 15)⟩,⟨Z1393,Z4763,Z7574,Z1393⟩,⟨(R u106 Z2379 106),(R Z5430 u26 26),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3190,Z6130,Z3190,Z3190⟩⟩,⟨⟨Z694,(R Z4156 u38 38),Z6920,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4897,Z7840,(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z5607,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,Z6264,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3326,Z6282,(R u1 Z6 1)⟩,⟨Z708,Z4169,Z6929,Z708⟩,⟨Z1629,(R Z4902 u120 120),Z7851,Z1629⟩,⟨(R u113 Z2569 113),(R Z5629 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z162,Z3575,Z6548,Z162⟩,⟨(R Z888 u26 26),(R Z4400 u26 26),(R Z7124 u94 94),(R Z888 u26 26)⟩,⟨Z1957,Z5046,Z1957,Z1957⟩,⟨(R u86 Z2797 86),(R Z5813 u38 38),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u40 Z366 40),Z3764,Z6708,(R u40 Z366 40)⟩,⟨Z1168,(R (R Z4612 u38 38) u120 120),Z7297,Z1168⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5187 u120 120),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u63 Z3025 63),Z5996,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3984 u84 84),Z6819,(R u79 Z550 79)⟩,⟨Z1402,(R Z4769 u84 84),Z7602,Z1402⟩,⟨Z2384,Z5450,Z2384,Z2384⟩,⟨Z3197,Z6139,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,Z6343,(R u65 Z30 65)⟩,⟨(R u15 Z741 15),(R Z4208 u84 84),Z6995,(R u15 Z741 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z4925 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),(R (R Z5677 u38 38) u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3620,Z6587,(R u65 Z221 65)⟩,⟨(R Z964 u84 84),Z4452,Z7170,(R Z964 u84 84)⟩,⟨(R u40 Z1983 40),(R Z5069 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u40 Z2871 40),Z5837,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3829,Z6733,(R u1 Z424 1)⟩,⟨Z1265,Z4680,Z7334,Z1265⟩,⟨(R u108 Z2223 108),(R (R (R Z5232 u26 26) u84 84) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3073,Z6026,Z3073,Z3073⟩⟩,⟨⟨Z593,Z4032,Z6840,Z593⟩,⟨Z1436,(R Z4815 u26 26),Z7683,Z1436⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5519 u26 26),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3229 u94 94),(R Z6174 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,Z6460,(R u65 Z63 65)⟩,⟨(R u15 Z759 15),(R Z4252 u84 84),(R Z7043 u82 82),(R u15 Z759 15)⟩,⟨(R Z1815 u100 100),(R Z4977 u26 26),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z5723 u38 38),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3692,Z6619,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z996 u24 24),Z4494,(R (R Z7216 u82 82) u94 94),(R Z996 u24 24)⟩,⟨(R u40 Z2038 40),Z5115,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2955 113),(R Z5872 u120 120),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3866,(R (R Z6753 u82 82) u94 94),(R Z481 u42 42)⟩,⟨(R Z1337 u94 94),Z4720,Z7371,(R Z1337 u94 94)⟩,⟨Z2314,(R Z5260 u84 84),Z2314,Z2314⟩,⟨(R u108 Z3111 108),Z6062,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z632 15),Z4074,Z6871,(R u15 Z632 15)⟩,⟨Z1470,Z4845,(R Z7727 u94 94),Z1470⟩,⟨(R u49 Z2514 49),(R (R Z5555 u26 26) u38 38),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),(R Z6204 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R Z6504 u94 94),(R u65 Z116 65)⟩,⟨(R u79 Z791 79),Z4356,Z7079,(R u79 Z791 79)⟩,⟨(R Z1894 u38 38),Z5010,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),(R Z5790 u38 38),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3738,Z6670,(R u15 Z308 15)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4538,(R Z7253 u82 82),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2115 106),(R Z5160 u38 38),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),(R Z5962 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z503 106),Z3902,Z6775,(R u106 Z503 106)⟩,⟨Z1366,Z4747,(R Z7434 u94 94),Z1366⟩,⟨Z2351,(R Z5303 u84 84),Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z6098,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z678,Z4130,Z6899,Z678⟩,⟨(R (R Z1522 u22 22) u26 26),Z4878,Z7791,(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2537 113),(R (R Z5585 u26 26) u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6242,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3345,Z6290,(R u1 Z18 1)⟩,⟨(R Z718 u94 94),Z4176,Z6961,(R Z718 u94 94)⟩,⟨(R u88 Z1650 88),Z4908,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2575 113),(R Z5647 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3585,Z6558,(R Z189 u100 100)⟩,⟨Z923,(R Z4408 u26 26),Z7133,Z923⟩,⟨Z1967,(R Z5051 u120 120),Z1967,Z1967⟩,⟨Z2806,Z5823,Z2806,Z2806⟩⟩,⟨⟨Z390,Z3773,(R Z6714 u82 82),Z390⟩,⟨(R u88 Z1216 88),(R Z4620 u38 38),Z7304,(R u88 Z1216 88)⟩,⟨(R u106 Z2179 106),(R Z5191 u120 120),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3037 63),Z6007,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3996 u26 26),Z6825,(R u79 Z557 79)⟩,⟨Z1412,(R Z4773 u84 84),(R Z7640 u94 94),Z1412⟩,⟨Z2388,(R Z5477 u38 38),Z2388,Z2388⟩,⟨Z3201,Z6153,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z6410,Z35⟩,⟨(R u79 Z745 79),(R Z4224 u84 84),Z7023,(R u79 Z745 79)⟩,⟨(R Z1761 u100 100),(R Z4933 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2634 113),Z5686,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z6592,(R u65 Z232 65)⟩,⟨Z969,(R Z4460 u120 120),(R Z7176 u82 82),Z969⟩,⟨Z1996,(R Z5088 u26 26),Z1996,Z1996⟩,⟨(R u49 Z2920 49),Z5856,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3845,Z6738,(R u65 Z440 65)⟩,⟨Z1274,Z4694,Z7342,Z1274⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5238 u38 38) u84 84),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3089,Z6031,Z3089,Z3089⟩⟩,⟨⟨Z602,(R Z4040 u120 120),Z6846,Z602⟩,⟨Z1443,(R Z4822 u26 26),(R Z7688 u94 94),Z1443⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5528 u26 26),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6186 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,Z6472,(R u65 Z70 65)⟩,⟨(R u15 Z763 15),Z4320,(R Z7051 u82 82),(R u15 Z763 15)⟩,⟨(R u36 Z1822 36),Z4987,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),(R Z5729 u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u86 Z283 86),Z3701,Z6624,(R u86 Z283 86)⟩,⟨(R Z1044 u22 22),(R Z4502 u120 120),(R Z7234 u82 82),(R Z1044 u22 22)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5132,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z2965,Z5907,Z2965,Z2965⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3875,(R Z6758 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1341,(R Z4728 u120 120),Z7376,Z1341⟩,⟨Z2326,(R Z5267 u84 84),Z2326,Z2326⟩,⟨Z3115,Z6072,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),(R Z4086 u38 38),Z6879,(R u79 Z646 79)⟩,⟨Z1492,Z4853,(R Z7731 u94 94),Z1492⟩,⟨(R u113 Z2525 113),(R Z5562 u26 26),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),(R Z6218 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R Z6522 u94 94),(R u65 Z127 65)⟩,⟨Z810,Z4366,Z7108,Z810⟩,⟨Z1900,(R Z5024 u38 38),Z1900,Z1900⟩,⟨(R u113 Z2744 113),(R Z5794 u38 38),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3743,Z6691,(R u15 Z317 15)⟩,⟨Z1142,Z4548,(R Z7261 u82 82),Z1142⟩,⟨Z2135,(R Z5164 u38 38),Z2135,Z2135⟩,⟨(R u106 Z3003 106),Z5967,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z512,Z3922,Z6781,Z512⟩,⟨Z1375,(R Z4751 u84 84),(R Z7443 u94 94),Z1375⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5308 u84 84),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6103 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z685,Z4138,(R (R Z6906 u82 82) u94 94),Z685⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4882,Z7807,(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z5594,Z2541,Z2541⟩,⟨(R u127 Z3293 127),Z6248,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,Z6310,(R u65 Z22 65)⟩,⟨(R Z722 u94 94),Z4186,Z6978,(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4913,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),(R Z5654 u38 38),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3602,Z6563,(R (R Z193 u84 84) u100 100)⟩,⟨Z935,(R Z4420 u26 26),Z7139,Z935⟩,⟨(R Z1971 u104 104),(R Z5055 u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2824 63),Z5827,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3813,Z6721,(R Z401 u104 104)⟩,⟨Z1247,(R Z4638 u120 120),Z7322,Z1247⟩,⟨(R u106 Z2187 106),(R Z5218 u84 84),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3051 127),Z6015,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z577,Z4006,(R Z6829 u94 94),Z577⟩,⟨Z1421,(R Z4780 u84 84),Z7648,Z1421⟩,⟨(R u106 Z2392 106),(R Z5506 u120 120),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3214,Z6160,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,Z6440,(R u1 Z39 1)⟩,⟨(R u79 Z749 79),(R Z4236 u84 84),Z7032,(R u79 Z749 79)⟩,⟨Z1785,(R Z4957 u38 38),Z1785,Z1785⟩,⟨Z2647,Z5704,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z239 65),Z3654,Z6600,(R u65 Z239 65)⟩,⟨Z978,Z4468,(R Z7180 u82 82),Z978⟩,⟨(R Z2024 u104 104),(R Z5104 u26 26),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2930 49),(R Z5863 u120 120),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,Z6744,(R u65 Z449 65)⟩,⟨Z1286,Z4704,(R Z7349 u94 94),Z1286⟩,⟨(R u108 Z2278 108),(R Z5245 u84 84),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3095 u44 44),(R Z6036 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4048,Z6853,(R u108 Z607 108)⟩,⟨Z1447,Z4827,(R Z7702 u94 94),Z1447⟩,⟨(R Z2477 u44 44),(R Z5534 u26 26),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3248 127),(R Z6194 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,Z6484,(R u1 Z91 1)⟩,⟨(R u15 Z767 15),Z4328,Z7058,(R u15 Z767 15)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z4991,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u49 Z2707 49),(R Z5740 u120 120),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z288,Z3716,Z6659,Z288⟩,⟨(R u86 Z1051 86),Z4512,(R (R Z7238 u82 82) u94 94),(R u86 Z1051 86)⟩,⟨Z2083,(R Z5139 u38 38),Z2083,Z2083⟩,⟨(R Z2987 u26 26),Z5954,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u106 Z492 106),Z3880,(R Z6763 u82 82),(R u106 Z492 106)⟩,⟨Z1349,(R Z4734 u84 84),Z7394,Z1349⟩,⟨Z2339,(R (R (R Z5282 u38 38) u84 84) u120 120),Z2339,Z2339⟩,⟨Z3124,Z6085,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4108,Z6883,(R u79 Z657 79)⟩,⟨(R Z1496 u94 94),Z4858,Z7739,(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),(R Z5573 u26 26),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R Z6224 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3543,Z6534,Z139⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4374 u26 26),Z7114,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5028 u38 38),Z1912,Z1912⟩,⟨(R Z2775 u22 22),(R (R Z5804 u38 38) u120 120),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z331 79),Z3749,Z6696,(R u79 Z331 79)⟩,⟨(R Z1153 u24 24),(R Z4592 u38 38),(R Z7280 u82 82),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5171,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u106 Z3007 106),Z5982,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3954,Z6789,(R u15 Z519 15)⟩,⟨Z1389,(R Z4759 u38 38),Z7458,Z1389⟩,⟨Z2376,(R Z5312 u84 84),Z2376,Z2376⟩,⟨Z3177,Z6112,Z3177,Z3177⟩⟩,⟨⟨Z691,Z4146,(R Z6915 u82 82),Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4893,Z7837,(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z5604,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),Z6256,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3392,Z6328,(R u65 Z26 65)⟩,⟨(R u15 Z730 15),(R (R Z4198 u26 26) u84 84),(R Z6989 u94 94),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4919,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z5661,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,Z6568,(R u1 Z201 1)⟩,⟨Z943,Z4428,Z7159,Z943⟩,⟨Z1975,(R Z5062 u84 84),Z1975,Z1975⟩,⟨(R u127 Z2852 127),Z5833,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3823,Z6729,(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),Z4648,Z7330,(R Z1259 u26 26)⟩,⟨Z2209,(R (R (R Z5226 u26 26) u38 38) u84 84),Z2209,Z2209⟩,⟨(R u127 Z3062 127),Z6020,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4018,(R Z6836 u94 94),(R Z588 u44 44)⟩,⟨Z1427,Z4809,Z7657,Z1427⟩,⟨Z2401,(R (R Z5512 u26 26) u38 38),Z2401,Z2401⟩,⟨(R Z3225 u94 94),Z6167,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,Z6454,(R u1 Z43 1)⟩,⟨(R u79 Z754 79),(R (R Z4244 u84 84) u120 120),Z7036,(R u79 Z754 79)⟩,⟨Z1810,(R Z4968 u26 26),Z1810,Z1810⟩,⟨(R u36 Z2664 36),(R Z5717 u38 38),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z269 u38 38),Z3668,Z6614,(R Z269 u38 38)⟩,⟨Z985,(R Z4480 u38 38),(R Z7186 u82 82),Z985⟩,⟨Z2029,(R Z5111 u26 26),Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z5868,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z3861,(R Z6748 u82 82),Z459⟩,⟨Z1324,(R Z4712 u120 120),Z7358,Z1324⟩,⟨(R u108 Z2287 108),(R Z5254 u84 84),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3105 108),Z6054,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z612,Z4062,Z6859,Z612⟩,⟨Z1456,Z4837,(R Z7719 u94 94),Z1456⟩,⟨(R u49 Z2509 49),(R Z5540 u26 26),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3252 127),(R Z6199 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R Z6494 u94 94),(R u1 Z103 1)⟩,⟨(R u79 Z787 79),Z4346,Z7067,(R u79 Z787 79)⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z5003 u38 38),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨(R u49 Z2719 49),Z5749,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3724,Z6664,(R u86 Z292 86)⟩,⟨Z1075,Z4524,(R (R Z7245 u82 82) u94 94),Z1075⟩,⟨(R Z2107 u42 42),(R Z5145 u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),Z5958,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z499,Z3884,(R Z6768 u94 94),Z499⟩,⟨Z1357,(R Z4742 u38 38),(R Z7423 u94 94),Z1357⟩,⟨Z2344,(R (R Z5289 u84 84) u120 120),Z2344,Z2344⟩,⟨(R u63 Z3137 63),Z6090,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z669,Z4116,(R Z6890 u94 94),Z669⟩,⟨Z1504,(R (R Z4873 u38 38) u120 120),Z7763,Z1504⟩,⟨(R u113 Z2533 113),(R (R Z5581 u26 26) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R Z6230 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z158,Z3559,Z6539,Z158⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4386 u26 26) u38 38),(R Z7118 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z5034,Z1922,Z1922⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z5808 u38 38) u120 120),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,Z6703,(R u79 Z343 79)⟩,⟨(R u88 Z1159 88),(R Z4604 u38 38),(R Z7290 u82 82),(R u88 Z1159 88)⟩,⟨(R u106 Z2171 106),Z5182,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3013,Z5990,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z531 15),Z3976,Z6808,(R u15 Z531 15)⟩,⟨Z1394,Z4764,(R Z7585 u94 94),Z1394⟩,⟨(R u106 Z2380 106),Z5439,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3192,Z6131,Z3192,Z3192⟩⟩,⟨⟨Z695,Z4158,(R Z6921 u94 94),Z695⟩,⟨Z1606,(R Z4898 u120 120),Z7841,Z1606⟩,⟨(R u49 Z2549 49),(R Z5621 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,Z6270,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z6284,(R u1 Z8 1)⟩,⟨Z710,Z4170,Z6931,Z710⟩,⟨(R Z1630 u24 24),Z4903,Z7852,(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),Z5638,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z172,Z3577,Z6554,Z172⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4402 u26 26),(R Z7125 u94 94),(R (R Z889 u22 22) u26 26)⟩,⟨Z1958,Z5047,Z1958,Z1958⟩,⟨(R u86 Z2798 86),(R (R Z5814 u38 38) u120 120),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3765,Z6711,(R Z374 u24 24)⟩,⟨Z1181,(R Z4614 u38 38),Z7299,Z1181⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5188,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3031 63),Z5998,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3990,Z6820,(R u79 Z551 79)⟩,⟨Z1403,(R (R Z4770 u26 26) u84 84),(R Z7633 u94 94),Z1403⟩,⟨(R u106 Z2385 106),(R Z5455 u38 38),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3198,Z6140,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,Z6348,(R u65 Z31 65)⟩,⟨(R u79 Z742 79),(R Z4210 u84 84),Z6998,(R u79 Z742 79)⟩,⟨(R u106 Z1755 106),(R Z4926 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2624 113),(R Z5678 u38 38),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,Z6588,(R u65 Z225 65)⟩,⟨(R Z965 u84 84),Z4454,Z7171,(R Z965 u84 84)⟩,⟨(R u40 Z1984 40),(R (R Z5070 u84 84) u120 120),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R Z2881 u24 24),Z5853,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3830,Z6735,(R u1 Z426 1)⟩,⟨Z1267,(R Z4682 u120 120),Z7339,Z1267⟩,⟨(R u108 Z2224 108),(R (R Z5234 u26 26) u84 84),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3080,Z6027,Z3080,Z3080⟩⟩,⟨⟨Z594,Z4034,Z6842,Z594⟩,⟨Z1439,(R (R Z4817 u26 26) u38 38),Z7684,Z1439⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5520 u26 26),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6176 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z6464,(R u65 Z65 65)⟩,⟨(R u15 Z760 15),(R Z4314 u26 26),(R Z7044 u82 82),(R u15 Z760 15)⟩,⟨Z1817,(R Z4978 u26 26),Z1817,Z1817⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z5724 u38 38),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨Z275,Z3694,Z6620,Z275⟩,⟨Z1023,Z4496,(R (R Z7227 u82 82) u94 94),Z1023⟩,⟨(R u40 Z2039 40),(R Z5118 u38 38),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2956 113),Z5875,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3868,(R Z6754 u82 82),(R (R Z482 u26 26) u42 42)⟩,⟨(R Z1338 u82 82),(R Z4722 u120 120),Z7373,(R Z1338 u82 82)⟩,⟨Z2318,(R Z5264 u84 84),Z2318,Z2318⟩,⟨Z3112,Z6063,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z633 15),Z4076,Z6872,(R u15 Z633 15)⟩,⟨Z1471,Z4848,(R Z7728 u94 94),Z1471⟩,⟨(R u49 Z2515 49),(R (R (R Z5556 u26 26) u38 38) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),(R Z6210 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z6512 u94 94),(R u65 Z117 65)⟩,⟨(R u79 Z792 79),(R Z4358 u120 120),Z7081,(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),Z5011,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),(R Z5791 u38 38),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3739,Z6671,(R u15 Z309 15)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4540,(R Z7254 u82 82),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 Z2116 106),(R Z5161 u38 38),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2998,(R Z5963 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u106 Z504 106),Z3903,Z6776,(R u106 Z504 106)⟩,⟨Z1369,(R Z4748 u120 120),(R Z7436 u94 94),Z1369⟩,⟨Z2352,(R (R Z5304 u84 84) u120 120),Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z6099,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z679,Z4132,Z6900,Z679⟩,⟨(R (R Z1525 u22 22) u26 26),Z4879,Z7794,(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2538 113),(R Z5586 u26 26),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6243,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z6292,(R u65 Z19 65)⟩,⟨Z719,(R Z4178 u120 120),(R Z6971 u94 94),Z719⟩,⟨(R Z1655 u94 94),Z4909,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2593 u82 82),Z5649,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3589,Z6559,(R (R Z190 u84 84) u100 100)⟩,⟨Z925,(R (R Z4410 u26 26) u120 120),Z7134,Z925⟩,⟨Z1968,Z5052,Z1968,Z1968⟩,⟨(R u63 Z2814 63),Z5824,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3774,Z6715,(R u88 Z391 88)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4632,Z7305,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2180 106),Z5192,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3045 127),Z6008,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z562,Z3998,Z6826,Z562⟩,⟨Z1413,(R (R Z4775 u38 38) u84 84),(R Z7641 u94 94),Z1413⟩,⟨Z2389,(R Z5480 u38 38),Z2389,Z2389⟩,⟨Z3203,Z6155,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,Z6412,(R u1 Z36 1)⟩,⟨(R u79 Z746 79),(R Z4230 u84 84),Z7024,(R u79 Z746 79)⟩,⟨Z1765,(R (R Z4934 u84 84) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z5693,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z6595,(R u65 Z233 65)⟩,⟨Z972,Z4462,(R (R Z7177 u82 82) u94 94),Z972⟩,⟨Z2003,(R Z5093 u38 38),Z2003,Z2003⟩,⟨(R u49 Z2921 49),(R Z5857 u120 120),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z6739,(R u65 Z441 65)⟩,⟨Z1282,Z4696,(R Z7343 u94 94),Z1282⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5239 u84 84),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3092 u44 44),Z6032,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z603,Z4042,Z6847,Z603⟩,⟨(R Z1444 u84 84),(R (R Z4823 u26 26) u120 120),(R Z7693 u94 94),(R Z1444 u84 84)⟩,⟨Z2454,(R (R Z5529 u26 26) u120 120),Z2454,Z2454⟩,⟨(R u63 Z3242 63),(R Z6188 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3491,Z6478,(R Z87 u82 82)⟩,⟨(R u15 Z764 15),Z4322,(R Z7052 u82 82),(R u15 Z764 15)⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z4988 u120 120),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z5730,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z284,Z3703,Z6627,Z284⟩,⟨(R Z1045 u22 22),Z4506,(R Z7235 u82 82),(R Z1045 u22 22)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5134,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z2966,Z5915,Z2966,Z2966⟩⟩,⟨⟨Z488,Z3876,(R Z6760 u82 82),Z488⟩,⟨Z1343,Z4730,Z7386,Z1343⟩,⟨Z2329,(R (R Z5277 u38 38) u84 84),Z2329,Z2329⟩,⟨(R u108 Z3116 108),Z6078,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4088 u38 38),Z6880,(R u79 Z647 79)⟩,⟨Z1493,Z4855,(R Z7732 u94 94),Z1493⟩,⟨(R u113 Z2526 113),(R (R Z5563 u26 26) u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),(R Z6219 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,(R Z6524 u94 94),(R u65 Z128 65)⟩,⟨Z811,Z4368,Z7109,Z811⟩,⟨Z1901,(R Z5025 u38 38),Z1901,Z1901⟩,⟨(R u113 Z2745 113),(R Z5795 u38 38),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3745,Z6692,(R u15 Z318 15)⟩,⟨Z1145,Z4550,(R Z7262 u82 82),Z1145⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5167,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3004,Z5968,Z3004,Z3004⟩⟩,⟨⟨(R u15 Z513 15),Z3931,(R Z6782 u94 94),(R u15 Z513 15)⟩,⟨Z1376,(R Z4754 u26 26),Z7444,Z1376⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z5309 u84 84),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3165 127),(R Z6104 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4140,(R Z6907 u82 82),Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4889,Z7812,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z5596,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R Z6250 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,Z6311,(R u65 Z23 65)⟩,⟨(R Z723 u94 94),Z4188,Z6979,(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4916,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z5655,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z194,Z3613,Z6564,Z194⟩,⟨Z936,Z4422,Z7144,Z936⟩,⟨(R Z1972 u104 104),(R (R Z5059 u26 26) u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2826 63),Z5828,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3814,Z6725,Z406⟩,⟨Z1248,(R Z4640 u120 120),Z7324,Z1248⟩,⟨Z2189,(R (R Z5222 u26 26) u84 84),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6016,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4008,(R Z6830 u94 94),Z579⟩,⟨Z1423,(R (R Z4781 u84 84) u120 120),Z7649,Z1423⟩,⟨(R u106 Z2393 106),(R Z5507 u120 120),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3217,Z6162,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,Z6444,(R u1 Z40 1)⟩,⟨(R u79 Z750 79),(R Z4238 u84 84),Z7033,(R u79 Z750 79)⟩,⟨Z1791,Z4962,Z1791,Z1791⟩,⟨Z2654,(R Z5705 u120 120),Z2654,Z2654⟩⟩,⟨⟨Z244,Z3661,Z6606,Z244⟩,⟨Z979,Z4470,(R Z7182 u82 82),Z979⟩,⟨(R Z2025 u104 104),(R (R Z5106 u26 26) u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z5864,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,Z6745,(R u65 Z450 65)⟩,⟨Z1287,Z4706,(R Z7350 u94 94),Z1287⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5246 u84 84),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R Z3096 u44 44),Z6038,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),Z4050,Z6854,(R u108 Z609 108)⟩,⟨Z1452,Z4834,(R Z7703 u94 94),Z1452⟩,⟨(R u108 Z2492 108),(R Z5536 u26 26),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3249 127),(R Z6195 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,Z6488,(R u1 Z92 1)⟩,⟨(R u15 Z768 15),(R Z4334 u38 38),Z7064,(R u15 Z768 15)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z4993 u38 38),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u49 Z2712 49),Z5743,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3718,Z6660,(R u86 Z289 86)⟩,⟨(R u86 Z1052 86),(R Z4518 u38 38),(R (R Z7240 u82 82) u94 94),(R u86 Z1052 86)⟩,⟨Z2099,Z5140,Z2099,Z2099⟩,⟨(R (R Z2988 u26 26) u42 42),Z5955,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z3881,Z6764,(R u106 Z495 106)⟩,⟨Z1350,(R Z4737 u26 26),Z7395,Z1350⟩,⟨Z2341,(R (R Z5283 u38 38) u84 84),Z2341,Z2341⟩,⟨(R u63 Z3125 63),Z6086,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4110 u120 120),(R Z6884 u82 82),(R u79 Z658 79)⟩,⟨(R Z1497 u94 94),(R Z4868 u38 38),Z7740,(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z5574 u26 26) u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R Z6226 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3553,Z6535,Z141⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4376 u26 26),Z7115,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,Z5030,Z1918,Z1918⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5805 u38 38),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3756,Z6699,(R u79 Z334 79)⟩,⟨(R Z1154 u24 24),(R Z4598 u38 38),(R Z7281 u82 82),(R Z1154 u24 24)⟩,⟨(R u106 Z2167 106),Z5178,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3008 106),Z5984,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z524 15),Z3958,Z6790,(R u15 Z524 15)⟩,⟨Z1390,Z4760,Z7484,Z1390⟩,⟨Z2377,(R Z5419 u26 26),Z2377,Z2377⟩,⟨Z3184,(R Z6125 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z692,Z4148,Z6917,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4894,Z7838,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z5605 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u120 120),Z6260,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3394,Z6336,(R u65 Z27 65)⟩,⟨(R u15 Z732 15),(R Z4202 u84 84),(R Z6991 u94 94),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4920,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2619,Z5662,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z206 1),Z3617,Z6572,(R u1 Z206 1)⟩,⟨Z960,(R Z4434 u38 38),Z7161,Z960⟩,⟨(R Z1976 u104 104),(R (R Z5064 u38 38) u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2855 u120 120),Z5834,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3826,Z6730,(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),Z4674,Z7331,(R Z1260 u26 26)⟩,⟨(R Z2212 u44 44),(R (R Z5229 u26 26) u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),Z6022,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4020,(R Z6837 u94 94),(R Z589 u44 44)⟩,⟨Z1430,(R Z4810 u120 120),Z7659,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5513 u26 26),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3226 u94 94),Z6168,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z6455,(R u1 Z44 1)⟩,⟨(R u79 Z755 79),(R Z4246 u84 84),(R Z7037 u82 82),(R u79 Z755 79)⟩,⟨(R Z1812 u100 100),(R (R Z4970 u26 26) u38 38),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2665,(R Z5719 u38 38),Z2665,Z2665⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3670,Z6615,(R (R Z270 u22 22) u38 38)⟩,⟨Z986,Z4482,(R Z7187 u82 82),Z986⟩,⟨(R u40 (R u36 Z2035 36) 40),(R (R Z5112 u26 26) u120 120),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2947 113),(R Z5869 u120 120),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z460,Z3862,(R Z6749 u82 82),Z460⟩,⟨Z1330,Z4714,Z7359,Z1330⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R Z5255 u84 84) u120 120),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3106,Z6056,Z3106,Z3106⟩⟩,⟨⟨Z618,(R Z4066 u26 26),Z6860,Z618⟩,⟨Z1464,Z4838,(R Z7720 u94 94),Z1464⟩,⟨(R u49 Z2510 49),(R Z5541 u26 26),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3253 127),(R Z6200 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,(R Z6495 u94 94),(R u1 Z104 1)⟩,⟨(R u79 Z788 79),Z4350,Z7070,(R u79 Z788 79)⟩,⟨Z1871,Z5004,Z1871,Z1871⟩,⟨(R u113 Z2727 113),(R Z5750 u120 120),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3733,Z6666,(R u86 Z293 86)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4532,(R (R Z7246 u82 82) u94 94),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2108 u42 42),Z5146,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,Z5959,Z2992,Z2992⟩⟩,⟨⟨(R u106 Z500 106),Z3885,Z6769,(R u106 Z500 106)⟩,⟨Z1362,Z4743,Z7424,Z1362⟩,⟨Z2345,(R Z5290 u84 84),Z2345,Z2345⟩,⟨(R u63 Z3140 63),Z6091,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4120,Z6891,Z671⟩,⟨Z1510,(R Z4874 u38 38),Z7766,Z1510⟩,⟨(R u113 Z2534 113),(R Z5582 u26 26),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R Z6231 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3560,Z6540,(R u36 Z159 36)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4388 u26 26) u38 38),(R Z7119 u94 94),(R (R Z885 u22 22) u26 26)⟩,⟨Z1923,Z5035,Z1923,Z1923⟩,⟨(R u86 Z2788 86),(R Z5810 u38 38),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,Z6704,(R u79 Z344 79)⟩,⟨(R u88 Z1161 88),(R Z4606 u38 38),(R Z7291 u82 82),(R u88 Z1161 88)⟩,⟨(R u106 Z2172 106),Z5183,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3018,Z5991,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),Z3978,Z6809,(R u79 Z539 79)⟩,⟨Z1399,(R Z4765 u120 120),(R Z7586 u94 94),Z1399⟩,⟨(R u106 Z2381 106),(R Z5440 u120 120),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3194,Z6132,Z3194,Z3194⟩⟩,⟨⟨Z702,Z4160,Z6922,Z702⟩,⟨Z1619,Z4899,Z7842,Z1619⟩,⟨(R u49 Z2550 49),(R (R Z5622 u38 38) u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3323,Z6272,Z3323,Z3323⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37681 ok37681)
